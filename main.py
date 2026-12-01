import json,os,sys,urllib.request as U
E=os.environ.get("MAKEFUN_ENV_URL")or sys.exit(1)
SQ=[];ST=[];JP=[];MB=[];K=[]
def ix(r,f):return r*4+(f-r%2)//2 if 0<=r<8 and 0<=f<8 and f%2==r%2 else-1
D=((1,-1),(1,1),(-1,-1),(-1,1))
for i in range(32):
 r=i//4;f=(i%4)*2+r%2;SQ.append(chr(97+f)+str(r+1));ST.append([ix(r+dr,f+df)for dr,df in D]);JP.append([(ix(r+dr,f+df),ix(r+2*dr,f+2*df))for dr,df in D]);MB.append(r*7+6-abs(2*f-7));K.append(12-abs(2*f-7)-abs(2*r-7))
MW=[MB[ix(7-i//4,7-((i%4)*2+i//4%2))]for i in range(32)]
MT=100000;TT={};N=[0];BUD=20000
class O(Exception):pass
def bits(x):
 while x:b=x&-x;yield b.bit_length()-1;x^=b
def gen(st):
 bm,bk,wm,wk,sd,nc=st;own=(bm,bk)if sd==0 else(wm,wk);occ=bm|bk|wm|wk;cp=[]
 def dfs(bm,bk,wm,wk,cur,path,nc2,kg):
  fd=0;oc=bm|bk|wm|wk;op=wm|wk if sd==0 else bm|bk
  for d in(range(4)if kg else((0,1)if sd==0 else(2,3))):
   mid,land=JP[cur][d]
   if land<0 or oc>>land&1 or not op>>mid&1:continue
   fd=1;a,b,c,e=bm,bk,wm,wk
   if sd==0:
    if kg:b=b&~(1<<cur)|(1<<land)
    else:a=a&~(1<<cur)|(1<<land)
    c&=~(1<<mid);e&=~(1<<mid)
   else:
    if kg:e=e&~(1<<cur)|(1<<land)
    else:c=c&~(1<<cur)|(1<<land)
    a&=~(1<<mid);b&=~(1<<mid)
   if not kg and land//4==(7 if sd==0 else 0):
    if sd==0:a&=~(1<<land);b|=1<<land
    else:c&=~(1<<land);e|=1<<land
    cp.append(((a,b,c,e,sd^1,0),path+(land,),nc2+1,1))
   else:dfs(a,b,c,e,land,path+(land,),nc2+1,kg)
  if not fd and nc2:cp.append(((bm,bk,wm,wk,sd^1,0),path,nc2,0))
 for s in bits(own[0]):dfs(bm,bk,wm,wk,s,(s,),0,0)
 for s in bits(own[1]):dfs(bm,bk,wm,wk,s,(s,),0,1)
 if cp:return cp
 out=[]
 for s in bits(own[0]):
  for d in((0,1)if sd==0 else(2,3)):
   t=ST[s][d]
   if t<0 or occ>>t&1:continue
   a,b,c,e=bm,bk,wm,wk;cr=t//4==(7 if sd==0 else 0)
   if sd==0:
    a&=~(1<<s);b|=1<<t if cr else 0;a|=0 if cr else 1<<t
   else:
    c&=~(1<<s);e|=1<<t if cr else 0;c|=0 if cr else 1<<t
   out.append(((a,b,c,e,sd^1,nc+1),(s,t),0,1 if cr else 0))
 for s in bits(own[1]):
  for d in range(4):
   t=ST[s][d]
   if t<0 or occ>>t&1:continue
   a,b,c,e=bm,bk,wm,wk
   if sd==0:b=b&~(1<<s)|(1<<t)
   else:e=e&~(1<<s)|(1<<t)
   out.append(((a,b,c,e,sd^1,nc+1),(s,t),0,0))
 return out
def ev(st):
 bm,bk,wm,wk,sd,nc=st;s=sum(100+MB[i]for i in bits(bm))+sum(275+K[i]for i in bits(bk))-sum(100+MW[i]for i in bits(wm))-sum(275+K[i]for i in bits(wk));return s if sd==0 else-s
def od(mv,t):return sorted(mv,key=lambda m:(m[1]!=t,-m[2],-m[3],m[1]))
def qs(st,a,b,p):
 N[0]+=1
 if N[0]>BUD:raise O
 mv=gen(st)
 if not mv:return-MT+p
 if not mv[0][2]:return ev(st)
 bs=-MT
 for m in od(mv,None):
  v=-qs(m[0],-b,-a,p+1);bs=max(bs,v);a=max(a,v)
  if a>=b:break
 return bs
def ab(st,d,a,b,p):
 N[0]+=1
 if N[0]>BUD:raise O
 if st[5]>=40:return 0
 if d<=0:return qs(st,a,b,p)
 k=st[:5];tt=TT.get(k);tm=tt[2]if tt else None
 if tt and tt[0]>=d:return tt[1]
 mv=gen(st)
 if not mv:return-MT+p
 bs=-MT;bmv=mv[0][1];a0=a
 for m in od(mv,tm):
  v=-ab(m[0],d-1,-b,-a,p+1)
  if v>bs:bs=v;bmv=m[1]
  a=max(a,v)
  if a>=b:break
 if a0<bs<b:TT[k]=(d,bs,bmv)
 return bs
def parse(pos):
 q=pos.split();bm=bk=wm=wk=0
 for i,c in enumerate(q[0]):
  if c=="b":bm|=1<<i
  elif c=="B":bk|=1<<i
  elif c=="w":wm|=1<<i
  elif c=="W":wk|=1<<i
 return(bm,bk,wm,wk,0 if q[1]=="b"else 1,int(q[2]))
def choose(pos,legal):
 st=parse(pos);mv=gen(st)
 nm={"".join(SQ[i]for i in m[1]):m for m in mv};mv=[nm[x]for x in legal if x in nm]or mv
 if len(mv)==1:return"".join(SQ[i]for i in mv[0][1])
 N[0]=0;TT.clear();best=mv[0]
 try:
  for d in range(1,15):
   bv=-MT;bb=best
   for m in od(mv,best[1]):
    v=-ab(m[0],d-1,-MT,MT,1)
    if v>bv:bv=v;bb=m
   best=bb
 except O:pass
 s="".join(SQ[i]for i in best[1]);return s if s in legal else legal[0]
def post(p,b):
 r=U.Request(E+p,data=json.dumps(b).encode(),headers={"content-type":"application/json"})
 with U.urlopen(r)as x:return json.load(x)
def main():
 while True:
  g=post("/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":g=post("/move",{"game":g["game"],"move":choose(g["position"],g["legal_moves"])})
if __name__=="__main__":main()
