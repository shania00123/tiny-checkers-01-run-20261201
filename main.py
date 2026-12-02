import json,os,urllib.request as U
SQ=[];ST=[];JP=[];PB=[];PK=[];NB=[];B=[1<<i for i in range(32)]
def ix(r,f):return r*4+(f-r%2)//2 if 8>r>=0<=f<8 and f%2==r%2 else -1
D=((1,-1),(1,1),(-1,-1),(-1,1))
for i in range(32):
 r=i//4;f=(i%4)*2+r%2;SQ.append(chr(97+f)+str(r+1))
 ST.append(tuple(ix(r+dr,f+df) for dr,df in D));JP.append(tuple((ix(r+dr,f+df),ix(r+2*dr,f+2*df)) for dr,df in D))
 PB.append(104+r*4-abs(2*f-7)//2);PK.append(158-(abs(2*r-7)+abs(2*f-7))//2);NB.append(sum(B[t] for t in ST[i] if t>=0))
PW=PB[::-1]
def nmv(p):return "".join(SQ[i] for i in p)
def gen(st):
 sd=st[4];mi=sd*2;ki=mi+1;oi=2-2*sd;cr=7-7*sd
 occ=st[0]|st[1]|st[2]|st[3];caps=[];fwd=(0,1) if sd==0 else(2,3);bs0=list(st[:4]);own=st[mi]|st[ki];op0=st[oi]|st[oi+1]
 def dfs(bs,cur,path,n,king,oc,op):
  hit=0
  for d in(range(4) if king else fwd):
   mid,land=JP[cur][d]
   if land<0 or oc>>land&1 or not op>>mid&1:continue
   hit=1;nb=bs[:];nb[ki if king else mi]^=B[cur]|B[land];nb[oi]&=~B[mid];nb[oi+1]&=~B[mid]
   if not king and land//4==cr:nb[mi]&=~B[land];nb[ki]|=B[land];caps.append(((*nb,sd^1,0),path+(land,),n+1,1))
   else:dfs(nb,land,path+(land,),n+1,king,oc^B[cur]^B[land]^B[mid],op^B[mid])
  if not hit and n:caps.append(((*bs,sd^1,0),path,n,0))
 x=own
 while x:b=x&-x;s=b.bit_length()-1;x^=b;dfs(bs0,s,(s,),0,st[ki]>>s&1,occ,op0)
 if caps:return caps
 out=[];x=own
 while x:
  b=x&-x;s=b.bit_length()-1;x^=b;king=st[ki]>>s&1
  for d in(range(4) if king else fwd):
   t=ST[s][d]
   if t<0 or occ>>t&1:continue
   nb=bs0[:];c=not king and t//4==cr
   if c:nb[mi]&=~B[s];nb[ki]|=B[t]
   else:nb[ki if king else mi]^=B[s]|B[t]
   out.append(((*nb,sd^1,st[5]+1),(s,t),0,c))
 return out
def ev(st):
 bm,bk,wm,wk,sd,nc=st;s=0;o=bm|bk|wm|wk;emp=~o;mb=0;mw=0;x=bm|bk
 while x:b=x&-x;i=b.bit_length()-1;x^=b;s+=PK[i] if bk>>i&1 else PB[i];mb+=(NB[i]&emp).bit_count()
 x=wm|wk
 while x:b=x&-x;i=b.bit_length()-1;x^=b;s-=PK[i] if wk>>i&1 else PW[i];mw+=(NB[i]&emp).bit_count()
 s+=2*(mb-mw)+s*(24-o.bit_count())//96;s+=nc if s<0 else -nc
 return -s if sd else s
MT=10**5;TT={};N=[0];BUD=[0]
class O(Exception):pass
def order(mv,tm):
 return sorted(mv,key=lambda m:(m[1]==tm,m[2],m[3]),reverse=True)
def qs(st,a,b,ply):
 N[0]+=1
 if N[0]>BUD[0]:raise O
 if st[5]>=40:return 0
 mv=gen(st)
 if not mv:return -MT+ply
 if not mv[0][2]:return ev(st)
 bs=-MT
 for m in order(mv,None):
  v=-qs(m[0],-b,-a,ply+1);bs=max(bs,v);a=max(a,v)
  if a>=b:break
 return bs
def ab(st,d,a,b,ply):
 N[0]+=1
 if N[0]>BUD[0]:raise O
 if st[5]>=40:return 0
 if d<=0:return qs(st,a,b,ply)
 k=st[:5];tt=TT.get(k);tm=tt[3] if tt else None
 if tt and tt[0]>=d:
  v=tt[1]
  if tt[2]==0:return v
  a,b=(max(a,v),b) if tt[2]==1 else(a,min(b,v))
  if a>=b:return v
 mv=gen(st)
 if not mv:return -MT+ply
 bs=-MT;bmv=mv[0][1];a0=a;first=1
 for m in order(mv,tm):
  v=-ab(m[0],d-1,-b,-a,ply+1) if first else -ab(m[0],d-1,-a-1,-a,ply+1)
  if not first and a<v<b:v=-ab(m[0],d-1,-b,-a,ply+1)
  first=0;bs,bmv=(v,m[1]) if v>bs else(bs,bmv);a=max(a,v)
  if a>=b:break
 if not tt or d>=tt[0]:TT[k]=(d,bs,0 if a0<bs<b else(1 if bs>=b else 2),bmv)
 return bs
def parse(pos):
 q=pos.split();bs=[sum(B[i] for i,c in enumerate(q[0]) if c==x) for x in"bBwW"]
 return(*bs,0 if q[1]=="b" else 1,int(q[2]))
def choose(pos,legal):
 st=parse(pos);mv=gen(st);nm={nmv(m[1]):m for m in mv}
 mv=[nm[x] for x in legal if x in nm] or mv
 if len(mv)==1:return nmv(mv[0][1])
 BUD[0]=(525-17*sum(st[:4]).bit_count())*(80-st[5]);N[0]=0;TT.clear();best=mv[0]
 try:
  for d in range(1,21):
   bv=-MT;bb=best
   for m in order(mv,best[1]):
    v=-ab(m[0],d-1,-MT,MT,1);bv,bb=(v,m) if v>bv else(bv,bb)
   best=bb
 except O:pass
 s=nmv(best[1]);return s if s in legal else legal[0]
def post(p,b):
 r=U.Request(os.environ["MAKEFUN_ENV_URL"]+p,data=json.dumps(b).encode(),headers={"content-type":"application/json"})
 with U.urlopen(r) as x:return json.load(x)
def main():
 while True:
  g=post("/game",{})
  if g["status"]=="done":break
  while g["status"]=="your_move":g=post("/move",{"game":g["game"],"move":choose(g["position"],g["legal_moves"])})
if __name__=="__main__":main()
