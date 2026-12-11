# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Independence of the First Basic Fusion Rule for Primitive Axial Algebras

## Original statement

    Rowen asks whether the second and third basic fusion rules imply the first for primitive axial algebras beyond the case of Jordan type over a field. At a generating axis $a\in X$, the three rules are as follows.
    
    1. $A_0(a)A_0(a)\subseteq A_0(a)$.
    2. $A_{0,1}(a)$ is a $C$-subalgebra of $A$.
    3. For each $\rho\in S\setminus\{0,1\}$, $A_{0,1}(a)A_\rho(a)\subseteq A_\rho(a)$.
    
    The Lean target asks for a counterexample. Rules two and three must hold at every $a\in X$, and some $a\in X$ must admit $x,y\in A_0(a)$ with $xy\notin A_0(a)$. Such an example lies outside the field case of Jordan type, which includes all three basic rules in Rowen's definition.

## Source or original work

    Louis Halle Rowen, The Axial Radical, November 2026 preprint, Remark Two point Five on printed page Three.

## Definitions and assumptions

    Let $C$ be a commutative Noetherian integral domain in which $2$ is a unit. Let $S\subseteq C$ be finite, contain $0$ and $1$, and have $\mu-\nu$ a unit whenever $\mu,\nu\in S$ are distinct. Let $A$ be a faithful commutative $C$-algebra with bilinear multiplication, with no required multiplication identity or associativity. A countable set $X\subseteq A$ must generate $A$ under $C$-linear combinations and multiplication.
    
    For $a\in X$, let $L_a(z)=az$, let $A_\rho(a)=\{z\in A:L_a(z)=\rho z\}$, and let $A_{0,1}(a)=A_0(a)+A_1(a)$. Each $a\in X$ is a nonzero idempotent with $A_1(a)=Ca$ and
    $$
    \prod_{\rho\in S}(L_a-\rho\operatorname{Id}_A)=0.
    $$
    The eigenspaces may be zero. Products of subspaces denote the linear spans of pairwise products.
