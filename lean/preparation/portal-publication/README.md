# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can three mutually unbiased bases detect bound entanglement in dimension eight?

## Original statement

    For local dimension $d=8$, does there exist a family $\mathcal M_3=(B_0,B_1,B_2)$ of three pairwise mutually unbiased orthonormal bases of $\mathbb C^8$, a shift $s\in\mathbb Z/8\mathbb Z$, and a density matrix $\rho$ on $\mathbb C^8\otimes\mathbb C^8$ with positive partial transpose such that
    $$\operatorname{Re}\operatorname{Tr}\bigl(W^\Gamma(\mathcal M_3,s)\rho\bigr)<0?$$
    Use the shifted witness of Bae, Bera, Chruściński, Hiesmayr and McNulty defined below.

## Source or original work

    Joonwoo Bae, Anindita Bera, Dariusz Chruściński, Beatrix C. Hiesmayr and Daniel McNulty, How many mutually unbiased bases are needed to detect bound entangled states?, Journal of Physics A: Mathematical and Theoretical 55 (2022), 505303, DOI 10.1088/1751-8121/acaa16. ArXiv version 2, 12 March 2023. Section VIII, Conjecture 1 and Section IX, page 8, give the conjectured minimum and ask for the minimal number of bases more generally. The exact dimension-eight, three-basis existence question is a follow-up explicitly identified in the TrureTuring problem dossier, Triage. The fixed dossier records a certified four-basis example in dimension eight and leaves the three-basis case open.

## Definitions and assumptions

    Write $B_\alpha=(u_{\alpha i})_{i=0}^7$ for $\alpha\in\{0,1,2\}$. The computational basis $B_0=(e_i)_{i=0}^7$ is fixed, and each $B_\alpha$ is orthonormal. Mutual unbiasedness means
    $$|\langle u_{\alpha i},u_{\beta j}\rangle|^2=\frac18\quad(\alpha\ne\beta,\ 0\le i,j<8).$$
    Put $P_{\alpha i}=u_{\alpha i}u_{\alpha i}^{*}$, where the star denotes conjugate transpose. In the computational basis let $\overline{P_{\alpha i}}$ denote entrywise complex conjugation. The partial transpose of the witness in Section II, equation (4), at this dimension and family size is
    $$\begin{aligned}
     W^\Gamma(\mathcal M_3,s)={}&\frac{10}{8}I_{64}
     -\sum_{\ell=0}^7(e_\ell e_\ell^*)\otimes(e_{\ell+s}e_{\ell+s}^*)\\
     &-\sum_{\alpha=1}^{2}\sum_{i=0}^7 P_{\alpha i}\otimes\overline{P_{\alpha i}}.
    \end{aligned}$$
    Addition in the computational term is modulo eight. The state is required to satisfy
    $$\rho\succeq0,\qquad \operatorname{Tr}(\rho)=1,\qquad \rho^\Gamma\succeq0,$$
    where the second-factor partial transpose in the computational product basis has entries
    $$\rho^\Gamma_{(i,j),(k,l)}=\rho_{(i,l),(k,j)}\qquad(0\le i,j,k,l<8).$$
    The original separable-state bound for the witness ensures that the strict negative expectation detects entanglement. The shift, the two additional bases, and the PPT state are all existentially quantified.

## Source attribution

Authors: Trureturing

Location: Trureturing, Four MUBs detect a PPT state in dimension eight, fixed dossier, Triage, lines 172 to 174, the question about three bases in dimension eight. The general minimum question is in Section IX, page eight of the cited paper.

Joonwoo Bae, Anindita Bera, Dariusz Chruściński, Beatrix C. Hiesmayr and Daniel McNulty posed the general minimum question and defined the shifted witness. The Trureturing dossier records the three-basis follow-up and the four-basis construction that supplies an upper bound of four.

Previous manuscript commit: `29ff942ee239bce651aac0356657abe120fed4a2`

## 中文题面

设局部维数 $d=8$。是否存在 $\mathbb C^8$ 中三组两两相互无偏的标准正交基 $\mathcal M_3=(B_0,B_1,B_2)$、一个移位 $s\in\mathbb Z/8\mathbb Z$ 以及 $\mathbb C^8\otimes\mathbb C^8$ 上部分转置为正的密度矩阵 $\rho$，使得
$$\operatorname{Re}\operatorname{Tr}\bigl(W^\Gamma(\mathcal M_3,s)\rho\bigr)<0?$$
采用下文定义的 Bae、Bera、Chruściński、Hiesmayr 和 McNulty 的移位见证算符。
