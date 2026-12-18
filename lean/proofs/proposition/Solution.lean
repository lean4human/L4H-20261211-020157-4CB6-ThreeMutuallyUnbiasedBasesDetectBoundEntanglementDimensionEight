import Mathlib
import Target

open Matrix
open scoped BigOperators ComplexOrder

private abbrev Gauss := ℤ × ℤ

private def gadd (a b : Gauss) : Gauss := (a.1 + b.1, a.2 + b.2)
private def gmul (a b : Gauss) : Gauss := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def gconj (a : Gauss) : Gauss := (a.1, -a.2)
private def gnorm2 (a : Gauss) : ℤ := a.1 * a.1 + a.2 * a.2

private def toC (a : Gauss) : ℂ := (a.1 : ℂ) + (a.2 : ℂ) * Complex.I

private lemma toC_add (a b : Gauss) : toC (gadd a b) = toC a + toC b := by
  simp [toC, gadd]; ring

private lemma toC_mul (a b : Gauss) : toC (gmul a b) = toC a * toC b := by
  simp [toC, gmul]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma toC_conj (a : Gauss) : toC (gconj a) = star (toC a) := by
  simp [toC, gconj]

private lemma norm_sq_toC (a : Gauss) : ‖toC a‖ ^ 2 = (gnorm2 a : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [toC, gnorm2]

private def gsum (f : Fin 8 → Gauss) : Gauss :=
  gadd (gadd (gadd (f 0) (f 1)) (gadd (f 2) (f 3)))
       (gadd (gadd (f 4) (f 5)) (gadd (f 6) (f 7)))

private lemma toC_gsum (f : Fin 8 → Gauss) : toC (gsum f) = ∑ k : Fin 8, toC (f k) := by
  rw [Fin.sum_univ_eight]
  simp [gsum, toC_add, add_assoc]

private def h1Int (a b : Nat) : ℤ :=
  if a = 1 ∧ b = 1 then -1 else 1

private def b1Int (a b : Nat) : ℤ :=
  match a, b with
  | 0, _ => 1
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1
  | 3, 0 => 1 | 3, 1 => -1 | 3, 2 => 1 | 3, 3 => -1
  | _, _ => 0

private def m1Int (i j : Fin 8) : ℤ :=
  h1Int (i.val / 4) (j.val / 4) * b1Int (i.val % 4) (j.val % 4)

private def sh1G (a b : Nat) : Gauss :=
  if a = 0 then (1, 0) else if b = 0 then (0, 1) else (0, -1)

private def bExtG (a b : Nat) : Gauss :=
  match a, b with
  | 0, _ => (1, 0)
  | 1, 0 => (0, 1) | 1, 1 => (0, -1) | 1, 2 => (0, 1) | 1, 3 => (0, -1)
  | 2, 0 => (-1, 0) | 2, 1 => (-1, 0) | 2, 2 => (1, 0) | 2, 3 => (1, 0)
  | 3, 0 => (0, 1) | 3, 1 => (0, -1) | 3, 2 => (0, -1) | 3, 3 => (0, 1)
  | _, _ => (0, 0)

private def m2G (i j : Fin 8) : Gauss :=
  gmul (sh1G (i.val / 4) (j.val / 4)) (bExtG (i.val % 4) (j.val % 4))

private lemma m1_orth : ∀ i j : Fin 8,
    (∑ k : Fin 8, m1Int i k * m1Int j k) = if i = j then 8 else 0 := by
  decide

private lemma m1_sq : ∀ i j : Fin 8, m1Int i j * m1Int i j = 1 := by
  decide

private lemma m2_orth : ∀ i j : Fin 8,
    gsum (fun k => gmul (m2G i k) (gconj (m2G j k))) = if i = j then (8, 0) else (0, 0) := by
  decide

private lemma m2_norm : ∀ i j : Fin 8, gnorm2 (m2G i j) = 1 := by
  decide

private lemma m12_mub : ∀ i j : Fin 8,
    gnorm2 (gsum (fun k => gmul (m1Int k i, 0) (m2G k j))) = 8 := by
  decide

private noncomputable def c8 : ℂ := ((Real.sqrt 8)⁻¹ : ℝ)

private lemma c8_star : star c8 = c8 := by
  simp [c8]

private lemma c8_mul_c8 : c8 * c8 = (8 : ℂ)⁻¹ := by
  simp only [c8]
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  norm_num

private lemma norm_sq_c8 : ‖c8‖ ^ 2 = (1 / 8 : ℝ) := by
  simp only [c8, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), one_div]

private noncomputable def U1 : Matrix (Fin 8) (Fin 8) ℂ :=
  fun i j => c8 * (m1Int i j : ℂ)

private noncomputable def U2 : Matrix (Fin 8) (Fin 8) ℂ :=
  fun i j => c8 * toC (m2G i j)

private noncomputable def Ufam : Fin 3 → Matrix (Fin 8) (Fin 8) ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => U1
  | ⟨2, _⟩ => U2

private lemma U1_unitary : U1 ∈ Matrix.unitaryGroup (Fin 8) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, U1,
    star_mul', c8_star, star_intCast, Matrix.one_apply]
  have h1 : ∑ k : Fin 8, c8 * (m1Int i k : ℂ) * (c8 * (m1Int j k : ℂ)) =
      (c8 * c8) * ((∑ k : Fin 8, m1Int i k * m1Int j k : ℤ) : ℂ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [h1, c8_mul_c8, m1_orth i j]
  split_ifs <;> norm_num

private lemma U2_unitary : U2 ∈ Matrix.unitaryGroup (Fin 8) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, U2,
    star_mul', c8_star, Matrix.one_apply]
  have h1 : ∑ k : Fin 8, c8 * toC (m2G i k) * (c8 * star (toC (m2G j k))) =
      (c8 * c8) * toC (gsum (fun k => gmul (m2G i k) (gconj (m2G j k)))) := by
    rw [toC_gsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toC_mul, toC_conj]
    ring
  rw [h1, c8_mul_c8, m2_orth i j]
  split_ifs <;> simp [toC]

private lemma Ufam_unitary (α : Fin 3) : Ufam α ∈ Matrix.unitaryGroup (Fin 8) ℂ := by
  fin_cases α
  · exact one_mem _
  · exact U1_unitary
  · exact U2_unitary

private lemma mub_01 (i j : Fin 8) : ‖((Ufam 0)ᴴ * Ufam 1) i j‖ ^ 2 = 1 / (8 : ℝ) := by
  change ‖((1 : Matrix (Fin 8) (Fin 8) ℂ)ᴴ * U1) i j‖ ^ 2 = 1 / (8 : ℝ)
  rw [conjTranspose_one, one_mul]
  simp only [U1, norm_mul, mul_pow, norm_sq_c8, Complex.norm_intCast, sq_abs]
  have hsq : (m1Int i j : ℝ) ^ 2 = 1 := by
    rw [sq]
    exact_mod_cast m1_sq i j
  rw [hsq, mul_one]

private lemma mub_02 (i j : Fin 8) : ‖((Ufam 0)ᴴ * Ufam 2) i j‖ ^ 2 = 1 / (8 : ℝ) := by
  change ‖((1 : Matrix (Fin 8) (Fin 8) ℂ)ᴴ * U2) i j‖ ^ 2 = 1 / (8 : ℝ)
  rw [conjTranspose_one, one_mul]
  simp only [U2, norm_mul, mul_pow, norm_sq_c8, norm_sq_toC, m2_norm]
  norm_num

private lemma mub_12 (i j : Fin 8) : ‖((Ufam 1)ᴴ * Ufam 2) i j‖ ^ 2 = 1 / (8 : ℝ) := by
  change ‖(U1ᴴ * U2) i j‖ ^ 2 = 1 / (8 : ℝ)
  have hentry : (U1ᴴ * U2) i j =
      (8 : ℂ)⁻¹ * toC (gsum (fun k => gmul (m1Int k i, 0) (m2G k j))) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U1, U2, star_mul', c8_star,
      star_intCast]
    rw [toC_gsum, ← c8_mul_c8, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [toC_mul]
    simp only [toC, Int.cast_zero, zero_mul, add_zero]
    ring
  rw [hentry, norm_mul, mul_pow, norm_sq_toC, m12_mub i j]
  norm_num

private lemma mub_symm {A B : Matrix (Fin 8) (Fin 8) ℂ} (i j : Fin 8) :
    ‖(Bᴴ * A) i j‖ = ‖(Aᴴ * B) j i‖ := by
  have h : (Bᴴ * A) i j = star ((Aᴴ * B) j i) := by
    have hM : Bᴴ * A = (Aᴴ * B)ᴴ := by simp [Matrix.conjTranspose_mul]
    rw [hM, Matrix.conjTranspose_apply]
  rw [h, norm_star]

private lemma Ufam_mub (α β : Fin 3) (h : α ≠ β) (i j : Fin 8) :
    ‖((Ufam α)ᴴ * Ufam β) i j‖ ^ 2 = 1 / (8 : ℝ) := by
  fin_cases α <;> fin_cases β
  · exact absurd rfl h
  · exact mub_01 i j
  · exact mub_02 i j
  · rw [mub_symm]; exact mub_01 j i
  · exact absurd rfl h
  · exact mub_12 i j
  · rw [mub_symm]; exact mub_02 j i
  · rw [mub_symm]; exact mub_12 j i
  · exact absurd rfl h

-- Pure-integer sparse rank-1 decompositions of M8 and M8^Gamma
private abbrev SparseVec := List ((Fin 8 × Fin 8) × ℤ)
private abbrev Rank1Term := ℕ × SparseVec

private def vecEval (v : SparseVec) (p : Fin 8 × Fin 8) : ℤ :=
  (v.map (fun e => if e.1 = p then e.2 else 0)).sum

private def evalTerms (L : List Rank1Term) (p q : Fin 8 × Fin 8) : ℤ :=
  (L.map (fun t =>
    let vp := vecEval t.2 p
    if vp = 0 then 0 else (t.1 : ℤ) * (vp * vecEval t.2 q))).sum

private lemma evalTerms_eq (L : List Rank1Term) (p q : Fin 8 × Fin 8) :
    evalTerms L p q = (L.map (fun t => (t.1 : ℤ) * (vecEval t.2 p * vecEval t.2 q))).sum := by
  simp only [evalTerms]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  by_cases h : vecEval t.2 p = 0 <;> simp [h]

private def termsM8 : List Rank1Term := [
  (8, [((0,0),1), ((1,1),1), ((2,2),1), ((3,3),1), ((4,4),1), ((5,5),1), ((6,6),1), ((7,7),1)]),
  (8, [((0,1),1), ((3,2),1), ((4,5),1), ((7,6),1)]),
  (8, [((0,3),1), ((1,2),1), ((4,7),1), ((5,6),1)]),
  (8, [((0,4),1), ((1,5),1), ((2,6),1), ((3,7),1)]),
  (8, [((0,5),1), ((3,6),1), ((5,0),1), ((6,3),1)]),
  (8, [((0,7),1), ((1,6),1), ((6,1),1), ((7,0),1)]),
  (8, [((1,0),1), ((2,3),1), ((5,4),1), ((6,7),1)]),
  (8, [((1,4),1), ((2,7),1), ((4,1),1), ((7,2),1)]),
  (8, [((2,5),1), ((3,4),1), ((4,3),1), ((5,2),1)]),
  (8, [((4,0),1), ((5,1),1), ((6,2),1), ((7,3),1)]),
  (2, [((0,2),4), ((2,0),1), ((4,6),4), ((6,4),1)]),
  (24, [((0,2),1), ((4,6),-1)]),
  (2, [((1,3),4), ((3,1),1), ((5,7),4), ((7,5),1)]),
  (24, [((1,3),1), ((5,7),-1)]),
  (8, [((0,6),1), ((2,4),1), ((5,3),1), ((7,1),1)]),
  (16, [((2,4),1)]),
  (16, [((7,1),1)]),
  (8, [((1,7),1), ((3,5),1), ((4,2),1), ((6,0),1)]),
  (16, [((3,5),1)]),
  (16, [((6,0),1)]),
  (5, [((2,1),1), ((3,0),1), ((6,5),1), ((7,4),1)]),
  (3, [((2,1),1), ((3,0),-1), ((6,5),1), ((7,4),-1)])
]

private def termsM8G : List Rank1Term := [
  (8, [((0,0),1), ((2,2),1), ((5,5),1), ((7,7),1)]),
  (8, [((0,1),1), ((1,0),1), ((6,7),1), ((7,6),1)]),
  (8, [((0,3),1), ((3,0),1), ((5,6),1), ((6,5),1)]),
  (8, [((0,4),1), ((2,6),1), ((4,0),1), ((6,2),1)]),
  (8, [((0,5),1), ((1,4),1), ((4,1),1), ((5,0),1)]),
  (8, [((0,7),1), ((3,4),1), ((4,3),1), ((7,0),1)]),
  (8, [((1,1),1), ((3,3),1), ((4,4),1), ((6,6),1)]),
  (8, [((1,2),1), ((2,1),1), ((4,7),1), ((7,4),1)]),
  (8, [((1,5),1), ((3,7),1), ((5,1),1), ((7,3),1)]),
  (8, [((1,6),1), ((2,5),1), ((5,2),1), ((6,1),1)]),
  (8, [((2,3),1), ((3,2),1), ((4,5),1), ((5,4),1)]),
  (8, [((2,7),1), ((3,6),1), ((6,3),1), ((7,2),1)]),
  (2, [((0,2),4), ((1,3),4), ((2,0),1), ((3,1),1)]),
  (24, [((0,2),1), ((1,3),-1)]),
  (2, [((4,6),4), ((5,7),4), ((6,4),1), ((7,5),1)]),
  (24, [((4,6),1), ((5,7),-1)]),
  (8, [((0,6),1), ((1,7),1), ((4,2),1), ((5,3),1), ((2,4),1), ((3,5),1), ((6,0),1), ((7,1),1)]),
  (8, [((2,4),1), ((3,5),-1)]),
  (8, [((6,0),1), ((7,1),-1)]),
  (7, [((2,4),1), ((3,5),1), ((6,0),-1), ((7,1),-1)]),
  (1, [((2,4),1), ((3,5),1), ((6,0),1), ((7,1),1)])
]

private def matOfTerms (L : List Rank1Term) : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
  fun p q => (evalTerms L p q : ℂ)

private lemma matOfTerms_posSemidef (L : List Rank1Term) : (matOfTerms L).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext p q
    simp only [Matrix.conjTranspose_apply, matOfTerms, star_intCast, evalTerms_eq]
    congr 1
    congr 1
    refine List.map_congr_left fun t _ => ?_
    ring
  · intro x
    have hsum : star x ⬝ᵥ (matOfTerms L).mulVec x =
        (L.map (fun t => ((t.1 : ℝ) : ℂ) *
          (star (∑ q : Fin 8 × Fin 8, (vecEval t.2 q : ℂ) * x q) *
           (∑ q : Fin 8 × Fin 8, (vecEval t.2 q : ℂ) * x q)))).sum := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, matOfTerms, evalTerms_eq]
      have hl : ∀ p : Fin 8 × Fin 8,
          star (x p) * ∑ q : Fin 8 × Fin 8,
            ((L.map (fun t => (t.1 : ℤ) * (vecEval t.2 p * vecEval t.2 q))).sum : ℂ) * x q =
          (L.map (fun t => ((t.1 : ℝ) : ℂ) *
            ((star (x p) * (vecEval t.2 p : ℂ)) *
             ∑ q : Fin 8 × Fin 8, (vecEval t.2 q : ℂ) * x q))).sum := by
        intro p
        induction L with
        | nil => simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero]
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib,
            mul_add, ih]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          push_cast
          ring
      simp_rw [hl]
      clear hl
      induction L with
      | nil => simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero]
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
        congr 1
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        congr 1
        rw [star_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [star_mul, star_intCast]
    rw [hsum]
    clear hsum
    induction L with
    | nil => simp only [List.map_nil, List.sum_nil, le_refl]
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      refine add_nonneg ?_ ih
      refine mul_nonneg ?_ (star_mul_self_nonneg _)
      exact_mod_cast (Nat.zero_le a.1)

private noncomputable def rho : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
  (744 : ℂ)⁻¹ • matOfTerms termsM8

private lemma rho_posSemidef : rho.PosSemidef := by
  have hsmul : rho = ((744 : ℝ)⁻¹ : ℝ) • matOfTerms termsM8 := by
    ext p q
    simp [rho, Complex.real_smul]
  rw [hsmul]
  exact (matOfTerms_posSemidef termsM8).smul (by positivity : (0 : ℝ) ≤ (744 : ℝ)⁻¹)

private lemma sum_vecEval_int (f : Fin 8 × Fin 8 → ℤ) (v : SparseVec) :
    ∑ p : Fin 8 × Fin 8, f p * vecEval v p = (v.map (fun e => f e.1 * e.2)).sum := by
  induction v with
  | nil => simp [vecEval]
  | cons a tl ih =>
    simp only [vecEval, List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma sum_evalTerms_diag (L : List Rank1Term) :
    ∑ p : Fin 8 × Fin 8, evalTerms L p p =
    (L.map (fun t => (t.1 : ℤ) * (t.2.map (fun e => vecEval t.2 e.1 * e.2)).sum)).sum := by
  simp_rw [evalTerms_eq]
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    congr 1
    rw [← Finset.mul_sum, sum_vecEval_int]

private lemma m8_trace_fast :
    (termsM8.map (fun t => (t.1 : ℤ) * (t.2.map (fun e => vecEval t.2 e.1 * e.2)).sum)).sum = 744 := by
  decide

private lemma rho_trace : rho.trace = 1 := by
  simp only [rho, Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, matOfTerms]
  rw [← Finset.mul_sum]
  have h : (∑ p : Fin 8 × Fin 8, (evalTerms termsM8 p p : ℂ)) = (744 : ℂ) := by
    rw [← Int.cast_sum, sum_evalTerms_diag, m8_trace_fast]
    norm_num
  rw [h]
  norm_num

private lemma m8_pt_0 : ∀ j k l : Fin 8, evalTerms termsM8 (0, l) (k, j) = evalTerms termsM8G (0, j) (k, l) := by decide
private lemma m8_pt_1 : ∀ j k l : Fin 8, evalTerms termsM8 (1, l) (k, j) = evalTerms termsM8G (1, j) (k, l) := by decide
private lemma m8_pt_2 : ∀ j k l : Fin 8, evalTerms termsM8 (2, l) (k, j) = evalTerms termsM8G (2, j) (k, l) := by decide
private lemma m8_pt_3 : ∀ j k l : Fin 8, evalTerms termsM8 (3, l) (k, j) = evalTerms termsM8G (3, j) (k, l) := by decide
private lemma m8_pt_4 : ∀ j k l : Fin 8, evalTerms termsM8 (4, l) (k, j) = evalTerms termsM8G (4, j) (k, l) := by decide
private lemma m8_pt_5 : ∀ j k l : Fin 8, evalTerms termsM8 (5, l) (k, j) = evalTerms termsM8G (5, j) (k, l) := by decide
private lemma m8_pt_6 : ∀ j k l : Fin 8, evalTerms termsM8 (6, l) (k, j) = evalTerms termsM8G (6, j) (k, l) := by decide
private lemma m8_pt_7 : ∀ j k l : Fin 8, evalTerms termsM8 (7, l) (k, j) = evalTerms termsM8G (7, j) (k, l) := by decide

private lemma m8_pt_int (i j k l : Fin 8) :
    evalTerms termsM8 (i, l) (k, j) = evalTerms termsM8G (i, j) (k, l) := by
  fin_cases i
  · exact m8_pt_0 j k l
  · exact m8_pt_1 j k l
  · exact m8_pt_2 j k l
  · exact m8_pt_3 j k l
  · exact m8_pt_4 j k l
  · exact m8_pt_5 j k l
  · exact m8_pt_6 j k l
  · exact m8_pt_7 j k l

private lemma rhoΓ_posSemidef :
    Matrix.PosSemidef (fun (p q : Fin 8 × Fin 8) => rho (p.1, q.2) (q.1, p.2)) := by
  have heq : ((fun (p q : Fin 8 × Fin 8) => rho (p.1, q.2) (q.1, p.2)) : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ) =
      ((744 : ℝ)⁻¹ : ℝ) • matOfTerms termsM8G := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [rho, Matrix.smul_apply, smul_eq_mul, matOfTerms, Complex.real_smul]
    push_cast
    rw [m8_pt_int i j k l]
  rw [heq]
  exact (matOfTerms_posSemidef termsM8G).smul (by positivity : (0 : ℝ) ≤ (744 : ℝ)⁻¹)

-- Exact integer representation of 64 * W
private def w64G (p q : Fin 8 × Fin 8) : Gauss :=
  let d1 : ℤ := if p = q then 80 else 0
  let d2 : ℤ := if p = q ∧ p.2 = p.1 + 2 then -64 else 0
  let t1 : ℤ := -(∑ i : Fin 8, m1Int p.1 i * m1Int q.1 i * m1Int p.2 i * m1Int q.2 i)
  let t2 : Gauss := gsum (fun i =>
    gmul (gmul (m2G p.1 i) (gconj (m2G q.1 i)))
         (gmul (gconj (m2G p.2 i)) (m2G q.2 i)))
  (d1 + d2 + t1 - t2.1, -t2.2)

private lemma w_entry (p q : Fin 8 × Fin 8) :
    let P (α : Fin 3) (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℂ :=
      Matrix.vecMulVec (fun x => Ufam α x i) (star (fun x => Ufam α x i))
    let W : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
      (10 / 8 : ℂ) • 1 -
        (∑ l : Fin 8, Matrix.single (l, l + (2 : Fin 8)) (l, l + (2 : Fin 8)) (1 : ℂ)) -
        ∑ α ∈ (Finset.univ : Finset (Fin 3)).filter (fun α => α.val ≠ 0),
          ∑ i : Fin 8, Matrix.kronecker (P α i) ((P α i).map (star : ℂ → ℂ))
    W p q = (64 : ℂ)⁻¹ * toC (w64G p q) := by
  intro P W
  have hfilt : (Finset.univ : Finset (Fin 3)).filter (fun α => α.val ≠ 0) = {1, 2} := by
    decide
  have hshift : (∑ l : Fin 8, Matrix.single (l, l + (2 : Fin 8)) (l, l + (2 : Fin 8)) (1 : ℂ)) p q =
      if p = q ∧ p.2 = p.1 + 2 then (1 : ℂ) else 0 := by
    rw [Matrix.sum_apply]
    have : ∀ l : Fin 8,
        Matrix.single (l, l + (2 : Fin 8)) (l, l + (2 : Fin 8)) (1 : ℂ) p q =
        if l = p.1 ∧ p = q ∧ p.2 = p.1 + 2 then (1 : ℂ) else 0 := by
      intro l
      simp only [Matrix.single_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨hp, hq⟩
        have h1' : l = p.1 := congrArg Prod.fst hp
        exact ⟨h1', hp.symm.trans hq, by rw [← h1']; exact (congrArg Prod.snd hp).symm⟩
      · rintro ⟨hl, hpq, hp2⟩
        have hp : (l, l + 2) = p := Prod.ext hl (by rw [hl, hp2])
        exact ⟨hp, hp.trans hpq⟩
    simp_rw [this]
    by_cases hcond : p = q ∧ p.2 = p.1 + 2
    · rcases hcond with ⟨rfl, hp2⟩
      simp [hp2]
    · simp [hcond]
  have hP1 : (∑ i : Fin 8, Matrix.kronecker (P 1 i) ((P 1 i).map (star : ℂ → ℂ))) p q =
      (64 : ℂ)⁻¹ * ((∑ i : Fin 8, m1Int p.1 i * m1Int q.1 i * m1Int p.2 i * m1Int q.2 i : ℤ) : ℂ) := by
    rw [Matrix.sum_apply, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.map_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Ufam, U1, star_mul', c8_star, star_intCast]
    have h64 : c8 * c8 * (c8 * c8) = (64 : ℂ)⁻¹ := by
      rw [c8_mul_c8]; norm_num
    rw [← h64]
    push_cast
    ring
  have hP2 : (∑ i : Fin 8, Matrix.kronecker (P 2 i) ((P 2 i).map (star : ℂ → ℂ))) p q =
      (64 : ℂ)⁻¹ * toC (gsum (fun i =>
        gmul (gmul (m2G p.1 i) (gconj (m2G q.1 i)))
             (gmul (gconj (m2G p.2 i)) (m2G q.2 i)))) := by
    rw [Matrix.sum_apply, toC_gsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [P, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.map_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Ufam, U2, star_mul', c8_star, star_star]
    rw [toC_mul, toC_mul, toC_mul, toC_conj, toC_conj]
    have h64 : c8 * c8 * (c8 * c8) = (64 : ℂ)⁻¹ := by
      rw [c8_mul_c8]; norm_num
    rw [← h64]
    ring
  simp only [W, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hfilt,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Matrix.add_apply, hshift, hP1, hP2]
  simp only [w64G, toC]
  split_ifs <;> push_cast <;> ring

private lemma list_sum_mul_int (L : List ℤ) (c : ℤ) : L.sum * c = (L.map (· * c)).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [add_mul, ih]

private lemma sum_w64_evalTerms (L : List Rank1Term) :
    ∑ p : Fin 8 × Fin 8, ∑ q : Fin 8 × Fin 8, (w64G p q).1 * evalTerms L q p =
    (L.map (fun t => (t.1 : ℤ) *
      (t.2.map (fun e1 => (t.2.map (fun e2 => (w64G e1.1 e2.1).1 * e2.2 * e1.2)).sum)).sum)).sum := by
  simp_rw [evalTerms_eq]
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    congr 1
    have h1 : ∀ p : Fin 8 × Fin 8,
        ∑ q : Fin 8 × Fin 8, (w64G p q).1 * ((a.1 : ℤ) * (vecEval a.2 q * vecEval a.2 p)) =
        (a.1 : ℤ) * ((∑ q : Fin 8 × Fin 8, (w64G p q).1 * vecEval a.2 q) * vecEval a.2 p) := by
      intro p
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    simp_rw [h1, ← Finset.mul_sum, sum_vecEval_int]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun e1 _ => ?_)
    rw [list_sum_mul_int, List.map_map]
    rfl

private lemma w64_m8_trace_fast :
    (termsM8.map (fun t => (t.1 : ℤ) *
      (t.2.map (fun e1 => (t.2.map (fun e2 => (w64G e1.1 e2.1).1 * e2.2 * e1.2)).sum)).sum)).sum = -384 := by
  decide

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨Ufam, Ufam_unitary, rfl, Ufam_mub, (2 : Fin 8), rho,
    rho_posSemidef, rho_trace, rhoΓ_posSemidef, ?_⟩
  dsimp only
  have htr : Matrix.trace (((10 / 8 : ℂ) • 1 -
      (∑ l : Fin 8, Matrix.single (l, l + (2 : Fin 8)) (l, l + (2 : Fin 8)) (1 : ℂ)) -
      ∑ α ∈ (Finset.univ : Finset (Fin 3)).filter (fun α => α.val ≠ 0),
        ∑ i : Fin 8, Matrix.kronecker
          (Matrix.vecMulVec (fun x => Ufam α x i) (star (fun x => Ufam α x i)))
          ((Matrix.vecMulVec (fun x => Ufam α x i) (star (fun x => Ufam α x i))).map
            (star : ℂ → ℂ))) * rho) =
      (64 : ℂ)⁻¹ * (744 : ℂ)⁻¹ *
        ∑ p : Fin 8 × Fin 8, ∑ q : Fin 8 × Fin 8,
          toC (w64G p q) * (evalTerms termsM8 q p : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rho, Matrix.smul_apply, smul_eq_mul,
      matOfTerms]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [w_entry p q]
    ring
  rw [htr]
  have hre : ((64 : ℂ)⁻¹ * (744 : ℂ)⁻¹ *
      ∑ p : Fin 8 × Fin 8, ∑ q : Fin 8 × Fin 8,
        toC (w64G p q) * (evalTerms termsM8 q p : ℂ)).re =
      (64 : ℝ)⁻¹ * (744 : ℝ)⁻¹ *
        ((∑ p : Fin 8 × Fin 8, ∑ q : Fin 8 × Fin 8,
          (w64G p q).1 * evalTerms termsM8 q p : ℤ) : ℝ) := by
    have hcoeff : ((64 : ℂ)⁻¹ * (744 : ℂ)⁻¹ : ℂ) = (((64 : ℝ)⁻¹ * (744 : ℝ)⁻¹ : ℝ) : ℂ) := by
      norm_num
    rw [hcoeff, Complex.re_ofReal_mul]
    congr 1
    simp only [Complex.re_sum, toC, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    simp
  rw [hre, sum_w64_evalTerms, w64_m8_trace_fast]
  norm_num
