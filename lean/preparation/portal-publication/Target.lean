import Mathlib

open Matrix
open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  ∃ U : Fin 3 → Matrix (Fin 8) (Fin 8) ℂ,
    (∀ α, U α ∈ Matrix.unitaryGroup (Fin 8) ℂ) ∧
    U 0 = 1 ∧
    (∀ α β, α ≠ β → ∀ i j, ‖((U α)ᴴ * U β) i j‖ ^ 2 = 1 / (8 : ℝ)) ∧
    ∃ s : Fin 8, ∃ ρ : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ,
      let P (α : Fin 3) (i : Fin 8) : Matrix (Fin 8) (Fin 8) ℂ :=
        Matrix.vecMulVec (fun x => U α x i) (star (fun x => U α x i))
      let W : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
        (10 / 8 : ℂ) • 1 -
          (∑ l : Fin 8, Matrix.single (l, l + s) (l, l + s) (1 : ℂ)) -
          ∑ α ∈ (Finset.univ : Finset (Fin 3)).filter (fun α => α.val ≠ 0),
            ∑ i : Fin 8, Matrix.kronecker (P α i) ((P α i).map (star : ℂ → ℂ))
      let ρΓ : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
        fun (i, j) (k, l) => ρ (i, l) (k, j)
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρΓ.PosSemidef ∧
        (Matrix.trace (W * ρ)).re < 0
