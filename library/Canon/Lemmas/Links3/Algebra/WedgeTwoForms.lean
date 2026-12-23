/-
The wedge product of two alternating forms of degree two.
-/
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# The wedge product of two forms of degree two

* `Published3.Links.WedgeTwoForms.wedgeAt_self_apply`: the value of `ω ∧ ω` on four vectors.
-/

open Equiv

namespace Published3.Links.WedgeTwoForms

/-- The signed sum over the permutations of four letters, written out. -/
theorem sum_perm_four (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    let t : ℤ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun s a b c d => (s : ℝ) * F a b c d
    ∑ σ : Perm (Fin 4), ((Perm.sign σ : ℤ) : ℝ) * F (σ 0) (σ 1) (σ 2) (σ 3) =
      t 1 0 1 2 3 + (t (-1) 0 1 3 2 + (t (-1) 0 2 1 3 + (t 1 0 2 3 1 + (
        t (-1) 0 3 2 1 + (t 1 0 3 1 2 + (t (-1) 1 0 2 3 + (t 1 1 0 3 2 + (
        t 1 1 2 0 3 + (t (-1) 1 2 3 0 + (t 1 1 3 2 0 + (t (-1) 1 3 0 2 + (
        t (-1) 2 1 0 3 + (t 1 2 1 3 0 + (t 1 2 0 1 3 + (t (-1) 2 0 3 1 + (
        t 1 2 3 0 1 + (t (-1) 2 3 1 0 + (t (-1) 3 1 2 0 + (t 1 3 1 0 2 + (
        t 1 3 2 1 0 + (t (-1) 3 2 0 1 + (t 1 3 0 2 1 +
        (t (-1) 3 0 1 2 + 0))))))))))))))))))))))) := by
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The square of a form of degree two**: the value of `ω ∧ ω` on four vectors. -/
theorem wedgeAt_self_apply (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 4 → E) :
    Manifold.wedgeAt ω ω u = 2 * (ω ![u 0, u 1] * ω ![u 2, u 3] - ω ![u 0, u 2] * ω ![u 1, u 3] +
      ω ![u 0, u 3] * ω ![u 1, u 2]) := by
  have hanti : ∀ i j, ω ![u j, u i] = -ω ![u i, u j] := fun i j => by
    have h := ω.map_swap ![u i, u j] (i := 0) (j := 1) zero_ne_one
    refine (congrArg ω (funext fun k => ?_)).trans h
    fin_cases k <;> rfl
  have h := sum_perm_four fun a b c d => ω ![u a, u b] * ω ![u c, u d]
  have e : Manifold.wedgeAt ω ω u = (4 : ℝ)⁻¹ * ∑ σ : Perm (Fin 4), ((Perm.sign σ : ℤ) : ℝ) *
      (ω ![u (σ 0), u (σ 1)] * ω ![u (σ 2), u (σ 3)]) := by
    rw [Manifold.WedgeAlgebra.wedgeAt_apply]
    have h4 : ((Nat.factorial 2 : ℝ) * Nat.factorial 2)⁻¹ = (4 : ℝ)⁻¹ := by norm_num
    rw [h4, smul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
    refine congrArg₂ (· * ·) (congrArg ω (funext fun k => ?_)) (congrArg ω (funext fun k => ?_)) <;>
      fin_cases k <;> rfl
  rw [e, h]
  simp only [hanti 0 1, hanti 0 2, hanti 0 3, hanti 1 2, hanti 1 3, hanti 2 3]
  push_cast
  ring

end Published3.Links.WedgeTwoForms
