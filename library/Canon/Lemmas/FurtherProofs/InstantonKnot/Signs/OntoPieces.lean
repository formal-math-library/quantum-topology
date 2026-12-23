/-
Operators which split in the limit into an operator which is onto.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Beside
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Exhausting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# Operators which split in the limit and are onto

A manifold with a long neck is cut in the middle of the neck.  If an operator is onto on the pieces,
then the operators which split into it in the limit are onto in the end.

## Main results

* `FurtherProofs.InstantonKnot.IsExhausting.eventually_surjective`
* `FurtherProofs.InstantonKnot.surjective_beside`: operators side by side.
-/

open Filter Function Set

namespace FurtherProofs.InstantonKnot

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] {ι : Type*} {l : Filter ι}
  {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] {P : ∀ i, Pieces (E i) (F i) E' F'}
  {T : ∀ i, E i →L[ℝ] F i} {S : E' →L[ℝ] F'}

/-- **In the end the operators are onto** if the operator on the pieces is. -/
theorem IsExhausting.eventually_surjective (hP : IsExhausting l P) (hT : IsSplitting l P T S)
    (hS : Surjective S) : ∀ᶠ i in l, Surjective (T i) := by
  obtain ⟨R, -⟩ := S.exists_nonlinearRightInverse_of_surjective (LinearMap.range_eq_top.2 hS)
  obtain ⟨c, hc1, hcR, hc⟩ := hP.exists_one_le R.nnnorm
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  filter_upwards [hc, hT (1 / (2 * c ^ 2)) (by positivity)] with i hi h y
  let R' : ((P i).glueF ∘L S).NonlinearRightInverse :=
    { toFun := fun w => R ((P i).cutF w)
      nnnorm := ⟨c ^ 2, by positivity⟩
      bound' := fun w => by
        refine (R.bound _).trans ((mul_le_mul hcR (hi.norm_cutF w) (norm_nonneg _) hc0.le).trans_eq
          ?_)
        show c * (c * ‖w‖) = c ^ 2 * ‖w‖
        ring
      right_inv' := fun w => by
        show (P i).glueF (S (R ((P i).cutF w))) = w
        rw [R.right_inv, (P i).glueF_cutF] }
  have h1 : ApproximatesLinearOn (T i ∘L (P i).glue) ((P i).glueF ∘L S) univ
      ⟨1 / (2 * c ^ 2), by positivity⟩ := fun u _ v _ => by
    rw [← map_sub]
    exact h.comm_glue (u - v)
  have h2 := h1.surjOn_closedBall_of_nonlinearRightInverse R' (b := 0)
    (ε := 2 * c ^ 2 * ‖y‖) (by positivity) (subset_univ _)
  obtain ⟨u, -, hu⟩ := h2 (a := y) (by
    rw [map_zero, mem_closedBall_zero_iff]
    refine le_of_eq ?_
    show ‖y‖ = ((c ^ 2)⁻¹ - 1 / (2 * c ^ 2)) * (2 * c ^ 2 * ‖y‖)
    field_simp
    ring)
  exact ⟨(P i).glue u, hu⟩

/-- **Operators side by side** are onto if both are. -/
theorem surjective_beside {E₁ E₂ F₁ F₂ U₁ U₂ W₁ W₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₁]
    [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedAddCommGroup U₁]
    [NormedSpace ℝ U₁] [NormedAddCommGroup U₂] [NormedSpace ℝ U₂] [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] {S₁ : E₁ × U₁ →L[ℝ] F₁ × W₁}
    {S₂ : E₂ × U₂ →L[ℝ] F₂ × W₂} (h₁ : Surjective S₁) (h₂ : Surjective S₂) :
    Surjective (beside S₁ S₂) := by
  rintro ⟨⟨a, b⟩, c, d⟩
  obtain ⟨x, hx⟩ := h₁ (a, c)
  obtain ⟨y, hy⟩ := h₂ (b, d)
  exact ⟨((x.1, y.1), x.2, y.2), by rw [beside_apply, hx, hy]⟩

end FurtherProofs.InstantonKnot
