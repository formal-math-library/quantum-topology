/-
Lemmas of `BendModel`, with lighter imports.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Level

/-!
# The model of a bend

The lemmas of `Bridge.Proofs.Sutured.Moves.BendModel` that the proofs of the Floer groups use.

## Main results

* `Sutured.Moves.birthSwap'`
* `Sutured.Moves.height_birthSwap'`
* `Sutured.Moves.norm_sq_eq_sum'`
-/

open Set Filter Function Real Canon Canon.BirthModel

open scoped ContDiff Topology

noncomputable section

namespace Sutured.Moves

theorem norm_sq_eq_sum' (p : Space) : ‖p‖ ^ 2 = p 0 ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  ring

/-- The symmetry of the model. -/
def birthSwap' : Space ≃ₗᵢ[ℝ] Space where
  toFun p := !₂[-p 0, p 2, p 1]
  invFun p := !₂[-p 0, p 2, p 1]
  map_add' p q := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    show ‖(!₂[-p 0, p 2, p 1] : Space)‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_sq_eq_sum', norm_sq_eq_sum' p]
    simp
    ring

theorem birthSwap_apply' (p : Space) : birthSwap' p = !₂[-p 0, p 2, p 1] := rfl

theorem height_birthSwap' (p : Space) :
    height 1 (-1) 0 (birthSwap' p) = -height 1 (-1) 0 p := by
  have hn : ‖birthSwap' p‖ = ‖p‖ := birthSwap'.norm_map p
  simp only [height, coeff, cutoff, hn]
  simp [birthSwap_apply']
  ring

end Sutured.Moves

end
