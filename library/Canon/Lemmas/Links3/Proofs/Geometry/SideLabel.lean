import Canon.Lemmas.LowDimensionalTopology.Tower.ChainSides
import Canon.Published2.Arrangement.SignVector

/-!
# Closed sides and sign vectors

For finitely many affine functions a point can be labelled by the closed sides on which it lies or
by the signs of the values.

## Main results

* `Published3.Links.SideLabels.mem_sideLabel_iff`: a point lies on a closed side exactly when its
  sign vector does not have the opposite sign.
* `Published3.Links.SideLabels.sideLabel_eq_iff`, `sideLabel_le_iff`: two points have the same sides
  exactly when they have the same sign vector, and one of them has more sides exactly when its sign
  vector is a face of the other one.
-/

namespace Published3.Links.SideLabels

open LowDimensionalTopology.Tower Published2.Arrangement

variable {J E : Type*} [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] (h : J → E →ᵃ[ℝ] ℝ)

/-- A point lies on a closed side exactly when its sign is not the opposite one. -/
theorem mem_sideLabel_iff (x : E) (j : J) (b : Bool) :
    (j, b) ∈ OrderDual.ofDual (sideLabel h x) ↔ signVector h x j ≠ if b then -1 else 1 := by
  cases b <;> simp [sideLabel, signVector, sign_eq_one_iff, sign_eq_neg_one_iff]

/-- **Faces.** A point lies on all the closed sides of another one exactly when its sign vector is a
face of the other one. -/
theorem sideLabel_le_iff (x y : E) :
    sideLabel h y ≤ sideLabel h x ↔ IsFace (signVector h y) (signVector h x) := by
  rw [LowDimensionalTopology.Tower.sideLabel_le_iff]
  refine forall_congr' fun j => ?_
  unfold signVector
  generalize h j x = a
  generalize h j y = b
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb <;>
    simp [*, le_of_lt]

/-- **Sign vectors.** Two points lie on the same closed sides exactly when they have the same sign
vector. -/
theorem sideLabel_eq_iff (x y : E) :
    sideLabel h x = sideLabel h y ↔ signVector h x = signVector h y := by
  rw [le_antisymm_iff, sideLabel_le_iff, sideLabel_le_iff]
  refine ⟨fun ⟨h1, h2⟩ => funext fun j => ?_, fun h => ?_⟩
  · by_cases hx : signVector h x j = 0
    · by_contra hne
      exact hne (h2 j fun hy => hne (hx.trans hy.symm)).symm
    · exact h1 j hx
  · rw [h]
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end Published3.Links.SideLabels
