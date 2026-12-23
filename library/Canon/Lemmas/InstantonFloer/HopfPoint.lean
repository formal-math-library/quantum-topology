/-
A point of the 3-sphere off the Hopf link of two great circles.
-/
import Canon.InstantonFloer.Natural
import Canon.Lemmas.InstantonFloer.HopfField
import Canon.Lemmas.InstantonFloer.HopfFn

/-!
# A point off the Hopf link

At the point `(3/5, 0, 4/5, 0)` the product `z₁ z₂` is not zero and the field `e₁` has length
one for its cone metric.
-/

open scoped Quaternion
open Metric

noncomputable section

namespace SingularInstanton

/-- A point of the sphere off the two circles of the Hopf link. -/
def hopfPoint : ℍ[ℝ] := ⟨3 / 5, 0, 4 / 5, 0⟩

/-- The point lies on the sphere and off the circles, and the cone metric there gives the field
`e₁` unit length. -/
theorem hopfPoint_spec :
    ‖hopfPoint‖ = 1 ∧ (∀ i θ, hopfPoint ≠ toQuaternion (greatHopf.link i θ)) ∧
      ∀ a, unitField (coneMetric hopfFn) (sphereField 0) a hopfPoint = if a = 0 then 1 else 0 := by
  have hn : ‖hopfPoint‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, sq, sq,
      ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    norm_num [hopfPoint]
  have hF : hopfFn hopfPoint ≠ 0 := fun h => by
    rw [hopfFn, coordOne_apply, coordTwo_apply, mul_eq_zero] at h
    simp [hopfPoint, Complex.ext_iff] at h
  refine ⟨hn, fun i θ e => hF ((exists_eq_greatHopf_link_iff hn).1 ⟨i, θ, e⟩), fun a => ?_⟩
  simp [unitField, sphereField, frameField, hn, coneMetric, frameDeriv_hopfFn_zero]

/-- At the point the first diagonal entry of the cone metric is `1` and the other entries of its
row vanish. -/
theorem coneMetric_hopfPoint (a : Fin 3) :
    coneMetric hopfFn hopfPoint 0 a = if a = 0 then 1 else 0 := by
  simp [coneMetric, frameDeriv_hopfFn_zero, Matrix.one_apply, eq_comm]

end SingularInstanton
