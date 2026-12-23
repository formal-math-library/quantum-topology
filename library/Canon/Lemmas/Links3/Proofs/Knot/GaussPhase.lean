import Canon.Lemmas.Links3.Proofs.Knot.CurveSolidAngle
import Canon.Other.Proofs.Lemmas.Knot.Linking.GaussPhase

/-!
# The phase of a closed curve is its solid angle, read on the unit circle

The phase `Canon.gaussPhase` of a closed curve at a point is the complex number `exp (i Ω / 2)`,
where `Ω` is the solid angle of the curve at the point.  The official solid angle
`Published3.solidAngle` is `Ω / 4π` modulo `1`, so the phase is its image under the isomorphism
from `ℝ / ℤ` to the unit circle.
-/

open Real

namespace Published3.Links.GaussPhase

/-- The phase of a continuously differentiable closed curve of period one, at any point of space,
is the solid angle of the same curve run with period `2π`, read on the unit circle. -/
theorem gaussPhase_eq_toCircle_solidAngle {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1) (x : EuclideanSpace ℝ (Fin 3)) :
    Canon.gaussPhase γ x =
      AddCircle.toCircle (solidAngle (fun t => γ ((2 * π)⁻¹ * t)) x) := by
  rw [← gaussSolidAngle_eq_solidAngle hγ hp x]
  by_cases hx : ∀ s, γ s ≠ x
  · obtain ⟨a, ha⟩ := Canon.exists_isPoleAt hγ hx
    rw [Canon.gaussPhase_eq hγ hp hx ha, Canon.GaussIntegral.solidAngle_eq hγ hp hx ha.1 ha.2,
      AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 3
    rw [div_one]
    change Canon.GaussIntegral.potential γ a x / 2 = _
    field_simp
    ring
  · push Not at hx
    obtain ⟨s, rfl⟩ := hx
    have h1 : ¬∃ a, Canon.IsPoleAt γ (γ s) a := fun ⟨a, _, h⟩ => h s (by simp)
    have h2 : Canon.GaussIntegral.poleDirection γ (γ s) = 0 :=
      dif_neg fun ⟨a, _, h⟩ => h s (by simp)
    rw [Canon.gaussPhase, dif_neg h1, Canon.GaussIntegral.solidAngle, h2,
      Canon.GaussIntegral.potential]
    simp [Canon.GaussIntegral.polePotential, Canon.GaussIntegral.triple_def]

end Published3.Links.GaussPhase
