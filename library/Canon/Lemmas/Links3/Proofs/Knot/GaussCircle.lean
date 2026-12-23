import Canon.Lemmas.Links3.Proofs.Knot.CurveSolidAngle
import Canon.Other.Proofs.Lemmas.Knot.GaussPhase.Winding

/-!
# The phase of a closed curve is its solid angle on the unit circle

`Canon.gaussCircle` sends a point of space to the unit complex number whose angle is half the solid
angle that a closed curve of period one spans there.  The official `Published3.solidAngle` is the
solid angle of a closed curve of period `2π`, divided by `4π` and read modulo `1`.  For a
continuously differentiable closed curve the standard map from the numbers modulo `1` to the unit
circle takes the second to the first, with no change of sign, at every point of space.

## Main result

* `Published3.Links.gaussCircle_eq_toCircle_solidAngle`: the two agree.
-/

open Real

namespace Published3.Links

open Canon (IsPoleAt gaussCircle gaussPhase)

/-- **The phase is the solid angle**: the phase `Canon.gaussCircle` of a closed curve of period one
is the official solid angle `Published3.solidAngle` of the same curve run with period `2π`, moved to
the unit circle. -/
theorem gaussCircle_eq_toCircle_solidAngle {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1) (x : EuclideanSpace ℝ (Fin 3)) :
    gaussCircle γ x = (solidAngle (fun t => γ ((2 * π)⁻¹ * t)) x).toCircle := by
  rw [← gaussSolidAngle_eq_solidAngle hγ hp]
  by_cases hx : ∀ s, γ s ≠ x
  · obtain ⟨a, ha⟩ := Canon.exists_isPoleAt hγ hx
    rw [Canon.GaussIntegral.solidAngle_eq hγ hp hx ha.1 ha.2, AddCircle.toCircle_apply_mk]
    refine Circle.ext ?_
    rw [Canon.coe_gaussCircle, Canon.gaussPhase_eq hγ hp hx ha, Circle.coe_exp,
      Canon.GaussIntegral.primitive, Canon.GaussIntegral.potential]
    congr 3
    field_simp
    ring
  · push Not at hx
    obtain ⟨s, rfl⟩ := hx
    have h : ¬∃ a, IsPoleAt γ (γ s) a := fun ⟨a, _, h⟩ => h s (by simp)
    have h' : Canon.GaussIntegral.poleDirection γ (γ s) = 0 := dif_neg h
    refine Circle.ext ?_
    rw [Canon.coe_gaussCircle, gaussPhase, dif_neg h, Canon.GaussIntegral.solidAngle, h',
      Canon.GaussIntegral.potential]
    simp [Canon.GaussIntegral.polePotential, Canon.GaussIntegral.triple_def]

end Published3.Links
