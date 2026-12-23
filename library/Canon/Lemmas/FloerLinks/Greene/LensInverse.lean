/-
The oriented lens spaces of inverse parameters.
-/
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Manifold3.LensSpace.Chirality
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.Manifold3.SphereQuotientOrientation
import Canon.Manifold3.OrientedLensSpace

/-!
# Oriented lens spaces with inverse parameters

The exchange of the two complex coordinates preserves the orientation of the sphere, so for
`q * q' ≡ 1` modulo `p` an oriented `L(p, q)` is an oriented `L(p, q')`.

## Main results

* `FloerLinks.Greene.isOrientedLensSpace_inverse`.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FloerLinks.Greene

open _root_.Manifold3

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
  finrank_real_complexPlane_eq_three_add_one

/-- The exchange of the two pairs of real coordinates preserves the orientation. -/
theorem preserves_swapPairs :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv Manifold.swapPairs) := by
  rw [Manifold.preserves_sphereEquiv_iff, Kirby.det_swapPairs]
  exact one_pos

/-- In complex coordinates it is the exchange of the coordinates. -/
theorem sphereEquiv_swapPairs_coordSphere (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Manifold.sphereEquiv Manifold.swapPairs (coordSphere x) =
      coordSphere (ComplexSphere.swap x) := by
  apply Subtype.ext
  change Manifold.swapPairs (coordSphere x : EuclideanSpace ℝ (Fin 4)) = _
  rw [Manifold.swapPairs_apply, coe_coordSphere, coe_coordSphere]
  ext i
  fin_cases i <;> simp

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {p : ℕ} {q q' : ℤ} {o : Manifold.Orientation I M}

/-- **`L(p, q)` is `L(p, q')`, orientations included, for `q q' ≡ 1` modulo `p`.** -/
theorem isOrientedLensSpace_inverse (h : IsOrientedLensSpace p q o)
    (hq : q * q' ≡ 1 [ZMOD p]) : IsOrientedLensSpace p q' o := by
  obtain ⟨hp, π, hπ, ho⟩ := h
  have hc : complexCoordinates = ⇑coordSphere := funext fun _ => Subtype.ext rfl
  rw [hc] at hπ
  refine ⟨hp, π ∘ Manifold.sphereEquiv Manifold.swapPairs, ?_, fun x => ?_⟩
  · have e : (π ∘ Manifold.sphereEquiv Manifold.swapPairs) ∘ coordSphere =
        (π ∘ coordSphere) ∘ ComplexSphere.swap :=
      funext fun x => congrArg π (sphereEquiv_swapPairs_coordSphere x)
    rw [hc, e]
    exact hπ.comp_swap hq
  · exact (ho (Manifold.sphereEquiv Manifold.swapPairs x)).comp (preserves_swapPairs x)
      (((isLocalDiffeomorph_of_comp_coordSphere hπ).contMDiff _).mdifferentiableAt (by simp))
      ((Manifold.contMDiff_sphereEquiv Manifold.swapPairs x).mdifferentiableAt (by simp))

end FloerLinks.Greene

end
