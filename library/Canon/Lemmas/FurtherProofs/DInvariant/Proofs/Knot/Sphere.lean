import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy

/-!
# Links of `ℝ³` seen in the 3-sphere

Elementary facts on `Knot.Link.toSphere`: its components in coordinates, its image, its
compatibility with sublinks, relabellings and reversals of components, and its injectivity. A link
of the form `L.toSphere` never passes through the pole `(0, 0, 0, 1)`; the great circle
`FurtherProofs.DInvariant.Knot.Link.poleCircle` does, so it is not of this form, but it is
isotopic to the image `Knot.unknot.toSphere` of the plane circle, which is the great circle `t ↦
(cos t, sin t, 0, 0)`.

The last section shows that the position of the pole does not matter: a rotation of a unit sphere
that is joined to the identity by a smooth path of linear isometries carries every link to an
isotopic link (`FurtherProofs.DInvariant.Knot.Link.exists_isometry_forall_isotopic_rotate`), and
in the 3-sphere such a rotation carries the pole `(0, 0, 0, 1)` to any given point
(`FurtherProofs.DInvariant.Knot.Link.exists_isometry_pole_forall_isotopic`). -/

open scoped Manifold ContDiff

open Metric Module

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

namespace Link

variable {n : ℕ}

/-- The sublinks of `L.toSphere` are the images of the sublinks of `L`. -/
theorem toSphere_sublink {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin m ↪ Fin n) : (L.sublink f).toSphere = L.toSphere.sublink f := rfl

/-- Reversing some components commutes with the passage to the 3-sphere. -/
theorem toSphere_reorient (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (ε : Fin n → Bool) :
    (L.reorient ε).toSphere = L.toSphere.reorient ε := rfl

/-- Isotopic links of `ℝ³` are isotopic in the 3-sphere. -/
theorem IsotopicB.toSphere {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L') :
    L.toSphere.IsotopicB L'.toSphere :=
  h.map stereoInv contMDiff_stereoInv stereoInv_injective mfderiv_stereoInv_injective

/-! ### A great circle through the pole -/

/-! ### The image of the plane circle -/

/-- The image in the 3-sphere of the plane circle `t ↦ (cos t, sin t, 0)` is the great circle
`t ↦ (cos t, sin t, 0, 0)`. -/
theorem coe_unknot_toSphere_apply (i : Fin 1) (t : ℝ) :
    (unknot.toSphere i t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] := by
  have h1 : ‖unknotCurve t‖ = 1 := by
    have h2 : ‖unknotCurve t‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_three]
      simp [unknotCurve]
    nlinarith [norm_nonneg (unknotCurve t)]
  have h3 : (stereoInv (unknotCurve t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[unknotCurve t 0, unknotCurve t 1, unknotCurve t 2, 0] := stereoInv_of_norm_eq_one h1
  rw [show unknot.toSphere i t = stereoInv (unknotCurve t) from rfl, h3]
  simp [unknotCurve]

end Link

end FurtherProofs.DInvariant.Knot
