/-
Inversions of the upper half-space in the unit sphere and in arbitrary hemispheres.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceGeodesic
import Canon.Published.Hyperbolic.HalfSpace

/-!
# Inversions of the upper half-space

`Hyperbolic.HalfSpaceModel.inversion` is the inversion `x ↦ x / |x|²` of the upper half-space in the
unit sphere about the origin, and `Published.Hyperbolic.inversion c R` is the inversion in the
hemisphere of radius `R` about a point `c` of the bounding plane. The first one is the case `c = 0`,
`R = 1` of the second one. Conversely, the inversion in any hemisphere is the first one, conjugated
by the similarity `x ↦ R x + c` that takes the unit sphere to that hemisphere.

## Main results

* `Published.Links.HalfSpaceInversion.inversion_eq`: the inversions in the unit sphere agree.
* `Published.Links.HalfSpaceInversion.inversion_eq_conj`: the inversion in any hemisphere.
-/

noncomputable section

namespace Published.Links.HalfSpaceInversion

open _root_.Hyperbolic

variable {n : ℕ}

/-- The origin of the bounding plane is the origin of the space. -/
theorem vector_zero_zero : Published.Hyperbolic.vector (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Published.Hyperbolic.vector_last]
    rfl
  · rw [Published.Hyperbolic.vector_castSucc]
    rfl

/-- **The inversion in the unit sphere.** The isometry `Hyperbolic.HalfSpaceModel.inversion` of the
upper half-space is the inversion `Published.Hyperbolic.inversion` in the hemisphere of radius `1`
about the origin. -/
theorem inversion_eq :
    HalfSpaceModel.inversion (n := n) = Published.Hyperbolic.inversion 0 1 one_pos := by
  ext x
  refine Subtype.ext ?_
  change (‖x.1‖ ^ 2)⁻¹ • x.1 = EuclideanGeometry.inversion (Published.Hyperbolic.vector 0 0) 1 x.1
  rw [vector_zero_zero]
  simp [EuclideanGeometry.inversion, dist_zero_right]

/-- The similarity of the upper half-space with factor `s`, without rotation, that takes the origin
to the point `c` of the bounding plane is `x ↦ s x + c`. -/
theorem coe_similarity_refl (c : EuclideanSpace ℝ (Fin n)) (s : ℝ) (hs : 0 < s)
    (x : HalfSpaceModel n) :
    (Published.Hyperbolic.similarity s hs (LinearIsometryEquiv.refl ℝ _) c x).1 =
      s • x.1 + Published.Hyperbolic.vector c 0 := by
  change Published.Hyperbolic.vector (s • Published.Hyperbolic.base x + c) (s * x.height) = _
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Published.Hyperbolic.vector_last, PiLp.add_apply, Published.Hyperbolic.vector_last,
      add_zero]
    rfl
  · rw [Published.Hyperbolic.vector_castSucc, PiLp.add_apply, PiLp.add_apply,
      Published.Hyperbolic.vector_castSucc]
    rfl

/-- The inversion `Published.Hyperbolic.inversion` in the hemisphere of radius `R` about `c` is the
inversion `Hyperbolic.HalfSpaceModel.inversion` in the unit sphere, conjugated by the similarity
`x ↦ R x + c`. -/
theorem inversion_eq_conj (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) (hR : 0 < R) :
    Published.Hyperbolic.inversion c R hR =
      ((Published.Hyperbolic.similarity R hR (LinearIsometryEquiv.refl ℝ _) c).symm.trans
        HalfSpaceModel.inversion).trans
          (Published.Hyperbolic.similarity R hR (LinearIsometryEquiv.refl ℝ _) c) := by
  ext y
  obtain ⟨x, rfl⟩ :=
    (Published.Hyperbolic.similarity R hR (LinearIsometryEquiv.refl ℝ _) c).surjective y
  rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply, IsometryEquiv.symm_apply_apply]
  refine Subtype.ext ?_
  rw [coe_similarity_refl, HalfSpaceModel.inversion_apply_coe]
  change EuclideanGeometry.inversion (Published.Hyperbolic.vector c 0) R
    (Published.Hyperbolic.similarity R hR (LinearIsometryEquiv.refl ℝ _) c x).1 = _
  have hx : ‖x.1‖ ≠ 0 := (HalfSpaceModel.norm_coe_pos x).ne'
  rw [coe_similarity_refl, EuclideanGeometry.inversion, dist_eq_norm, vsub_eq_sub, vadd_eq_add,
    add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hR.le, smul_smul, smul_smul]
  congr 2
  field_simp

end Published.Links.HalfSpaceInversion

end
