import Canon.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.OctahedronVolume
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Measure
import Canon.Other.Proofs.Manifold.Hyperbolic.Lobachevsky

/-!
# Hyperbolic volume in the upper half-space

The two models of hyperbolic three-space by points `(x, y, t)` with `t > 0` are the same space, and
both carry the measure `dx dy dt / t³`. The volume of the regular ideal tetrahedron, given in the
one place by the Lobachevsky function and in the other as a measure, is one number.

## Main results

* `Published3.Links.measurePreserving_halfSpaceEquiv`
* `Published3.Links.regularIdealTetrahedronVolume_eq_v3`
-/

noncomputable section

open MeasureTheory Real Set

namespace Published3.Links

/-- The points of the two models of the upper half-space with the same coordinates. -/
def halfSpaceEquiv : UpperHalfSpace ≃ₜ Canon.UpperHalfSpace3 where
  toFun p := ⟨⟨p.coe 0, p.coe 1⟩, p.coe 2, p.height_pos⟩
  invFun q := ⟨q.toEuclidean, q.height_pos⟩
  left_inv p := UpperHalfSpace.ext (PiLp.ext fun i => by fin_cases i <;> rfl)
  right_inv q := rfl
  continuous_toFun := Canon.UpperHalfSpace3.isInducing_toEuclidean.continuous_iff.2 <|
    continuous_induced_dom.congr fun p => PiLp.ext fun i => by fin_cases i <;> rfl
  continuous_invFun := continuous_induced_rng.2 Canon.UpperHalfSpace3.continuous_toEuclidean

/-- The identification of the two models keeps the coordinates. -/
@[simp] theorem toEuclidean_halfSpaceEquiv (p : UpperHalfSpace) :
    (halfSpaceEquiv p).toEuclidean = p.coe :=
  PiLp.ext fun i => by fin_cases i <;> rfl

/-- The identification of the two models carries the hyperbolic measure of the one to that of the
other. -/
theorem measurePreserving_halfSpaceEquiv :
    MeasurePreserving halfSpaceEquiv UpperHalfSpace.hyperbolicMeasure
      Canon.UpperHalfSpace3.hyperbolicMeasure := by
  have he := UpperHalfSpace.measurableEmbedding_halfSpace_coe
  have hm : Measurable halfSpaceEquiv := by
    have : BorelSpace UpperHalfSpace := ⟨by
      change MeasurableSpace.comap UpperHalfSpace.coe inferInstance =
        @borel _ (TopologicalSpace.induced UpperHalfSpace.coe inferInstance)
      rw [borel_comap, BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin 3))]⟩
    exact halfSpaceEquiv.continuous.measurable
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  have himage : UpperHalfSpace.coe '' (halfSpaceEquiv ⁻¹' s) =
      Canon.UpperHalfSpace3.toEuclidean '' s := by
    rw [← image_preimage_eq s halfSpaceEquiv.surjective, ← image_comp]
    simp
  rw [Measure.map_apply hm hs, Canon.UpperHalfSpace3.hyperbolicMeasure_apply hs,
    UpperHalfSpace.hyperbolicMeasure, withDensity_apply _ (hm hs), ← himage]
  change ∫⁻ p in _, (fun v : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (v 2 ^ 3)⁻¹) p.coe
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).comap UpperHalfSpace.coe = _
  rw [← he.lintegral_map (fun v : EuclideanSpace ℝ (Fin 3) => ENNReal.ofReal (v 2 ^ 3)⁻¹),
    he.restrict_comap, he.map_comap, Measure.restrict_restrict he.measurableSet_range,
    inter_eq_right.2 (image_subset_range _ _)]

/-- The volume of the regular ideal tetrahedron, three times the value of the Lobachevsky function
at `π / 3`, is the constant `v₃`. -/
theorem regularIdealTetrahedronVolume_eq_v3 :
    Canon.regularIdealTetrahedronVolume = Hyperbolic.v3 := by
  have h : Hyperbolic.UpperHalfSpace.hyperbolicVolume Hyperbolic.v3.regularIdealTetrahedron =
      ENNReal.ofReal (3 * Hyperbolic.lobachevsky (π / 3)) :=
    Hyperbolic.TetrahedronAux.volume_tetrahedron
  rw [Hyperbolic.v3, h, ENNReal.toReal_ofReal
    (by linarith [Hyperbolic.three_mul_lobachevsky_pi_div_three_bounds.1])]
  rfl

end Published3.Links
