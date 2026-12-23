/-
The closure of a knot of the 3-sphere whose complement has an angle without critical points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.VisibleClosure
import Canon.Sutured.KnotClosure.Models.AngleClosure

/-!
# The closure of a knot of the 3-sphere with an angle

The complement of a fibred knot has an angle without critical points that near the knot is the
direction.  Its collapse is a Seifert map.

## Main results

* `InstantonKnot.isSeifertMap_collapse`: the Seifert map.
* `InstantonKnot.sameClassOn_cappedFun_id`: the class of the angle on the closure.
-/

noncomputable section

open Set Filter Function Topology Metric
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}
  (hθ : ∀ x ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
  (hT : ∀ j t (w : ℂ), w ≠ 0 → θ (T j (t, w)) = w / (‖w‖ : ℂ))
include hθ hT

/-- The collapse of the angle is a Seifert map. -/
theorem isSeifertMap_collapse (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hg : ∃ g, Surface.IsOfType ↥(K.carrier ∪ {x | θ x = 1}) g 1 0) :
    IsSeifertMap T (K.carrier ∪ {x | θ x = 1}) 1 fun y => collapse 1 (θ y) where
  preservesOrientation := ho
  isSeifertSurface := isSeifertSurface_page hθ hT hg
  pos := one_pos
  le_one := le_rfl
  contMDiffOn y hy := ((contDiffAt_collapse one_pos le_rfl (hθ y hy).2.1).contMDiffAt.comp y
    (hθ y hy).1).contMDiffWithinAt
  norm_eq_one y hy := norm_collapse one_pos le_rfl (hθ y hy).2.1
  eq_one_iff y hy := (collapse_eq_one_iff one_pos le_rfl (hθ y hy).2.1).trans
    (or_iff_right hy).symm
  angularForm_ne_zero y hy h := by
    have hK : IsOpen K.carrierᶜ := (GaugeAnalysis.isCompact_carrier K).isClosed.isOpen_compl
    rw [collapse_eq_one_iff one_pos le_rfl (hθ y hy).2.1] at h
    have hd := (hθ y hy).1.mdifferentiableAt (by simp)
    exact angularForm_collapse_ne_zero one_pos le_rfl hd h
      (Supplements.mfderiv_im_ne_zero_of_norm
        (eventually_of_mem (hK.mem_nhds hy) fun x hx => (hθ x hx).2.1) h hd (hθ y hy).2.2)
  apply_tube t w hw _ := by rw [hT 0 t w hw]

/-- The angle on the closure has the class of the capped Seifert surface. -/
theorem sameClassOn_cappedFun_id (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hg : ∃ g, Surface.IsOfType ↥(K.carrier ∪ {x | θ x = 1}) g 1 0) :
    SameClassOn univ (cappedFun T θ id)
      (seifertClosure (isSeifertMap_collapse hθ hT ho hg)).cappedDual := by
  have h1 := sameClassOn_collapse (isCircleMap_cappedFun_id hθ hT)
  rwa [← funext (Supplements.cappedFun_collapse hT)] at h1

end FurtherProofs.InstantonKnot

end
