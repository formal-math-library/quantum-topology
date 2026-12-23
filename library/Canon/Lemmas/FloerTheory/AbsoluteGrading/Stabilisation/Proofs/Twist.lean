/-
The twist of a handle on the sewn surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Twist
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.OnceSwap

/-!
# The twist of a handle on the sewn surface

The twist of the torus is the identity on the coordinate at the puncture, so with the identity of
the old piece it gives a diffeomorphism of the sewn surface.  This is the identity near the old
piece, so it preserves the orientation.

## Main results

* `FloerTheory.AbsoluteGrading.exists_handleTwist`: the diffeomorphism.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

open Classical in
/-- A map of the torus that fixes the coordinate at the puncture, continued by the identity. -/
def extendTorusMap (C : BoundaryCoordinates X 1) (f : AngleTorus → AngleTorus)
    (q : ModelSurface C) : ModelSurface C :=
  if q ∈ (newMap C).target then newMap C (f ((newMap C).symm q)) else q

/-- The continuation fixes the old piece. -/
theorem extendTorusMap_oldMap {C : BoundaryCoordinates X 1} {f : AngleTorus → AngleTorus}
    (hf : ∀ y ∈ (torusCoordinates.coord 0).source, f y = y) {q : ModelSurface C}
    (hq : q ∈ (oldMap C).target) : extendTorusMap C f q = q := by
  by_cases h : q ∈ (newMap C).target
  · have hy := coord_of_oldMap_eq_newMap C ((oldMap C).map_target hq) ((newMap C).map_target h)
      (((oldMap C).right_inv hq).trans ((newMap C).right_inv h).symm)
    rw [extendTorusMap, if_pos h, hf _ hy.2.2.1, (newMap C).right_inv h]
  · rw [extendTorusMap, if_neg h]

omit [RiemannSurface X] in
/-- On the torus piece the continuation is the map. -/
theorem extendTorusMap_newMap (C : BoundaryCoordinates X 1) (f : AngleTorus → AngleTorus)
    {y : AngleTorus} (hy : y ∈ (newMap C).source) :
    extendTorusMap C f (newMap C y) = newMap C (f y) := by
  rw [extendTorusMap, if_pos ((newMap C).map_source hy), (newMap C).left_inv hy]

omit [RiemannSurface X] in
/-- An injective map that fixes the coordinate at the puncture keeps the piece of the torus. -/
theorem mapsTo_newMap_source {C : BoundaryCoordinates X 1} (hC : (C.coord 0).target = ball 0 4)
    {f : AngleTorus → AngleTorus} (hinj : Injective f)
    (hf : ∀ y ∈ (torusCoordinates.coord 0).source, f y = y) :
    MapsTo f (newMap C).source (newMap C).source := fun y hy => by
  by_cases h : f y ∈ (torusCoordinates.coord 0).source
  · rwa [hinj (hf _ h)]
  · rw [newMap_source C hC]
    exact notMem_small_disc torusCoordinates h

/-- The continuation of a smooth map is smooth. -/
theorem contMDiff_extendTorusMap {C : BoundaryCoordinates X 1}
    (hC : (C.coord 0).target = ball 0 4) {f : AngleTorus → AngleTorus} (hinj : Injective f)
    (hf : ∀ y ∈ (torusCoordinates.coord 0).source, f y = y)
    (hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (extendTorusMap C f) := fun q => by
  rcases mem_oldMap_target_or C q with hq | hq
  · exact contMDiffAt_id.congr_of_eventuallyEq
      (eventually_of_mem ((oldMap C).open_target.mem_nhds hq) fun _ => extendTorusMap_oldMap hf)
  · have h1 := (contMDiffOn_real (contMDiffOn_newMap C).2).contMDiffAt
      ((newMap C).open_target.mem_nhds hq)
    have h2 := (contMDiffOn_real (contMDiffOn_newMap C).1).contMDiffAt
      ((newMap C).open_source.mem_nhds
        (mapsTo_newMap_source hC hinj hf ((newMap C).map_target hq)))
    refine (h2.comp q ((hs _).comp q h1)).congr_of_eventuallyEq
      (eventually_of_mem ((newMap C).open_target.mem_nhds hq) fun p hp => ?_)
    exact if_pos hp

omit [RiemannSurface X] in
/-- Continuations of inverse maps are inverse. -/
theorem extendTorusMap_leftInverse {C : BoundaryCoordinates X 1}
    (hC : (C.coord 0).target = ball 0 4) {f g : AngleTorus → AngleTorus}
    (hgf : LeftInverse g f) (hf : ∀ y ∈ (torusCoordinates.coord 0).source, f y = y) :
    LeftInverse (extendTorusMap C g) (extendTorusMap C f) := fun q => by
  by_cases h : q ∈ (newMap C).target
  · have hy := (newMap C).map_target h
    conv_lhs => rw [← (newMap C).right_inv h]
    rw [extendTorusMap_newMap C f hy,
      extendTorusMap_newMap C g (mapsTo_newMap_source hC hgf.injective hf hy), hgf,
      (newMap C).right_inv h]
  · simp only [extendTorusMap, h, ↓reduceIte]

variable {D : PointedDiagram}

/-- **The twist of a handle.**  An orientation preserving diffeomorphism of the sewn surface fixes
the old piece, preserves the circle of second angle zero and carries that of first angle zero to
the twisted one. -/
theorem exists_handleTwist (C : BoundaryCoordinates D.Surface 1)
    (hC : (C.coord 0).target = ball 0 4) :
    ∃ e : ModelSurface C ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface C,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x ∈ (oldMap C).source, e (oldMap C x) = oldMap C x) ∧
      e '' range (newMap C ∘ torusLower) = range (newMap C ∘ torusLower) ∧
      e '' range (newMap C ∘ torusUpper) = range (newMap C ∘ twistCircle) := by
  have := (isOfType_modelSurface C D.isOfType).connectedSpace
  have hf : ∀ y ∈ (torusCoordinates.coord 0).source, puncturedTwist y = y :=
    fun y => puncturedTwist_eq_self
  have hg : ∀ y ∈ (torusCoordinates.coord 0).source, puncturedTwist.symm y = y := fun y hy => by
    conv_lhs => rw [← hf y hy]
    exact puncturedTwist.symm_apply_apply y
  let e : ModelSurface C ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface C :=
    { toFun := extendTorusMap C puncturedTwist
      invFun := extendTorusMap C puncturedTwist.symm
      left_inv := extendTorusMap_leftInverse hC puncturedTwist.symm_apply_apply hf
      right_inv := extendTorusMap_leftInverse hC puncturedTwist.apply_symm_apply hg
      contMDiff_toFun :=
        contMDiff_extendTorusMap hC puncturedTwist.injective hf puncturedTwist.contMDiff
      contMDiff_invFun :=
        contMDiff_extendTorusMap hC puncturedTwist.symm.injective hg puncturedTwist.symm.contMDiff }
  have he : ∀ q, e q = extendTorusMap C puncturedTwist q := fun _ => rfl
  have hsrc : ∀ {a : Circle → AngleTorus}, (∀ t, a t ∉ (torusCoordinates.coord 0).source) →
      e '' range (newMap C ∘ a) = newMap C '' (puncturedTwist '' range a) := fun {a} ha => by
    rw [range_comp (newMap C) a, image_image, image_image]
    refine image_congr fun y ⟨t, ht⟩ => ?_
    rw [he, extendTorusMap_newMap C _ (by
      rw [newMap_source C hC]; exact notMem_small_disc torusCoordinates (ht ▸ ha t))]
  refine ⟨e, ?_, fun x hx => extendTorusMap_oldMap hf ((oldMap C).map_source hx), ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ (oldMap C).source := by
      refine ⟨(C.coord 0).symm 1, ?_⟩
      rw [oldMap_source]
      rintro ⟨v, hv, he⟩
      rw [(C.coord 0).symm.injOn
        (hC ▸ closedBall_subset_ball (by norm_num) hv : v ∈ (C.coord 0).target)
        (show (1 : ℂ) ∈ (C.coord 0).target by rw [hC]; simp) he, mem_closedBall_zero_iff] at hv
      norm_num at hv
    exact det_mfderiv_pos_of_eventuallyEq_id (eventually_of_mem
      ((oldMap C).open_target.mem_nhds ((oldMap C).map_source hx))
      fun _ => extendTorusMap_oldMap hf)
  · rw [hsrc (a := torusLower) fun t => (mk_notMem_torusCoord_source t).1,
      image_puncturedTwist_lower, ← range_comp]
  · rw [hsrc (a := torusUpper) fun t => (mk_notMem_torusCoord_source t).2,
      ← range_comp, ← range_comp]
    rfl

end FloerTheory.AbsoluteGrading

end
