/-
The fibres of the suspension over the corners are crossed sections.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FactorSections
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Graded
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.RestingRegular

/-!
# The fibres over the corners

Over a corner of the planes the two subsets of the suspension are products, to the first order, of
the subsets of the fibre with real and with imaginary lines.  So the fibre is a crossed section with
right angles.  A strip in the fibre is in the suspension the product with the constant at the
corner, and its linearised equation is the sum of the two.

## Main results

* `SeidelSmith.IsSuspension.isCrossedSection`: the fibres are crossed sections.
* `SeidelSmith.IsSuspension.isLinearization_crossedRep`: the linearised equations of their strips.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The tangent spaces over a corner -/

/-- At a corner the tangent vectors of the axis are the real vectors. -/
theorem tangentVectors_realLine (b : Bool) :
    tangentVectors realLine (corner b) = {w : Fin 1 → ℂ | (w 0).im = 0} := by
  have e : realLine = ((↑) : puncturedPlane → Fin 1 → ℂ) ⁻¹' PlaneModel.realAxisTorus :=
    ext mem_realLine_iff
  rw [e, FarFloer.Sutured.tangentVectors_preimage_val]
  cases b
  · exact tangentVectors_realAxisTorus (z := -1) (by simp)
  · exact tangentVectors_realAxisTorus (z := 1) (by simp)

/-- At a corner the tangent vectors of the circle are the imaginary vectors. -/
theorem tangentVectors_unitCircle (b : Bool) :
    tangentVectors unitCircle (corner b) = {w : Fin 1 → ℂ | (w 0).re = 0} := by
  have e : unitCircle = ((↑) : puncturedPlane → Fin 1 → ℂ) ⁻¹' PlaneModel.puncturedCircleTorus :=
    ext mem_unitCircle_iff
  rw [e, FarFloer.Sutured.tangentVectors_preimage_val]
  cases b
  · refine (tangentVectors_puncturedCircleTorus (z := -1) (by simp) leftCorner.2).trans ?_
    simp
  · refine (tangentVectors_puncturedCircleTorus (z := 1) (by simp) rightCorner.2).trans ?_
    simp

/-- At a corner the tangent vectors of the two axes are the real vectors. -/
theorem tangentVectors_axes (b : Bool × Bool) :
    tangentVectors (d := 1 + 1) (realLine ×ˢ realLine) (corners b) = realVectors (1 + 1) := by
  rw [tangentVectors_prod]
  refine (congrArg₂ (fun A B : Set (Fin 1 → ℂ) => joinEquiv 1 1 '' (A ×ˢ B))
    (tangentVectors_realLine b.1) (tangentVectors_realLine b.2)).trans ?_
  ext w
  constructor
  · rintro ⟨⟨v, v'⟩, ⟨h, h'⟩, rfl⟩
    exact ((joinSplitting 1 1).mem_realVectors_iff v v').2
      ⟨fun k => Subsingleton.elim 0 k ▸ h, fun k => Subsingleton.elim 0 k ▸ h'⟩
  · intro h
    exact ⟨(joinEquiv 1 1).symm w, ⟨h 0, h 1⟩, (joinEquiv 1 1).apply_symm_apply w⟩

/-- At a corner the tangent vectors of the two circles are the imaginary vectors. -/
theorem tangentVectors_circles (b : Bool × Bool) :
    tangentVectors (d := 1 + 1) (unitCircle ×ˢ unitCircle) (corners b) =
      Gauge.mulI (1 + 1) '' realVectors (1 + 1) := by
  rw [tangentVectors_prod]
  refine (congrArg₂ (fun A B : Set (Fin 1 → ℂ) => joinEquiv 1 1 '' (A ×ˢ B))
    (tangentVectors_unitCircle b.1) (tangentVectors_unitCircle b.2)).trans ?_
  ext w
  constructor
  · rintro ⟨⟨v, v'⟩, ⟨h, h'⟩, rfl⟩
    refine ⟨-Complex.I • joinEquiv 1 1 (v, v'), ?_, by simp [smul_smul]⟩
    rw [← joinEquiv_smul]
    refine ((joinSplitting 1 1).mem_realVectors_iff _ _).2 ⟨fun k => ?_, fun k => ?_⟩
    · obtain rfl := Subsingleton.elim 0 k
      simpa using h
    · obtain rfl := Subsingleton.elim 0 k
      simpa using h'
  · rintro ⟨v, h, rfl⟩
    refine ⟨(joinEquiv 1 1).symm (Complex.I • v), ⟨?_, ?_⟩, (joinEquiv 1 1).apply_symm_apply _⟩
    · change (Complex.I * v 0).re = 0
      simpa using h 0
    · change (Complex.I * v 1).re = 0
      simpa using h 1

/-! ### The crossed sections -/

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]

/-- Multiplication by `i` is invertible. -/
theorem isUnit_mulI (n : ℕ) : IsUnit (Gauge.mulI n) :=
  (Units.mk (Gauge.mulI n) (-Gauge.mulI n) (by ext; simp [← mul_assoc])
    (by ext; simp [← mul_assoc])).isUnit

/-- The real vectors turned by the angles `-π/2` and by `i`. -/
theorem image_mulI_endRotation_corner (n : ℕ) : Gauge.mulI n ''
    (TR.endRotation (fun _ => -(Real.pi / 2)) 1 '' realVectors n) = realVectors n := by
  rw [endRotation_corner]
  simp [image_image, smul_smul]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {F : ℝ → M → M} {L₀ L₁ : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

/-- Where nothing moves the structure of the suspension is a product. -/
theorem IsSuspension.eq_blockMap (hA : IsSuspension J O A) (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : M × PlanePair} (hp : p.2 ∈ restRegion) : A s p =
      (blockMap (joinSplitting d (1 + 1)) (J (bend p.2) s p.1) (Gauge.mulI (1 + 1)) :
        (Fin (d + (1 + 1)) → ℂ) →L[ℝ] Fin (d + (1 + 1)) → ℂ) := by
  rw [hA.eq_product s hs _ fun h => hO _ h hp]
  refine ContinuousLinearMap.ext fun V => ?_
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d (1 + 1)).surjective V
  refine (shearedMap_joinEquiv _ _ a t).trans (Eq.trans ?_ (blockMap_join _ _ (a, t)).symm)
  rw [zero_apply, add_zero]
  rfl

/-- **The fibres over the corners are crossed sections.** -/
theorem IsSuspension.isCrossedSection (hA : IsSuspension J O A) (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (b : Bool × Bool) :
    IsCrossedSection (joinSplitting d (1 + 1)) (fun _ => -(Real.pi / 2))
      (fibreInclusion (corners b)) cornerNormal (J (bend (corners b))) A L₀
      (F (bend (corners b)) '' L₁) (restingSet L₀) (movingSet F L₁) := by
  refine isCrossedSection_fibreInclusion (isGeneric_corner _) (isUnit_mulI _) (fun _ => rfl)
    (fun s hs m => hA.eq_blockMap hO hs (corners_mem_restRegion b))
    (fun m hm => ⟨hm, (corner_mem b.1).1, (corner_mem b.2).1⟩)
    (fun m hm => ⟨(corner_mem b.1).2, (corner_mem b.2).2, hm⟩) (fun m _ => ?_) fun m _ => ?_
  · rw [restingSet, tangentVectors_prod, image_mulI_endRotation_corner]
    exact congrArg (fun B => joinEquiv d (1 + 1) '' (tangentVectors L₀ m ×ˢ B))
      (tangentVectors_axes b)
  · refine (tangentVectors_movingSet_corners b).trans ?_
    rw [tangentVectors_prod]
    exact congrArg (fun B => joinEquiv d (1 + 1) ''
      (tangentVectors (F (bend (corners b)) '' L₁) m ×ˢ B)) (tangentVectors_circles b)

/-! ### The linearised equation -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The linearised equation uses the path of structures near the strip only. -/
theorem _root_.HeegaardFloer.StripRep.IsLinearization.congr_path {r : StripRep d X}
    {K K' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (h : r.IsLinearization K)
    (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) (hK' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K')
    {S : Set X} (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ S, K s p = K' s p)
    (hr : ∀ p ∈ HeegaardFloer.strip, r.map p ∈ closure (interior S)) : r.IsLinearization K' := by
  intro ξ hξ p hp
  have hs : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.1
  obtain ⟨h₁, h₂⟩ := eq_and_fderiv_pathInChart_eq hK hK' hs (hS _ hs) (hr p ⟨hs, hp.2⟩)
  have hop : r.operator K' ξ p = r.operator K ξ p := by
    unfold StripRep.operator
    rw [h₁]
  rw [hop, ← h₁, ← h₂]
  exact h ξ hξ p hp

/-- **Over a corner linearised equations of the fibre are linearised equations of the
suspension.** -/
theorem IsSuspension.isLinearization_crossedRep (hA : IsSuspension J O A)
    (hO : ∀ p ∈ O, p.2 ∉ restRegion) (b : Bool × Bool) {x y : M}
    {φ : WhitneyClass L₀ (F (bend (corners b)) '' L₁) x y} {r : StripRep d M} (hr : r.IsOver φ)
    (hlin : r.IsLinearization (J (bend (corners b)))) :
    (crossedRep (joinSplitting d (1 + 1)) (fun _ => -(Real.pi / 2)) (fibreInclusion (corners b))
      cornerNormal r).IsLinearization A := by
  have hJ := hA.isAlmostComplexPath_fibre (corners b)
  have hI := isAlmostComplexPath_complexStructurePath_planePair
  refine (isLinearization_crossedRep_fibreInclusion hI (isUnit_mulI _)
    (Sα := realLine ×ˢ realLine) (Sβ := unitCircle ×ˢ unitCircle)
    ⟨(corner_mem b.1).1, (corner_mem b.2).1⟩ ⟨(corner_mem b.1).2, (corner_mem b.2).2⟩
    ((tangentVectors_axes b).trans (image_mulI_endRotation_corner _).symm)
    (tangentVectors_circles b) hJ hr hlin).congr_path
      (isAlmostComplexPath_prodPath hJ hI) hA.isAlmostComplexPath
      (S := {p | p.2 ∈ restRegion ∧ bend p.2 = bend (corners b)}) (fun s hs p hp => ?_)
      fun p _ => ?_
  · refine (prodPath_apply _ _ s p).trans (Eq.trans ?_ (hA.eq_blockMap hO hs hp.1).symm)
    rw [hp.2]
    rfl
  · have h := mem_closure_interior_rest (corners_mem_restRegion b)
    rw [← mem_preimage (f := Prod.snd) (a := (r.map p, corners b)),
      isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd] at h
    refine closure_mono (interior_maximal (fun q hq => ?_)
      (isOpen_interior.preimage continuous_snd)) h
    have h' := interior_subset (mem_preimage.1 hq)
    exact h'

end SeidelSmith
