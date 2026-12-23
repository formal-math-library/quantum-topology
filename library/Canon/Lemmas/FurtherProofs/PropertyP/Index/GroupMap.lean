/-
The action of the group of a twist on square integrable functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ReducedFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator

/-!
# The action on square integrable functions

An element `g` of the group of a twist, with an isometric action on the values, acts on the square
integrable functions; if it is its own inverse, the functions which it preserves are the range of an
orthogonal projection.  For a Klein four-group with generators `a` and `b` the projection onto the
twisted functions is the product of the two projections.

## Main definitions

* `FurtherProofs.PropertyP.groupMap`: the action of an element.
* `FurtherProofs.PropertyP.groupHalf`: the projection onto the functions which it preserves.

## Main results

* `FurtherProofs.PropertyP.reduces_groupHalf`: when the projection reduces an operator.
* `FurtherProofs.PropertyP.starProjection_twistedLp_eq`: the projection onto twisted functions.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N]
  {G : Type*} [Group G] [MulAction G N] {ι : Type*} [Fintype ι]
  {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}

/-- The element `g` of the group acts on square integrable functions by
`f ↦ (x ↦ (r g)⁻¹ (f (g x)))`. -/
def groupMap (ht : IsTwist e q) (r : G → V →L[ℝ] V) (g : G) :
    Lp V 2 (frameVolume e) →L[ℝ] Lp V 2 (frameVolume e) :=
  (r g⁻¹).compLpL 2 (frameVolume e) ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ (fun x : N => g • x)
      (ht.measurePreserving g)).toContinuousLinearMap

theorem coeFn_groupMap (ht : IsTwist e q) (r : G → V →L[ℝ] V) (g : G)
    (f : Lp V 2 (frameVolume e)) :
    groupMap ht r g f =ᵐ[frameVolume e] fun x => r g⁻¹ (f (g • x)) := by
  filter_upwards [(r g⁻¹).coeFn_compLp (Lp.compMeasurePreserving _ (ht.measurePreserving g) f),
    Lp.coeFn_compMeasurePreserving f (ht.measurePreserving g)] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

theorem groupMap_groupMap (ht : IsTwist e q) (hr : IsIsometricAction r V₀) {g : G}
    (hg : g * g = 1) (f : Lp V 2 (frameVolume e)) : groupMap ht r g (groupMap ht r g f) = f := by
  refine Lp.ext ?_
  have hinv : g⁻¹ = g := inv_eq_of_mul_eq_one_left hg
  filter_upwards [coeFn_groupMap ht r g (groupMap ht r g f),
    (ht.measurePreserving g).quasiMeasurePreserving.ae (coeFn_groupMap ht r g f)] with x h1 h2
  rw [h1, h2, ← hr.map_mul, smul_smul, hg, one_smul, ← mul_inv_rev, hg, inv_one]
  have := hr.inv_apply_apply 1 (f x)
  rwa [inv_one, ← hr.map_mul, one_mul] at this

theorem norm_groupMap (ht : IsTwist e q) (hr : IsIsometricAction r V₀) (g : G)
    (f : Lp V 2 (frameVolume e)) : ‖groupMap ht r g f‖ = ‖f‖ := by
  refine Eq.trans ?_ (Lp.norm_compMeasurePreserving f (ht.measurePreserving g))
  rw [Lp.norm_def, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae ?_)
  filter_upwards [(r g⁻¹).coeFn_compLp (Lp.compMeasurePreserving _ (ht.measurePreserving g) f)]
    with x h1
  exact (congrArg norm h1).trans (hr.norm_map _ _)

/-- The projection onto the functions which `g` preserves. -/
def groupHalf (ht : IsTwist e q) (r : G → V →L[ℝ] V) (g : G) :
    Lp V 2 (frameVolume e) →L[ℝ] Lp V 2 (frameVolume e) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + groupMap ht r g)

theorem groupHalf_apply (ht : IsTwist e q) (r : G → V →L[ℝ] V) (g : G)
    (f : Lp V 2 (frameVolume e)) :
    groupHalf ht r g f = (1 / 2 : ℝ) • (f + groupMap ht r g f) := rfl

theorem inner_groupMap (ht : IsTwist e q) (hr : IsIsometricAction r V₀) {g : G}
    (hg : g * g = 1) (f w : Lp V 2 (frameVolume e)) :
    ⟪groupMap ht r g f, w⟫ = ⟪f, groupMap ht r g w⟫ := by
  have h := (LinearIsometry.mk (groupMap ht r g).toLinearMap
    (norm_groupMap ht hr g)).inner_map_map f (groupMap ht r g w)
  rw [← h]
  show _ = ⟪groupMap ht r g f, groupMap ht r g (groupMap ht r g w)⟫
  rw [groupMap_groupMap ht hr hg]

/-- The projection reduces operators which commute with the element of the group. -/
theorem reduces_groupHalf (ht : IsTwist e q) (hr : IsIsometricAction r V₀) {g : G}
    (hg : g * g = 1) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {j T : X →L[ℝ] Lp V 2 (frameVolume e)}
    (h : ∀ a, ∃ b, j b = groupMap ht r g (j a) ∧ T b = groupMap ht r g (T a)) :
    Reduces j T (groupHalf ht r g) where
  idem f := by
    simp only [groupHalf_apply, map_smul, map_add, groupMap_groupMap ht hr hg]
    module
  symm f w := by
    simp only [groupHalf_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, inner_groupMap ht hr hg]
  map a := by
    obtain ⟨b, h1, h2⟩ := h a
    exact ⟨(1 / 2 : ℝ) • (a + b), by simp [groupHalf_apply, h1], by simp [groupHalf_apply, h2]⟩

/-- The actions of two elements compose. -/
theorem groupMap_mul (ht : IsTwist e q) (hr : IsIsometricAction r V₀) (g h : G)
    (f : Lp V 2 (frameVolume e)) :
    groupMap ht r (g * h) f = groupMap ht r h (groupMap ht r g f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_groupMap ht r (g * h) f, coeFn_groupMap ht r h (groupMap ht r g f),
    (ht.measurePreserving h).quasiMeasurePreserving.ae (coeFn_groupMap ht r g f)] with x h1 h2 h3
  rw [h1, h2, h3, ← hr.map_mul, mul_inv_rev, smul_smul]

/-- Twisted functions are preserved. -/
theorem groupMap_eq_self (ht : IsTwist e q) (hr : IsIsometricAction r V₀) (g : G)
    {f : Lp V 2 (frameVolume e)} (hf : f ∈ twistedLp r V₀ 2 (frameVolume e)) :
    groupMap ht r g f = f := by
  obtain ⟨f', h1, h2⟩ := hf
  refine Lp.ext ?_
  filter_upwards [coeFn_groupMap ht r g f, h1,
    (ht.measurePreserving g).quasiMeasurePreserving.ae h1] with x h3 h4 h5
  rw [h3, h4, h5, h2.smul, hr.inv_apply_apply]

/-- The projection onto the twisted functions for a group with two generators. -/
theorem starProjection_twistedLp_eq [FiniteDimensional ℝ V] [Finite G] (ht : IsTwist e q)
    (hr : IsIsometricAction r V₀)
    {a b : G} (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a)
    (hG : ∀ g, g = 1 ∨ g = a ∨ g = b ∨ g = a * b) {f : Lp V 2 (frameVolume e)}
    (hf : ∀ᵐ x ∂frameVolume e, f x ∈ V₀) :
    (twistedLp r V₀ 2 (frameVolume e)).starProjection f =
      groupHalf ht r b (groupHalf ht r a f) := by
  have hmem : ∀ (g : G) (w : Lp V 2 (frameVolume e)), (∀ᵐ x ∂frameVolume e, w x ∈ V₀) →
      ∀ᵐ x ∂frameVolume e, groupHalf ht r g w x ∈ V₀ := fun g w hw => by
    filter_upwards [hw, coeFn_groupMap ht r g w,
      (ht.measurePreserving g).quasiMeasurePreserving.ae hw,
      Lp.coeFn_smul (1 / 2 : ℝ) (w + groupMap ht r g w), Lp.coeFn_add w (groupMap ht r g w)]
      with x h1 h2 h3 h4 h5
    rw [groupHalf_apply, h4, Pi.smul_apply, h5, Pi.add_apply, h2]
    exact V₀.smul_mem _ (V₀.add_mem h1 (hr.map_mem _ _ h3))
  have hcomm : ∀ w : Lp V 2 (frameVolume e),
      groupMap ht r a (groupMap ht r b w) = groupMap ht r b (groupMap ht r a w) := fun w => by
    rw [← groupMap_mul ht hr, ← groupMap_mul ht hr, hab]
  have hone : ∀ w : Lp V 2 (frameVolume e), groupMap ht r 1 w = w := fun w => by
    have h := groupMap_mul ht hr 1 1 w
    rwa [groupMap_groupMap ht hr (mul_one 1), mul_one] at h
  have hfix : ∀ g, groupMap ht r g (groupHalf ht r b (groupHalf ht r a f)) =
      groupHalf ht r b (groupHalf ht r a f) := by
    have h1 : groupMap ht r a (groupHalf ht r b (groupHalf ht r a f)) =
        groupHalf ht r b (groupHalf ht r a f) := by
      simp only [groupHalf_apply, map_smul, map_add, groupMap_groupMap ht hr ha, hcomm]
      module
    have h2 : groupMap ht r b (groupHalf ht r b (groupHalf ht r a f)) =
        groupHalf ht r b (groupHalf ht r a f) := by
      simp only [groupHalf_apply, map_smul, map_add, groupMap_groupMap ht hr hb]
      module
    intro g
    rcases hG g with rfl | rfl | rfl | rfl
    · exact hone _
    · exact h1
    · exact h2
    · rw [groupMap_mul ht hr, h1, h2]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := twistedLp r V₀ 2 (frameVolume e))
    ((mem_twistedLp_iff fun g => (ht.measurePreserving g).quasiMeasurePreserving).2
      ⟨hmem b _ (hmem a f hf), fun g => ?_⟩) fun u hu => ?_
  · filter_upwards [coeFn_groupMap ht r g (groupHalf ht r b (groupHalf ht r a f))] with x h1
    rw [hfix] at h1
    have h2 := hr.inv_apply_apply g⁻¹ (groupHalf ht r b (groupHalf ht r a f) (g • x))
    rw [inv_inv] at h2
    rw [h1, h2]
  · rw [inner_sub_left, groupHalf_apply, groupHalf_apply]
    simp only [inner_smul_left, inner_add_left, inner_groupMap ht hr ha, inner_groupMap ht hr hb,
      groupMap_eq_self ht hr _ hu, map_smul, map_add]
    simp
    ring

/-- Translates of jets. -/
theorem exists_groupJet [FiniteDimensional ℝ V] (ht : IsTwist e q) (r : G → V →L[ℝ] V) (g : G)
    {he : IsLocalFrameOn I E ∞ e univ} (J : ↥(frameSobolevJets V he)) :
    ∃ K : ↥(frameSobolevJets V he), ∀ᵐ x ∂frameVolume e,
      K.1 x = (r g⁻¹ (J.1 (g • x)).1, fun i => r g⁻¹ ((J.1 (g • x)).2 i)) := by
  set F : N → V × (ι → V) := fun x => (r g⁻¹ (J.1 (g • x)).1, fun i => r g⁻¹ ((J.1 (g • x)).2 i))
  have hF : MemLp F 2 (frameVolume e) :=
    ((jetAction (ι := ι) r g⁻¹).comp_memLp'
      ((Lp.memLp J.1).comp_measurePreserving (ht.measurePreserving g)) :)
  have hFd : ∀ i, IsWeakFrameDeriv he i (fun x => (F x).1) fun x => (F x).2 i := fun i =>
    (isWeakFrameDeriv_comp_diffeomorph (F := ht.diffeomorph g) (fun x i => ht.mfderiv_smul g i x)
      (J.2 i)).clm_comp (r g⁻¹)
  exact ⟨sobolevJetOf he F hF hFd, sobolevJetOf_ae he F hF hFd⟩

end FurtherProofs.PropertyP
