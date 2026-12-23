/-
Holomorphic functions on Riemann surfaces with boundary.
-/
import Canon.Lemmas.BareCurves.DoubleFunctions
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedMap

/-!
# Holomorphic functions on surfaces with boundary

A holomorphic function on a Riemann surface with boundary is only asked to be continuous on the
boundary.  If it is real there, it extends to the double, and if it has the modulus one there, it
extends to a map of the double to the sphere.

## Main results

* `GromovWitten.FixedMaps.IsHolomorphicMap.eq_of_not_countable`: the identity theorem.
* `GromovWitten.FixedMaps.IsHolomorphicMap.eq_zero_of_boundary`: functions that vanish on the
  boundary.
* `GromovWitten.FixedMaps.exists_double_map`: functions of modulus one on the boundary.
-/

open BareCurves BareCurves.Double BorderedRiemannSurface EuclideanHalfSpace Filter OnePoint Set
open Topology
open Canon.Models.RiemannSphereOnePoint
open scoped ComplexConjugate Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- An uncountable set in a space with a countable basis has an accumulation point in it. -/
theorem exists_mem_frequently {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {A : Set X} (hA : ¬ A.Countable) : ∃ a ∈ A, ∃ᶠ x in 𝓝[≠] a, x ∈ A := by
  by_contra! h
  have : DiscreteTopology A := discreteTopology_subtype_iff.2 fun x hx => by
    rw [← disjoint_iff, disjoint_principal_right]
    exact h x hx
  exact hA (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Holomorphic functions in terms of the parametrisations of the interior. -/
theorem isHolomorphicMap_iff {f : S → ℂ} : IsHolomorphicMap ℂ f ↔
    Continuous f ∧ ∀ e ∈ atlas (EuclideanHalfSpace 2) S,
      DifferentiableOn ℂ (f ∘ insideParam e) (insideTarget e) :=
  and_congr Iff.rfl (forall₂_congr fun _ _ => mdifferentiableOn_iff_differentiableOn)

/-- A holomorphic function on some components of a surface, extended by zero. -/
theorem IsHolomorphicMap.piecewise {f : S → ℂ} (hf : IsHolomorphicMap ℂ f) {K : Set S}
    (hK : IsClopen K) [∀ s, Decidable (s ∈ K)] : IsHolomorphicMap ℂ (K.piecewise f 0) := by
  refine ⟨hf.1.piecewise (by simp [hK.frontier_eq]) continuous_const, fun e he z hz => ?_⟩
  have hc := continuousAt_insideParam hz.2
  by_cases h : insideParam e z ∈ K
  · refine (((hf.2 e he z hz).mdifferentiableAt ((isOpen_insideTarget e).mem_nhds hz)
      ).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
    filter_upwards [hc.eventually (hK.isOpen.mem_nhds h)] with w hw
    exact piecewise_eq_of_mem _ _ _ hw
  · refine ((mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      ).mdifferentiableWithinAt
    filter_upwards [hc.eventually (hK.isClosed.isOpen_compl.mem_nhds h)] with w hw
    exact piecewise_eq_of_notMem _ _ _ hw

variable [BorderedRiemannSurface S]

/-- A function that takes a value at points which accumulate at an interior point has this value
near the point. -/
theorem IsHolomorphicMap.eventually_eq {f : S → ℂ} (hf : IsHolomorphicMap ℂ f) {a : S}
    (ha : a ∈ (𝓡∂ 2).interior S) {c : ℂ} (h : ∃ᶠ x in 𝓝[≠] a, f x = c) : ∀ᶠ x in 𝓝 a, f x = c := by
  set e := chartAt (EuclideanHalfSpace 2) a
  have he : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ a
  have hae : a ∈ e.source := mem_chart_source _ a
  have hz := toComplex_mem_insideTarget he hae ha
  have h1 : AnalyticAt ℂ (f ∘ insideParam e) (toComplex (e a)) :=
    (mdifferentiableOn_iff_differentiableOn.1 (hf.2 e he)).analyticAt
      ((isOpen_insideTarget e).mem_nhds hz)
  rcases h1.eventually_eq_or_eventually_ne (g := fun _ => c) analyticAt_const with h2 | h2
  · rw [← insideParam_toComplex hae, ← map_insideParam_nhds hz]
    exact h2
  · refine absurd h (not_frequently.2 ?_)
    have h3 : Tendsto (fun x => toComplex (e x)) (𝓝[≠] a) (𝓝[≠] toComplex (e a)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_toComplex.continuousAt.comp
        (e.continuousAt hae)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (e.open_source.mem_nhds hae)] with x hx hxe h
      exact hx (e.injOn hxe hae (toComplex_injective h))
    filter_upwards [h3.eventually h2, mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds hae)]
      with x hx hxe
    rwa [Function.comp_apply, insideParam_toComplex hxe] at hx

/-- **Identity theorem**: a function that is constant near an interior point is constant on its
component. -/
theorem IsHolomorphicMap.eq_of_eventually_eq {f : S → ℂ} (hf : IsHolomorphicMap ℂ f) {a : S} {c : ℂ}
    (h : ∀ᶠ x in 𝓝 a, f x = c) : ∀ q ∈ connectedComponent a, f q = c := by
  have h1 := isClopen_setOf_eventually_const (v := f) (fun e he =>
    mdifferentiableOn_iff_differentiableOn.1 (hf.2 e he)) c
  intro q hq
  have h2 := h1.connectedComponent_subset (h.mono fun x hx _ => hx) hq
  show f q ∈ ({c} : Set ℂ)
  refine isClosed_singleton.mem_of_frequently_of_tendsto (b := 𝓝[≠] q) ?_
    (hf.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact (frequently_mem_interior q).mp (Eventually.filter_mono nhdsWithin_le_nhds h2)

/-- **Identity theorem**: a function that is constant on an uncountable set of interior points of a
component is constant on the component. -/
theorem IsHolomorphicMap.eq_of_not_countable [SecondCountableTopology S] {f : S → ℂ}
    (hf : IsHolomorphicMap ℂ f) {A : Set S} (hA : ¬ A.Countable) (hAi : A ⊆ (𝓡∂ 2).interior S)
    {p : S} (hAp : A ⊆ connectedComponent p) {c : ℂ} (h : ∀ a ∈ A, f a = c) :
    ∀ q ∈ connectedComponent p, f q = c := by
  obtain ⟨a, ha, hacc⟩ := exists_mem_frequently hA
  rw [connectedComponent_eq (hAp ha)]
  exact hf.eq_of_eventually_eq (hf.eventually_eq (hAi ha) (hacc.mono h))

/-- A holomorphic function that vanishes on the boundary of a component is zero there. -/
theorem IsHolomorphicMap.eq_zero_of_boundary [CompactSpace S] {f : S → ℂ}
    (hf : IsHolomorphicMap ℂ f) {b : S} (hb : b ∈ (𝓡∂ 2).boundary S)
    (h : ∀ s ∈ connectedComponent b, s ∈ (𝓡∂ 2).boundary S → f s = 0) :
    ∀ s ∈ connectedComponent b, f s = 0 := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hK : IsClopen (connectedComponent b) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  set g := (connectedComponent b).piecewise f 0
  have hg : IsHolomorphicMap ℂ g := hf.piecewise hK
  have hgK (s) (hs : s ∈ connectedComponent b) : g s = f s := piecewise_eq_of_mem _ _ _ hs
  have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (extend g) := by
    rw [← mdifferentiableOn_univ]
    refine mdifferentiableOn_extend_of_continuousOn isOpen_univ hg.1.continuousOn (fun e he => ?_)
      fun s _ hs => ?_
    · exact (mdifferentiableOn_iff_differentiableOn.1 (hg.2 e he)).mono fun z hz => ⟨hz.1, hz.2.1⟩
    · by_cases hsK : s ∈ connectedComponent b
      · rw [hgK s hsK, h s hsK hs, Complex.zero_im]
      · exact (congrArg Complex.im (piecewise_eq_of_notMem _ _ _ hsK)).trans Complex.zero_im
  intro s hs
  have h2 := h1.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (isClosedEmbedding_upper.continuous.image_connectedComponent_subset b ⟨s, hs, rfl⟩)
    (mem_connectedComponent (x := upper b))
  rwa [extend_upper, extend_upper, hgK s hs, hgK b mem_connectedComponent,
    h b mem_connectedComponent hb] at h2

/-- A holomorphic map of the double restricts to a holomorphic map of the surface. -/
theorem isHolomorphicMap_comp_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z] {f : Double S → Z}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, E) f) : IsHolomorphicMap E (f ∘ upper) := by
  refine ⟨hf.continuous.comp isClosedEmbedding_upper.continuous, fun e he => ?_⟩
  have h1 : chart e he ∈ atlas ℂ (Double S) := ⟨e, he, rfl⟩
  refine ((hf.comp_mdifferentiableOn (mdifferentiableOn_atlas_symm h1)).mono fun z hz => ?_).congr
    fun z hz => ?_
  · show up z ∈ e.target
    rw [up_of_nonneg hz.1.le]
    exact hz.2
  · show f (upper (e.symm (ofComplex z))) = f (point e z)
    rw [point_of_nonneg e hz.1.le, up_of_nonneg hz.1.le]

/-- The map `w ↦ a (w - i) / (w + i)` of the plane to the sphere. -/
def toSphere (a w : ℂ) : OnePoint ℂ :=
  OnePoint.map (fun z => a - 2 * a * Complex.I * z) (sphereInv ((w + Complex.I : ℂ) : OnePoint ℂ))

/-- The map to the sphere is holomorphic. -/
theorem mdifferentiable_toSphere {a : ℂ} (ha : a ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (toSphere a) := by
  have h0 : -(2 * a * Complex.I) ≠ 0 := by simp [ha]
  have h1 := ComplementaryLemmas.Plumbing.mdifferentiable_of_finite
    (ComplementaryLemmas.Plumbing.affine (-(2 * a * Complex.I)) h0 a).continuous
    finite_empty (g := fun z => -(2 * a * Complex.I) * z + a) fun z _ => ⟨by fun_prop, rfl⟩
  have h2 := ComplementaryLemmas.Plumbing.mdifferentiable_of_finite sphereInvHomeomorph.continuous
    (finite_singleton 0) (g := fun z => z⁻¹) fun _ hz =>
      ⟨differentiableAt_inv hz, sphereInv_coe_of_ne hz⟩
  have h3 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun w : ℂ => ((w + Complex.I : ℂ) : OnePoint ℂ) :=
    CFT.mdifferentiable_coe_onePoint.comp (differentiable_id.add_const _).mdifferentiable
  convert! h1.comp (h2.comp h3) using 1
  funext w
  show OnePoint.map _ _ = OnePoint.map _ _
  congr 1
  funext z
  show _ = -(2 * a * Complex.I) * z + a
  ring

theorem toSphere_eq (a : ℂ) {w : ℂ} (hw : w + Complex.I ≠ 0) :
    toSphere a w = (a * (w - Complex.I) / (w + Complex.I) : ℂ) := by
  rw [toSphere, sphereInv_coe_of_ne hw, OnePoint.map_some]
  congr 1
  field_simp
  ring

theorem toSphere_neg_I (a : ℂ) : toSphere a (-Complex.I) = ∞ := by
  simp [toSphere]

/-- The conjugate of a number of modulus one is its inverse. -/
theorem conj_mul_self {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [Complex.conj_mul', hz]
  simp

/-- **A function of modulus one on the boundary extends to a map of the double to the sphere.** -/
theorem exists_double_map {y : S → ℂ} (hy : IsHolomorphicMap ℂ y)
    (hb : ∀ s ∈ (𝓡∂ 2).boundary S, ‖y s‖ = 1) : ∃ T : Double S → OnePoint ℂ,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T ∧ (∀ s, T (upper s) = y s) ∧
        ∀ s, T (lower s) = sphereInv (conj (y s) : ℂ) := by
  classical
  let T (p : Double S) : OnePoint ℂ :=
    if p ∈ range upper then (y (fold p) : OnePoint ℂ) else sphereInv (conj (y (fold p)) : ℂ)
  have h1 (s) : T (upper s) = y s := if_pos (mem_range_self s)
  have h2 (s) : T (lower s) = sphereInv (conj (y s) : ℂ) := by
    by_cases hs : lower s ∈ range upper
    · obtain ⟨t, ht⟩ := hs
      obtain ⟨rfl, htb⟩ := upper_eq_lower_iff.1 ht
      have h3 : y t ≠ 0 := fun h => by simpa [h] using hb t htb
      rw [← ht, h1, sphereInv_coe_of_ne ((map_ne_zero _).2 h3),
        inv_eq_of_mul_eq_one_right (conj_mul_self (hb t htb))]
    · exact if_neg hs
  refine ⟨T, fun p => ?_, h1, h2⟩
  -- a number of modulus one which is not the value
  obtain ⟨a, ha, hap⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ y (fold p) ≠ a := by
    by_cases h : y (fold p) = 1
    · exact ⟨-1, by simp, by rw [h]; norm_num⟩
    · exact ⟨1, by simp, h⟩
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  let O : Set S := {s | y s ≠ a}
  have hO : IsOpen O := isOpen_ne.preimage hy.1
  let f (s : S) : ℂ := Complex.I * (a + y s) / (a - y s)
  have hr (s) (hs : s ∈ O) (hsb : s ∈ (𝓡∂ 2).boundary S) : (f s).im = 0 := by
    have h3 := conj_mul_self (hb s hsb)
    have h4 := conj_mul_self ha
    have h5 : a - y s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
    have h6 : conj a - conj (y s) ≠ 0 := by rwa [← map_sub, map_ne_zero]
    rw [← Complex.conj_eq_iff_im]
    simp only [f, map_div₀, map_mul, map_add, map_sub, Complex.conj_I]
    rw [div_eq_div_iff h6 h5]
    linear_combination 2 * Complex.I * h3 - 2 * Complex.I * h4
  have hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (extend f) (fold ⁻¹' O) := by
    refine mdifferentiableOn_extend_of_continuousOn hO ?_ (fun e he => ?_) hr
    · exact (continuousOn_const.mul (continuousOn_const.add hy.1.continuousOn)).div
        (continuousOn_const.sub hy.1.continuousOn) fun s hs => sub_ne_zero.2 (Ne.symm hs)
    · have h3 : DifferentiableOn ℂ (y ∘ e.symm ∘ ofComplex)
          {z | 0 < z.im ∧ ofComplex z ∈ e.target ∩ e.symm ⁻¹' O} :=
        (mdifferentiableOn_iff_differentiableOn.1 (hy.2 e he)).mono fun z hz => ⟨hz.1, hz.2.1⟩
      exact ((h3.const_add a).const_mul Complex.I).div (h3.const_sub a)
        fun z hz => sub_ne_zero.2 (Ne.symm hz.2.2)
  refine (((mdifferentiable_toSphere ha0) _).comp p ((hf p hap).mdifferentiableAt
    ((hO.preimage continuous_fold).mem_nhds hap))).congr_of_eventuallyEq ?_
  filter_upwards [(hO.preimage continuous_fold).mem_nhds hap] with q hq
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := upper_or_lower q
  · have h3 : a - y s ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
    have h4 : f s + Complex.I = 2 * Complex.I * a / (a - y s) := by
      simp only [f]
      field_simp
      ring
    have h5 : f s + Complex.I ≠ 0 := by
      rw [h4]
      exact div_ne_zero (by simp [ha0]) h3
    rw [h1, Function.comp_apply, extend_upper, toSphere_eq a h5, h4]
    congr 1
    simp only [f]
    field_simp
    ring
  · have h3 : conj a - conj (y s) ≠ 0 := by
      rw [← map_sub, map_ne_zero]
      exact sub_ne_zero.2 (Ne.symm hq)
    have h4 : conj (f s) = -Complex.I * (conj a + conj (y s)) / (conj a - conj (y s)) := by
      simp [f]
    have h5 : conj (f s) + Complex.I = -2 * Complex.I * conj (y s) / (conj a - conj (y s)) := by
      rw [h4]
      field_simp
      ring
    rw [h2, Function.comp_apply, extend_lower (s := s) (hr s hq)]
    by_cases h0 : y s = 0
    · rw [h0, map_zero, mul_zero, zero_div, add_eq_zero_iff_eq_neg] at h5
      rw [h5, toSphere_neg_I, h0, map_zero, sphereInv_zero]
    · have h6 : conj (y s) ≠ 0 := (map_ne_zero _).2 h0
      have h7 : conj (f s) + Complex.I ≠ 0 := by
        rw [h5]
        exact div_ne_zero (by simp [h6]) h3
      have h8 := conj_mul_self ha
      rw [toSphere_eq a h7, h5, sphereInv_coe_of_ne h6, h4]
      congr 1
      field_simp
      linear_combination -2 * h8

end GromovWitten.FixedMaps
