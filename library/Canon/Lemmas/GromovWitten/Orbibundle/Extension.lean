/-
Extension of homogeneous functions on the total space of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Count.Scale
import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Extension of homogeneous functions

Let `Z` be a closed set of vectors of an orbibundle over a compact space, invariant under the
action of the complex numbers.  A continuous map on `Z` to a vector space which respects the
actions extends to all vectors: a continuous extension, cut off to compact support away from the
zero section, is averaged over the multiplicative group.

## Main definitions

* `GromovWitten.Orbibundle.orbitIntegral`: the integral over the multiplicative group.

## Main results

* `GromovWitten.Orbibundle.locallyCompactSpace`: the total space is locally compact.
* `GromovWitten.Orbibundle.exists_extension`: homogeneous maps extend.
-/

open Set Topology MeasureTheory StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type u} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} (E : Orbibundle chart w)

/-- The total space is locally compact. -/
theorem locallyCompactSpace [T2Space B] : LocallyCompactSpace E.Total := by
  have := E.t2Space
  have : WeaklyLocallyCompactSpace E.Total := by
    refine ⟨fun x => ?_⟩
    obtain ⟨q, hq, hx⟩ := E.exists_mem_source x
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (((E.chartAt (E.proj x)).isOpen_source.prod
      (isOpen_univ (X := Fin v → ℂ))).mem_nhds hq)
    refine ⟨_, hKc.image_of_continuousOn ((E.chartAt (E.proj x)).continuousOn.mono hKs), ?_⟩
    have h := E.mem_nhds_image hq.1 hK
    rwa [inter_eq_self_of_subset_left hKs, hx] at h
  infer_instance

/-- The vectors of the zero section are fixed. -/
theorem scale_eq_self {x : E.Total} (hx : x ∈ range E.zero) (t : ℂ) : E.scale t x = x := by
  obtain ⟨b, rfl⟩ := hx
  have h : E.zero b = E.scale 0 (E.zero b) := by rw [E.zero_scale, E.proj_zero]
  rw [h, ← E.mul_scale, mul_zero]

/-- A function with compact support off the zero section which is positive on every orbit. -/
theorem exists_bump [CompactSpace B] [T2Space B] : ∃ g : C(E.Total, ℝ), HasCompactSupport g ∧
    Disjoint (tsupport g) (range E.zero) ∧ (∀ x, 0 ≤ g x) ∧
      ∀ x ∉ range E.zero, ∃ t : ℂˣ, 0 < g (E.scale t x) := by
  have := E.t2Space
  have := E.locallyCompactSpace
  obtain ⟨K, hK, hZK⟩ := exists_compact_superset (isCompact_range E.zero.continuous)
  obtain ⟨h, h1, -, hc, h01⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  refine ⟨h * (1 - h), hc.mul_right, ?_, fun x => mul_nonneg (h01 x).1 (sub_nonneg.2 (h01 x).2),
    fun x hx => ?_⟩
  · refine disjoint_left.2 fun x hx hx0 => ?_
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [isOpen_interior.mem_nhds (hZK hx0)] with y hy
    simp [h1 (interior_subset hy)]
  · have hf : Continuous fun r : ℝ => h (E.scale (r : ℂ) x) := h.continuous.comp
      (E.continuous_scale.comp (Complex.continuous_ofReal.prodMk continuous_const))
    obtain ⟨t, ht, htK⟩ := E.exists_scale_notMem hc.isCompact (isClosed_singleton (x := x))
      (disjoint_singleton_left.2 hx)
    have ht0 : h (E.scale (t : ℂ) x) = 0 := image_eq_zero_of_notMem_tsupport (htK x rfl)
    have h00 : h (E.scale ((0 : ℝ) : ℂ) x) = 1 := by
      rw [Complex.ofReal_zero, E.zero_scale]
      exact h1 (interior_subset (hZK ⟨_, rfl⟩))
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc' ht.le hf.continuousOn
      (show (1 / 2 : ℝ) ∈ Icc _ _ by rw [ht0, h00]; norm_num)
    have hr0 : (r : ℂ) ≠ 0 := fun h0 => by
      have hr' : h (E.scale (r : ℂ) x) = 1 / 2 := hr
      rw [h0, ← Complex.ofReal_zero, h00] at hr'
      norm_num at hr'
    refine ⟨Units.mk0 _ hr0, ?_⟩
    have hr' : h (E.scale (r : ℂ) x) = 1 / 2 := hr
    simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      Units.val_mk0, hr']
    norm_num

/-- The scalars which move a compact set off the zero section to another one lie in a compact
set. -/
theorem exists_isCompact_units [T2Space B] {K S : Set E.Total} (hK : IsCompact K)
    (hS : IsCompact S) (hK0 : Disjoint K (range E.zero)) (hS0 : Disjoint S (range E.zero)) :
    ∃ k : Set ℂˣ, IsCompact k ∧ ∀ x ∈ K, ∀ t ∉ k, E.scale t x ∉ S := by
  have := E.t2Space
  have key : ∀ {K S : Set E.Total}, IsCompact K → IsCompact S → Disjoint S (range E.zero) →
      ∃ r : ℝ, 0 < r ∧ ∀ t : ℂ, ‖t‖ < r → ∀ x ∈ K, E.scale t x ∉ S := fun {K S} hK hS hS0 => by
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1
      (hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℂ)) (P := fun t x => E.scale t x ∉ S)
        fun x _ => (E.continuous_scale.tendsto ((0 : ℂ), x)).eventually
          (hS.isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 hS0 h
            ⟨_, (E.zero_scale x).symm⟩))
    exact ⟨r, hr, fun t ht => h t (mem_ball_zero_iff.2 ht)⟩
  obtain ⟨r, hr, h⟩ := key hK hS hS0
  obtain ⟨r', hr', h'⟩ := key hS hK hK0
  refine ⟨Units.val ⁻¹' (Metric.closedBall 0 r'⁻¹ \ Metric.ball 0 r),
    Units.isEmbedding_val₀.isInducing.isCompact_preimage' ((isCompact_closedBall _ _).diff
      Metric.isOpen_ball) fun t ht => ⟨Units.mk0 t ?_, rfl⟩, fun x hx t ht hxS => ht ⟨?_, ?_⟩⟩
  · rintro rfl
    exact ht.2 (Metric.mem_ball_self hr)
  · rw [mem_closedBall_zero_iff]
    by_contra hlt
    refine h' (t⁻¹ : ℂˣ) ?_ _ hxS ?_
    · rw [Units.val_inv_eq_inv_val, norm_inv]
      exact inv_lt_of_inv_lt₀ hr' (not_le.1 hlt)
    · rwa [← E.mul_scale, ← Units.val_mul, inv_mul_cancel, Units.val_one, E.one_scale]
  · rw [mem_ball_zero_iff]
    exact fun hlt => h _ hlt x hx hxS

/-- A function which is homogeneous of positive degree and continuous off the zero section is
continuous. -/
theorem continuous_of_homogeneous [CompactSpace B] [T2Space B] {m : ℕ} (hm : 0 < m)
    {f : E.Total → ℂ} (hf : ContinuousOn f (range E.zero)ᶜ)
    (hs : ∀ t x, f (E.scale t x) = t ^ m * f x) : Continuous f := by
  have := E.t2Space
  obtain ⟨g, hgc, hg0, -, hg⟩ := E.exists_bump
  obtain ⟨M, hM⟩ := hgc.isCompact.exists_bound_of_continuousOn
    (hf.mono fun x hx h0 => disjoint_left.1 hg0 hx h0)
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range E.zero
  swap
  · exact hf.continuousAt (E.isClosed_range_zero.isOpen_compl.mem_nhds hx)
  have hzero : ∀ y ∈ range E.zero, f y = 0 := fun y hy => by
    rw [← E.scale_eq_self hy 0, hs, zero_pow hm.ne', zero_mul]
  rw [ContinuousAt, hzero x hx, Metric.tendsto_nhds]
  intro ε hε
  -- a large radius
  obtain ⟨R, hR, hRε⟩ : ∃ R : ℝ, 1 ≤ R ∧ |M| < R * ε := by
    refine ⟨max 1 (|M| / ε + 1), le_max_left _ _, ?_⟩
    rw [← div_lt_iff₀ hε]
    exact (lt_add_one _).trans_le (le_max_right _ _)
  have h := (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y t => E.scale t y ∉ tsupport g) fun t _ =>
      ((E.continuous_scale.comp continuous_swap).tendsto (x, t)).eventually
        ((isClosed_tsupport g).isOpen_compl.mem_nhds fun h => disjoint_left.1 hg0 h
          (by simpa [E.scale_eq_self hx] using hx))
  filter_upwards [h] with y hy
  by_cases hy0 : y ∈ range E.zero
  · rw [hzero y hy0, dist_self]
    exact hε
  obtain ⟨t, ht⟩ := hg y hy0
  have hty : E.scale t y ∈ tsupport g := subset_tsupport _ ht.ne'
  have hRt : R < ‖(t : ℂ)‖ := by
    by_contra hle
    exact hy t (mem_closedBall_zero_iff.2 (not_lt.1 hle)) hty
  have h1 := hM _ hty
  rw [hs, norm_mul, norm_pow] at h1
  rw [dist_zero_right]
  by_contra hle
  have h2 : R * ε ≤ ‖(t : ℂ)‖ ^ m * ‖f y‖ := mul_le_mul
    (hRt.le.trans (le_self_pow₀ (hR.trans hRt.le) hm.ne')) (not_lt.1 hle) hε.le (by positivity)
  exact absurd (h2.trans (h1.trans (le_abs_self M))) (not_le.2 hRε)

instance : BorelSpace ℂˣ where
  measurable_eq := by
    rw [Units.isEmbedding_val₀.eq_induced, borel_comap]
    exact congrArg _ BorelSpace.measurable_eq

/-- The integral of `t⁻ᵐ f (t x)` over the scalars `t ≠ 0` for a Haar measure.  It is finite if `f`
has compact support off the zero section; the quotient of two such integrals is an average.  Where
the integral diverges, as for `f = 1` and `m = 0`, the value `0` has no meaning. -/
def orbitIntegral (m : ℕ) (f : E.Total → ℂ) (x : E.Total) : ℂ :=
  ∫ t : ℂˣ, ((t : ℂ) ^ m)⁻¹ * f (E.scale t x) ∂Measure.haar

/-- The integral over the multiplicative group is homogeneous. -/
theorem orbitIntegral_scale (m : ℕ) (f : E.Total → ℂ) (s : ℂˣ) (x : E.Total) :
    E.orbitIntegral m f (E.scale s x) = s ^ m * E.orbitIntegral m f x := by
  rw [orbitIntegral, ← integral_mul_right_eq_self _ s⁻¹, orbitIntegral, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [← E.mul_scale, ← Units.val_mul, inv_mul_cancel_right]
  rw [Units.val_mul, mul_pow, mul_inv, Units.val_inv_eq_inv_val, inv_pow, inv_inv]
  ring

/-- The integral of a function with compact support off the zero section is continuous there. -/
theorem continuousOn_orbitIntegral [T2Space B] (m : ℕ) {f : E.Total → ℂ} (hf : Continuous f)
    {S : Set E.Total} (hS : IsCompact S) (hS0 : Disjoint S (range E.zero))
    (hfS : ∀ x ∉ S, f x = 0) : ContinuousOn (E.orbitIntegral m f) (range E.zero)ᶜ := by
  have := E.locallyCompactSpace
  intro x hx
  obtain ⟨K, hK, hK0, hKc⟩ := local_compact_nhds (E.isClosed_range_zero.isOpen_compl.mem_nhds hx)
  obtain ⟨k, hk, h⟩ := E.exists_isCompact_units hKc hS
    (disjoint_left.2 fun y hy => hK0 hy) hS0
  refine ((continuousOn_integral_of_compact_support hk (Continuous.continuousOn ?_)
    fun y t hy ht => ?_).continuousAt hK).continuousWithinAt
  · have h1 : Continuous fun p : E.Total × ℂˣ => ((p.2 : ℂ) ^ m)⁻¹ :=
      ((Units.continuous_val.comp continuous_snd).pow m).inv₀ fun p => pow_ne_zero _ p.2.ne_zero
    exact h1.mul (hf.comp (E.continuous_scale.comp
      ((Units.continuous_val.comp continuous_snd).prodMk continuous_fst)))
  · rw [hfS _ (h y hy t ht), mul_zero]

/-- **Homogeneous functions extend** from closed invariant sets of vectors. -/
theorem exists_extension_of_pos [CompactSpace B] [T2Space B] {Z : Set E.Total} (hZ : IsClosed Z)
    (hZs : ∀ x ∈ Z, ∀ t, E.scale t x ∈ Z) {m : ℕ} (hm : 0 < m) {f : E.Total → ℂ}
    (hf : ContinuousOn f Z) (hs : ∀ x ∈ Z, ∀ t, f (E.scale t x) = t ^ m * f x) :
    ∃ F : C(E.Total, ℂ), EqOn F f Z ∧ ∀ t x, F (E.scale t x) = t ^ m * F x := by
  have := E.t2Space
  have := E.locallyCompactSpace
  obtain ⟨g, hgc, hg0, hgn, hg⟩ := E.exists_bump
  -- a continuous extension from the vectors of `Z` in the support
  have hK : IsCompact (tsupport g ∩ Z) := hgc.isCompact.inter_right hZ
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨F₀, hF₀⟩ := ContinuousMap.exists_extension'
    (e := fun x : ↥(tsupport g ∩ Z) => ((x : E.Total) : OnePoint E.Total))
    (Continuous.isClosedEmbedding (OnePoint.continuous_coe.comp continuous_subtype_val)
      (OnePoint.coe_injective.comp Subtype.val_injective))
    ⟨_, (hf.mono inter_subset_right).domRestrict⟩
  set F₁ : E.Total → ℂ := fun x => g x * F₀ x with hF₁
  have hF₁c : Continuous F₁ := (Complex.continuous_ofReal.comp g.continuous).mul
    (F₀.continuous.comp OnePoint.continuous_coe)
  have hg1 : ∀ x ∉ tsupport g, (g x : ℂ) = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero]
  have hF1 : ∀ x ∉ tsupport g, F₁ x = 0 := fun x hx => by rw [hF₁]; simp only [hg1 x hx, zero_mul]
  have hA0 : ∀ x ∈ range E.zero, E.orbitIntegral m F₁ x = 0 := fun x hx => by
    simp only [orbitIntegral, E.scale_eq_self hx, hF1 x fun h => disjoint_left.1 hg0 h hx,
      mul_zero, integral_zero]
  have hA : ∀ x ∉ range E.zero, E.orbitIntegral 0 (fun x => g x) x ≠ 0 := fun x hx => by
    obtain ⟨t, ht⟩ := hg x hx
    have hc : Continuous fun t : ℂˣ => g (E.scale t x) := g.continuous.comp
      (E.continuous_scale.comp (Units.continuous_val.prodMk continuous_const))
    obtain ⟨k, hk, h⟩ := E.exists_isCompact_units (isCompact_singleton (x := x)) hgc.isCompact
      (disjoint_singleton_left.2 hx) hg0
    have h1 := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := Measure.haar)
      (HasCompactSupport.intro hk fun t ht => image_eq_zero_of_notMem_tsupport (h x rfl t ht))
      (fun t => hgn _) ht.ne'
    simp only [orbitIntegral, pow_zero, inv_one, one_mul, integral_complex_ofReal]
    exact Complex.ofReal_ne_zero.2 h1.ne'
  have hscale : ∀ (t : ℂ) (x : E.Total), E.orbitIntegral m F₁ (E.scale t x) /
      E.orbitIntegral 0 (fun x => g x) (E.scale t x) =
        t ^ m * (E.orbitIntegral m F₁ x / E.orbitIntegral 0 (fun x => g x) x) := fun t x => by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hA0 _ ⟨_, (E.zero_scale x).symm⟩, zero_div, zero_pow hm.ne', zero_mul]
    · have h1 := E.orbitIntegral_scale m F₁ (Units.mk0 t ht) x
      have h2 := E.orbitIntegral_scale 0 (fun x => (g x : ℂ)) (Units.mk0 t ht) x
      rw [Units.val_mk0] at h1 h2
      rw [h1, h2, pow_zero, one_mul, mul_div_assoc]
  refine ⟨⟨fun x => E.orbitIntegral m F₁ x / E.orbitIntegral 0 (fun x => g x) x,
    E.continuous_of_homogeneous hm
      ((E.continuousOn_orbitIntegral m hF₁c hgc.isCompact hg0 hF1).div
        (E.continuousOn_orbitIntegral 0 (Complex.continuous_ofReal.comp g.continuous)
          hgc.isCompact hg0 hg1) fun x hx => hA x hx) hscale⟩, fun x hx => ?_, hscale⟩
  by_cases hx0 : x ∈ range E.zero
  · have h := hs x hx 0
    rw [E.scale_eq_self hx0, zero_pow hm.ne', zero_mul] at h
    simp only [ContinuousMap.coe_mk, hA0 x hx0, zero_div, h]
  · have h : E.orbitIntegral m F₁ x = E.orbitIntegral 0 (fun x => g x) x * f x := by
      rw [orbitIntegral, orbitIntegral, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun t => ?_)
      by_cases ht : E.scale t x ∈ tsupport g
      · have h1 : F₀ ((E.scale t x : E.Total) : OnePoint E.Total) = t ^ m * f x :=
          (congrFun hF₀ ⟨_, ht, hZs x hx t⟩).trans (hs x hx t)
        simp only [hF₁, h1]
        field_simp
      · simp only [hF1 _ ht, hg1 _ ht, mul_zero, zero_mul]
    simp only [ContinuousMap.coe_mk, h, mul_div_cancel_left₀ _ (hA x hx0)]

/-- **Homogeneous maps extend** from closed invariant sets of vectors to all vectors. -/
theorem exists_extension [CompactSpace B] [T2Space B] {Z : Set E.Total} (hZ : IsClosed Z)
    (hZs : ∀ x ∈ Z, ∀ t, E.scale t x ∈ Z) {k : ℕ} {w' : Fin k → ℕ} (hw : ∀ i, 0 < w' i)
    {f : E.Total → Fin k → ℂ} (hf : ContinuousOn f Z)
    (hs : ∀ x ∈ Z, ∀ t, f (E.scale t x) = weightScale w' t (f x)) :
    ∃ F : C(E.Total, Fin k → ℂ), EqOn F f Z ∧
      ∀ t x, F (E.scale t x) = weightScale w' t (F x) := by
  choose F hF hFs using fun i => E.exists_extension_of_pos hZ hZs (hw i)
    ((continuous_apply i).comp_continuousOn hf) fun x hx t => congrFun (hs x hx t) i
  exact ⟨ContinuousMap.pi F, fun x hx => funext fun i => hF i hx, fun t x =>
    funext fun i => hFs i t x⟩

end GromovWitten.Orbibundle
