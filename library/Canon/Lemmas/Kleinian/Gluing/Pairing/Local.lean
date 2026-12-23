/-
Maps which are locally made of finitely many controlled pieces are reversing quasiconformal.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Controlled
import Canon.Lemmas.Kleinian.Gluing.Pairing.Weak
import Canon.Lemmas.Kleinian.Gluing.ReversingQuasiconformal
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Quasiconformality from controlled pieces

A map which near every point of an open part of the sphere is controlled on finitely many closed
parts covering a neighbourhood is continuous there.  In the plane it is Lipschitz on small discs,
as it is so on each part and segments are connected, and almost every point is inside one part,
where the two inequalities bound the dilatation of the derivative.

## Main results

* `Kleinian.Gluing.Pairing.lipschitzOnWith_of_finite_cover`: Lipschitz maps on pieces of a convex
  set.
* `Kleinian.Gluing.Pairing.isReversingQuasiconformalOn_of_controlled`: the criterion.
-/

open Set Filter Topology MeasureTheory Complex
open StableMappingClass.Moduli
open scoped OnePoint ComplexConjugate NNReal

noncomputable section

namespace Kleinian.Gluing.Pairing

/-- A continuous map of a convex set which is Lipschitz on each of finitely many closed sets
covering it is Lipschitz, with the same constant. -/
theorem lipschitzOnWith_of_finite_cover {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [PseudoMetricSpace F] {B : Set E} (hB : Convex ℝ B) {h : E → F} (hc : ContinuousOn h B)
    {𝒞 : Set (Set E)} (h𝒞 : 𝒞.Finite) (hcl : ∀ C ∈ 𝒞, IsClosed C) (hcov : B ⊆ ⋃₀ 𝒞) {Λ : ℝ≥0}
    (hΛ : ∀ C ∈ 𝒞, LipschitzOnWith Λ h (B ∩ C)) : LipschitzOnWith Λ h B := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  set γ : ℝ → E := fun t => AffineMap.lineMap a b t
  have hγ : Continuous γ := AffineMap.lineMap_continuous
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B := fun t ht => hB.lineMap_mem ha hb ht
  set s := {t : ℝ | dist (h (γ t)) (h a) ≤ Λ * (t * dist a b)}
  suffices h1 : (1 : ℝ) ∈ s by simpa [s, γ, dist_comm (h b)] using h1
  refine IsClosed.mem_of_ge_of_forall_exists_gt (a := 0) ?_ (by simp [s, γ]) zero_le_one
    fun x ⟨hx, hx0, hx1⟩ => ?_
  · rw [inter_comm]
    exact isClosed_Icc.isClosed_le
      (continuous_dist.comp_continuousOn ((hc.comp hγ.continuousOn hmem).prodMk continuousOn_const))
      (by fun_prop : Continuous fun t : ℝ => (Λ : ℝ) * (t * dist a b)).continuousOn
  have hgt : ∀ᶠ t in 𝓝[>] x, t ∈ Ioc x 1 := Ioc_mem_nhdsGT hx1
  obtain ⟨C, hC, hfreq⟩ : ∃ C ∈ 𝒞, ∃ᶠ t in 𝓝[>] x, γ t ∈ C := by
    by_contra! hno
    obtain ⟨t, ht, hnot⟩ := (hgt.and ((h𝒞.eventually_all).2 hno)).exists
    obtain ⟨C, hC, htC⟩ := hcov (hmem t ⟨hx0.trans ht.1.le, ht.2⟩)
    exact hnot C hC htC
  have hxC : γ x ∈ C := (hcl C hC).mem_of_frequently_of_tendsto hfreq
    ((hγ.tendsto x).mono_left nhdsWithin_le_nhds)
  obtain ⟨t, htC, ht⟩ := (hfreq.and_eventually hgt).exists
  refine ⟨t, ?_, ht⟩
  calc dist (h (γ t)) (h a) ≤ dist (h (γ t)) (h (γ x)) + dist (h (γ x)) (h a) :=
        dist_triangle _ _ _
    _ ≤ Λ * dist (γ t) (γ x) + Λ * (x * dist a b) := add_le_add
        ((hΛ C hC).dist_le_mul _ ⟨hmem t ⟨hx0.trans ht.1.le, ht.2⟩, htC⟩ _
          ⟨hmem x ⟨hx0, hx1.le⟩, hxC⟩) hx
    _ = Λ * (t * dist a b) := by
      rw [dist_lineMap_lineMap, dist_eq_norm t x, Real.norm_eq_abs,
        abs_of_pos (sub_pos.2 ht.1)]
      ring

variable {K : ℝ} {f : OnePoint ℂ → OnePoint ℂ} {C : Set (OnePoint ℂ)}

/-- A controlled map is Lipschitz on the finite points of a compact set with finite images. -/
theorem Controlled.exists_lipschitzOnWith (hC : Controlled K f C) {B : Set ℂ} (hB : IsCompact B)
    (hfin : ∀ z ∈ B, f z ≠ ∞) :
    ∃ Λ : ℝ≥0, LipschitzOnWith Λ (fun x : ℂ => conj ((f x).getD 0))
      (B ∩ (↑) ⁻¹' C) := by
  obtain ⟨μ, hμc, hμpos, hbd⟩ := hC.exists_factor
  obtain ⟨m, hm, hle⟩ := (hB.inter_right (hC.isClosed.preimage OnePoint.continuous_coe)
    ).exists_forall_le' (hμc.mono fun z hz => ⟨hz.2, hfin z hz.1⟩)
    fun z hz => hμpos z hz.2 (hfin z hz.1)
  refine ⟨Real.toNNReal (√|K| / m), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, Complex.norm_conj,
    Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hm]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg K)]
  calc ‖(f x).getD 0 - (f y).getD 0‖ ^ 2 * m ^ 2
      ≤ μ x * μ y * ‖(f x).getD 0 - (f y).getD 0‖ ^ 2 := by
        rw [mul_comm, sq m]
        gcongr
        exacts [hm.le.trans (hle x hx), hle x hx, hle y hy]
    _ ≤ K * ‖x - y‖ ^ 2 := (hbd x y hx.2 (hfin x hx.1) hy.2 (hfin y hy.1)).1
    _ ≤ |K| * ‖x - y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg _)

/-- The two inequalities pass to the derivative inside the part. -/
theorem Controlled.exists_fderiv_bounds (hC : Controlled K f C) {z : ℂ}
    (hz : z ∈ interior ((↑) ⁻¹' C : Set ℂ)) (hfin : f z ≠ ∞)
    (hd : DifferentiableAt ℝ (fun x : ℂ => conj ((f x).getD 0)) z) :
    ∃ μ > (0 : ℝ), ∀ v : ℂ,
      μ ^ 2 * ‖fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z v‖ ^ 2 ≤ K * ‖v‖ ^ 2 ∧
      ‖v‖ ^ 2 ≤ K * (μ ^ 2 * ‖fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z v‖ ^ 2) := by
  obtain ⟨μ, hμc, hμpos, hbd⟩ := hC.exists_factor
  have hnhds : ((↑) ⁻¹' C : Set ℂ) ∈ 𝓝 z := mem_interior_iff_mem_nhds.1 hz
  have hzC : (z : OnePoint ℂ) ∈ C := mem_preimage.1 (interior_subset hz)
  have hS : {x : ℂ | (x : OnePoint ℂ) ∈ C ∧ f x ≠ ∞} ∈ 𝓝 z :=
    Filter.Eventually.and hnhds (((hC.continuousOn.comp OnePoint.continuous_coe.continuousOn
      fun x hx => hx).continuousAt hnhds).eventually_ne hfin)
  refine ⟨μ z, hμpos z hzC hfin, fun v => ?_⟩
  set h : ℂ → ℂ := fun x => conj ((f x).getD 0)
  have hline : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    simpa using ((show Continuous fun t : ℝ => z + t • v by fun_prop).tendsto
      (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlim : Tendsto (fun t : ℝ => μ (z + t • v) * μ z * ‖t⁻¹ • (h (z + t • v) - h z)‖ ^ 2)
      (𝓝[>] 0) (𝓝 (μ z ^ 2 * ‖fderiv ℝ h z v‖ ^ 2)) := by
    rw [sq (μ z)]
    exact (((hμc.continuousAt hS).tendsto.comp hline).mul_const (μ z)).mul
      (((hd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right).norm.pow 2)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      μ (z + t • v) * μ z * ‖t⁻¹ • (h (z + t • v) - h z)‖ ^ 2 ≤ K * ‖v‖ ^ 2 ∧
      ‖v‖ ^ 2 ≤ K * (μ (z + t • v) * μ z * ‖t⁻¹ • (h (z + t • v) - h z)‖ ^ 2) := by
    filter_upwards [hline.eventually_mem hS, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    obtain ⟨h1, h2⟩ := hbd (z + t • v) z ht.1 ht.2 hzC hfin
    have e : ‖h (z + t • v) - h z‖ = ‖(f (z + t • v : ℂ)).getD 0 - (f z).getD 0‖ := by
      simp only [h, ← map_sub, Complex.norm_conj]
    rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1 h2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, e, inv_pow]
    constructor <;> refine le_of_mul_le_mul_left ?_ (pow_pos ht0 2) <;> field_simp <;> linarith
  exact ⟨le_of_tendsto hlim (hev.mono fun t ht => ht.1),
    ge_of_tendsto (hlim.const_mul K) (hev.mono fun t ht => ht.2)⟩

/-- The derivative inside a part has bounded dilatation. -/
theorem Controlled.norm_wirtingerBar_le (hK : 1 ≤ K) (hC : Controlled K f C) {z : ℂ}
    (hz : z ∈ interior ((↑) ⁻¹' C : Set ℂ)) (hfin : f z ≠ ∞)
    (hd : DifferentiableAt ℝ (fun x : ℂ => conj ((f x).getD 0)) z)
    (hj : 0 ≤ (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z 1).re *
        (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z I).im -
      (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z 1).im *
        (fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z I).re) :
    ‖wirtingerBar (fun x : ℂ => conj ((f x).getD 0)) z‖ ≤
      √((K ^ 2 - 1) / (K ^ 2 + 1)) * ‖wirtinger (fun x : ℂ => conj ((f x).getD 0)) z‖ := by
  obtain ⟨μ, hμ, hbd⟩ := hC.exists_fderiv_bounds hz hfin hd
  set D := fderiv ℝ (fun x : ℂ => conj ((f x).getD 0)) z
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hsK : 0 < √K := Real.sqrt_pos.2 hK0
  have hlow : ∀ v, 1 / (√K * μ) * ‖v‖ ≤ ‖D v‖ := fun v => by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hK0.le]
    linarith [(hbd v).2]
  have hne : (D 1).re * (D I).im - (D 1).im * (D I).re ≠ 0 := fun h0 => by
    set v : ℂ := normSq (D 1) • I - ((D 1).re * (D I).re + (D 1).im * (D I).im) • (1 : ℂ) with hv
    have hDv : D v = 0 := by
      rw [hv, map_sub, map_smul, map_smul]
      apply Complex.ext <;> simp [normSq_apply]
      · linear_combination -(D 1).im * h0
      · linear_combination (D 1).re * h0
    have hv0 : v = 0 := by simpa [hDv] using (hbd v).2
    have hD1 : D 1 = 0 := by simpa [hv] using congrArg Complex.im hv0
    linarith [show (1 : ℝ) ≤ 0 by simpa [hD1] using (hbd 1).2]
  have h := norm_wirtingerBar_le_of_bounds (m := 1 / (√K * μ)) (M := √K / μ) (by positivity)
    (fun v => ?_) hlow (hj.lt_of_ne' hne)
  · rwa [show √K / μ / (1 / (√K * μ)) = K by
      field_simp; exact Real.sq_sqrt hK0.le] at h
  · rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hK0.le]
    linarith [(hbd v).1]

/-- **The criterion.** A map which near every point of an open set is controlled, with one bound,
on finitely many closed parts covering a neighbourhood is continuous and reversing quasiconformal
on the set. -/
theorem isReversingQuasiconformalOn_of_controlled {U : Set (OnePoint ℂ)} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∃ 𝒞 : Set (Set (OnePoint ℂ)),
      𝒞.Finite ∧ (∀ C ∈ 𝒞, Controlled K f C) ∧ ⋃₀ 𝒞 ∈ 𝓝 x) :
    ContinuousOn f U ∧ IsReversingQuasiconformalOn f U := by
  have hcont : ContinuousOn f U := fun x hx => by
    obtain ⟨𝒞, hfin, h𝒞, hn⟩ := h x hx
    have := hfin.to_subtype
    rw [sUnion_eq_iUnion] at hn
    exact (((locallyFinite_of_finite fun C : 𝒞 => (C : Set (OnePoint ℂ))).continuousOn_iUnion
      (fun C => (h𝒞 C C.2).isClosed) fun C => (h𝒞 C C.2).continuousOn).continuousAt
        hn).continuousWithinAt
  refine ⟨hcont, √((max K 1 ^ 2 - 1) / (max K 1 ^ 2 + 1)), ?_⟩
  set W := {z : ℂ | (z : OnePoint ℂ) ∈ U ∧ f z ≠ ∞}
  set g : ℂ → ℂ := fun x => conj ((f x).getD 0)
  have hW : IsOpen W := isOpen_finitePart hU hcont
  have hK1 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  refine isQuasiconformalOn_of_locallyLipschitzOn ⟨Real.sqrt_nonneg _, ?_⟩ hW (fun z hz => ?_) ?_
  · rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
    linarith
  · obtain ⟨𝒞, hfin, h𝒞, hn⟩ := h z hz.1
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (Filter.inter_mem (OnePoint.continuous_coe.tendsto z hn) (hW.mem_nhds hz))
    obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ≥0, ∀ C ∈ 𝒞,
        LipschitzOnWith Λ g (Metric.closedBall z r ∩ (↑) ⁻¹' C) :=
      (hfin.eventually_all.2 fun C hC => by
        obtain ⟨Λ, hΛ⟩ := (h𝒞 C hC).exists_lipschitzOnWith (isCompact_closedBall z r)
          fun w hw => (hball hw).2.2
        exact (eventually_ge_atTop Λ).mono fun Λ' hle => hΛ.weaken hle).exists
    refine ⟨Λ, _, Metric.closedBall_mem_nhds z hr,
      lipschitzOnWith_of_finite_cover (convex_closedBall z r) (fun w hw => ?_)
        (hfin.image (preimage ((↑) : ℂ → OnePoint ℂ))) ?_ ?_ ?_⟩
    · refine ContinuousAt.continuousWithinAt (continuous_conj.continuousAt.comp ?_)
      exact continuousAt_getD ((hcont.continuousAt (hU.mem_nhds (hball hw).2.1)).comp
        OnePoint.continuous_coe.continuousAt) (hball hw).2.2
    · rintro _ ⟨C, hC, rfl⟩
      exact (h𝒞 C hC).isClosed.preimage OnePoint.continuous_coe
    · rw [sUnion_image, ← preimage_iUnion₂, ← sUnion_eq_biUnion]
      exact fun w hw => (hball hw).1
    · rintro _ ⟨C, hC, rfl⟩
      exact hΛ C hC
  · rw [ae_restrict_iff' hW.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun z hz => ?_
    obtain ⟨hzW, -⟩ := Classical.not_imp.1 hz
    obtain ⟨𝒞, hfin, h𝒞, hn⟩ := h z hzW.1
    refine ⟨_, inter_mem_nhdsWithin _ (OnePoint.continuous_coe.tendsto z hn),
      measure_mono_null (fun x hx => ?_)
        ((measure_biUnion_null_iff hfin.countable).2 fun C hC =>
          measure_union_null ((h𝒞 C hC).null_frontier) (ae_iff.1 (h𝒞 C hC).jacobian_nonneg))⟩
    obtain ⟨hxbad, C, hC, hxC⟩ := hx
    obtain ⟨hxW, hbad⟩ := Classical.not_imp.1 hxbad
    obtain ⟨hd, hle⟩ := Classical.not_imp.1 hbad
    refine mem_biUnion hC (or_iff_not_imp_left.2 fun hfr hj => ?_)
    have hint : x ∈ interior ((↑) ⁻¹' C : Set ℂ) := by
      rw [((h𝒞 C hC).isClosed.preimage OnePoint.continuous_coe).frontier_eq] at hfr
      exact not_not.1 fun hni => hfr ⟨hxC, hni⟩
    exact hle (((h𝒞 C hC).mono (le_max_left K 1)).norm_wirtingerBar_le hK1 hint hxW.2 hd
      (hj hint hxW.2 hd))

end Kleinian.Gluing.Pairing
