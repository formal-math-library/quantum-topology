/-
Countable unions of thin sets.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic

/-!
# Countable unions of thin sets

The functions which vanish near a thin set and are one off sets of small volume can be chosen with
derivatives as small as one likes in the mean square.  Therefore closed sets which are covered by
countably many thin sets are thin.

## Main results

* `FurtherProofs.InstantonKnot.IsThin.exists_energy_le`: functions with small energy.
* `FurtherProofs.InstantonKnot.isThin_of_countable`: the theorem.
-/

open Set MeasureTheory Manifold Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {S : Set M}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem measurable_enorm_sq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (i : Fin n) :
    Measurable fun x => ‖frameDeriv T.frame i f x‖ₑ ^ 2 := by
  have h := (MetricBundle.isSmooth_trivial (T := T).2 hf).stronglyMeasurable_deriv i
  rw [funext (MetricBundle.deriv_trivial (T := T) i f)] at h
  exact h.measurable.enorm.pow_const 2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem frameDeriv_eq_zero {f : M → ℝ} {x : M} {c : ℝ} (h : f =ᶠ[𝓝 x] fun _ => c)
    (i : Fin n) : frameDeriv T.frame i f x = 0 := by
  rw [frameDeriv, h.mfderiv_eq, mfderiv_const]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem frameDeriv_one_sub {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (i : Fin n) (x : M) :
    frameDeriv T.frame i (fun x => 1 - f x) x = -frameDeriv T.frame i f x := by
  have h := MetricBundle.deriv_sub (F := MetricBundle.trivial T ℝ) (i := i) (f := fun _ => 1)
    mdifferentiableAt_const (hf.mdifferentiableAt (x := x) (by simp))
  simpa only [MetricBundle.deriv_trivial, frameDeriv_fun_const, zero_sub] using h

private theorem enorm_add_sq_le (a b : ℝ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  refine (pow_le_pow_left' (enorm_add_le a b) 2).trans ?_
  simp only [enorm_eq_nnnorm]
  exact_mod_cast add_sq_le (a := ‖a‖₊) (b := ‖b‖₊)

private theorem enorm_mul_le {a b : ℝ} (ha : a ∈ Icc 0 1) : ‖a * b‖ₑ ≤ ‖b‖ₑ := by
  rw [enorm_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← ofReal_norm, ENNReal.ofReal_le_one, Real.norm_of_nonneg ha.1]
  exact ha.2

/-- The energy of a sum, if one function is constant off a small set. -/
private theorem exists_energy_add_le {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hE : ∀ i, ∫⁻ x, ‖frameDeriv T.frame i f x‖ₑ ^ 2 ∂T.volume ≠ ⊤) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η →
      T.volume (tsupport fun x => 1 - η x) ≤ δ → ∀ i,
        ∫⁻ x, ‖frameDeriv T.frame i (fun x => f x + η x) x‖ₑ ^ 2 ∂T.volume ≤
          ∫⁻ x, ‖frameDeriv T.frame i f x‖ₑ ^ 2 ∂T.volume + 1 +
            2 * ∫⁻ x, ‖frameDeriv T.frame i η x‖ₑ ^ 2 ∂T.volume := by
  have h1 (i : Fin n) : ∀ᶠ δ in 𝓝[>] (0 : ℝ≥0∞), ∀ A, T.volume A ≤ δ →
      ∫⁻ x in A, ‖frameDeriv T.frame i f x‖ₑ ^ 2 ∂T.volume < 1 := by
    obtain ⟨δ, hδ, h⟩ := exists_pos_setLIntegral_lt_of_measure_lt (hE i) one_ne_zero
    filter_upwards [Ioo_mem_nhdsGT hδ] with δ' hδ' A hA using h A (hA.trans_lt hδ'.2)
  obtain ⟨δ, hδ, hδ0⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, fun η hη hA i => ?_⟩
  set A := tsupport fun x => 1 - η x
  have hAm : MeasurableSet A := (isClosed_tsupport _).measurableSet
  have h2 (x : M) : ‖frameDeriv T.frame i (fun x => f x + η x) x‖ₑ ^ 2 ≤
      ‖frameDeriv T.frame i f x‖ₑ ^ 2 + A.indicator (fun x => ‖frameDeriv T.frame i f x‖ₑ ^ 2) x +
        2 * ‖frameDeriv T.frame i η x‖ₑ ^ 2 := by
    rw [frameDeriv_fun_add _ _ (hf.mdifferentiableAt (by simp)) (hη.mdifferentiableAt (by simp))]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← two_mul, ← mul_add]
      exact enorm_add_sq_le _ _
    · rw [frameDeriv_eq_zero (c := 1) ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy =>
        (sub_eq_zero.1 hy).symm), indicator_of_notMem hx]
      simp
  refine (lintegral_mono h2).trans ?_
  rw [lintegral_add_right _ ((measurable_enorm_sq hη i).const_mul 2),
    lintegral_add_right _ ((measurable_enorm_sq hf i).indicator hAm), lintegral_indicator hAm,
    lintegral_const_mul _ (measurable_enorm_sq hη i)]
  gcongr
  exact (hδ i A hA).le

/-- **Small energy**: there are smooth functions which vanish near a thin set and are one off a set
of small volume, with derivatives which are small in the mean square. -/
theorem IsThin.exists_energy_le (hS : IsThin T S) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ η ∧ (∀ x, η x ∈ Icc 0 1) ∧ (∀ᶠ x in 𝓝ˢ S, η x = 0) ∧
      T.volume (tsupport fun x => 1 - η x) ≤ ε ∧
        ∀ i, ∫⁻ x, ‖frameDeriv T.frame i η x‖ₑ ^ 2 ∂T.volume ≤ ε := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  -- sums of such functions whose energies grow linearly
  have h1 (N : ℕ) : ∀ ε : ℝ≥0∞, 0 < ε → ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      (∀ x, f x ∈ Icc 0 (N : ℝ)) ∧ (∀ᶠ x in 𝓝ˢ S, f x = 0) ∧
      T.volume (tsupport fun x => N - f x) ≤ ε ∧
        ∀ i, ∫⁻ x, ‖frameDeriv T.frame i f x‖ₑ ^ 2 ∂T.volume ≤ N * (1 + 2 * C) := by
    induction N with
    | zero =>
      refine fun ε _ => ⟨0, contMDiff_const, fun x => by simp, .of_forall fun _ => rfl, ?_,
        fun i => ?_⟩
      · simp [tsupport]
      · simp [frameDeriv_eq_zero (T := T) (f := 0) (c := 0) (.refl _ _)]
    | succ N ih =>
      intro ε hε
      obtain ⟨f, h2, h3, h4, h5, h6⟩ := ih (ε / 2) (ENNReal.half_pos hε.ne')
      obtain ⟨δ, hδ, h7⟩ := exists_energy_add_le (T := T) h2 fun i => ((h6 i).trans_lt
        (by finiteness)).ne
      obtain ⟨η, g2, g3, g4, g5, g6⟩ := hC (min δ (ε / 2)) (lt_min hδ (ENNReal.half_pos hε.ne'))
      refine ⟨fun x => f x + η x, h2.add g2, fun x => ?_, ?_, ?_, fun i => ?_⟩
      · push_cast
        exact ⟨add_nonneg (h3 x).1 (g3 x).1, add_le_add (h3 x).2 (g3 x).2⟩
      · filter_upwards [h4, g4] with x hx hx' using by rw [hx, hx', add_zero]
      · have h8 : tsupport (fun x => ((N + 1 : ℕ) : ℝ) - (f x + η x)) ⊆
            tsupport (fun x => N - f x) ∪ tsupport fun x => 1 - η x := by
          refine (congrArg tsupport (funext fun x => ?_)).trans_subset (tsupport_add _ _)
          push_cast
          exact add_sub_add_comm _ _ _ _
        exact (measure_mono h8).trans ((measure_union_le _ _).trans ((add_le_add h5
          (g5.trans (min_le_right _ _))).trans_eq (ENNReal.add_halves ε)))
      · refine (h7 η g2 (g5.trans (min_le_left _ _)) i).trans ?_
        rw [Nat.cast_add_one, add_one_mul, add_assoc]
        gcongr
        exacts [h6 i, g6 i]
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hε.ne' (b := 1 + 2 * C) (by finiteness)
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hN
  have hN1 : (0 : ℝ) < N := by positivity
  obtain ⟨f, h2, h3, h4, h5, h6⟩ := h1 N ε hε
  refine ⟨fun x => (N : ℝ)⁻¹ * f x, contMDiff_const.mul h2, fun x => ?_, ?_, ?_, fun i => ?_⟩
  · exact ⟨mul_nonneg (by positivity) (h3 x).1, (inv_mul_le_one₀ hN1).2 (h3 x).2⟩
  · exact h4.mono fun x hx => (congrArg ((N : ℝ)⁻¹ * ·) hx).trans (mul_zero _)
  · refine (measure_mono (closure_mono (Function.support_subset_iff'.2 fun x hx => ?_))).trans h5
    change 1 - (N : ℝ)⁻¹ * f x = 0
    rw [← sub_eq_zero.1 (Function.notMem_support.1 hx), inv_mul_cancel₀ hN1.ne', sub_self]
  · have h8 (x : M) : frameDeriv T.frame i (fun x => (N : ℝ)⁻¹ * f x) x =
        (N : ℝ)⁻¹ * frameDeriv T.frame i f x := by
      exact frameDeriv_clm_apply T.frame i (ContinuousLinearMap.mul ℝ ℝ (N : ℝ)⁻¹)
        (h2.mdifferentiableAt (by simp))
    simp only [h8, enorm_mul, mul_pow]
    rw [lintegral_const_mul _ (measurable_enorm_sq h2 i), enorm_inv (by exact_mod_cast hN0),
      Real.enorm_natCast]
    have h9 : (N : ℝ≥0∞)⁻¹ * N = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast hN0) (by simp)
    calc (N : ℝ≥0∞)⁻¹ ^ 2 * _ ≤ (N : ℝ≥0∞)⁻¹ ^ 2 * (N * (N * ε)) := by
          gcongr
          exact (h6 i).trans (by gcongr)
      _ = ((N : ℝ≥0∞)⁻¹ * N) ^ 2 * ε := by ring
      _ = ε := by rw [h9, one_pow, one_mul]

/-- A function with compact support is near a thin set equal to one with small support and small
energy. -/
private theorem exists_eventually_eq (hS : IsThin T S) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf1 : ∀ x, f x ∈ Icc 0 1) (hfc : HasCompactSupport f) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ h : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ h ∧ (∀ x, h x ∈ Icc 0 1) ∧
      Function.support h ⊆ Function.support f ∧ (∀ᶠ x in 𝓝ˢ S, h x = f x) ∧
        T.volume (tsupport h) ≤ δ ∧
          ∀ i, ∫⁻ x, ‖frameDeriv T.frame i h x‖ₑ ^ 2 ∂T.volume ≤ δ := by
  obtain ⟨B, hB⟩ := (MetricBundle.isSmooth_trivial (T := T).2 hf).exists_norm_deriv_le hfc
  simp only [MetricBundle.deriv_trivial] at hB
  have hB' (i : Fin n) (x : M) : ‖frameDeriv T.frame i f x‖ₑ ≤ ENNReal.ofReal B := by
    by_cases hx : x ∈ tsupport f
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hB x hx i)
    · rw [frameDeriv_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hx), enorm_zero]
      exact zero_le
  set c : ℝ≥0∞ := 2 * (1 + ENNReal.ofReal B ^ 2)
  have hc : c ≠ ⊤ := by finiteness
  obtain ⟨η, h1, h2, h3, h4, h5⟩ := hS.exists_energy_le (lt_min hδ (ENNReal.div_pos hδ.ne' hc))
  have h6 : ContMDiff I 𝓘(ℝ) ∞ fun x => 1 - η x := contMDiff_const.sub h1
  have hA : MeasurableSet (tsupport fun x => 1 - η x) := (isClosed_tsupport _).measurableSet
  refine ⟨fun x => f x * (1 - η x), hf.mul h6, fun x => ?_, Function.support_mul_subset_left _ _,
    h3.mono fun x hx => by simp [hx], ?_, fun i => ?_⟩
  · exact unitInterval.mul_mem (hf1 x) (Icc.one_sub_mem (h2 x))
  · exact (measure_mono (closure_mono (Function.support_mul_subset_right _ _))).trans
      (h4.trans (min_le_left _ _))
  · have h7 (x : M) : ‖frameDeriv T.frame i (fun x => f x * (1 - η x)) x‖ₑ ^ 2 ≤
        2 * (‖frameDeriv T.frame i η x‖ₑ ^ 2 +
          (tsupport fun x => 1 - η x).indicator (fun _ => ENNReal.ofReal B ^ 2) x) := by
      rw [frameDeriv_fun_mul _ _ (hf.mdifferentiableAt (by simp)) (h6.mdifferentiableAt (by simp)),
        frameDeriv_one_sub h1]
      refine (enorm_add_sq_le _ _).trans ?_
      gcongr
      · exact (enorm_mul_le (hf1 x)).trans_eq (enorm_neg _)
      · by_cases hx : x ∈ tsupport fun x => 1 - η x
        · rw [indicator_of_mem hx, mul_comm]
          gcongr
          exact (enorm_mul_le (Icc.one_sub_mem (h2 x))).trans (hB' i x)
        · simp [image_eq_zero_of_notMem_tsupport hx]
    refine (lintegral_mono h7).trans ?_
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (measurable_enorm_sq h1 i),
      lintegral_indicator_const hA]
    calc _ ≤ 2 * (δ / c + ENNReal.ofReal B ^ 2 * (δ / c)) := by
          gcongr
          exacts [(h5 i).trans (min_le_right _ _), h4.trans (min_le_right _ _)]
      _ = c * (δ / c) := by ring
      _ = δ := ENNReal.mul_div_cancel (by simp [c]) hc

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Derivatives of products of functions between zero and one. -/
private theorem enorm_frameDeriv_prod_le {κ : Type*} {g : κ → M → ℝ}
    (hg : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (g k)) (hg1 : ∀ k x, g k x ∈ Icc 0 1) (s : Finset κ) (i : Fin n)
    (x : M) : ‖frameDeriv T.frame i (fun x => ∏ k ∈ s, g k x) x‖ₑ ≤
      ∑ k ∈ s, ‖frameDeriv T.frame i (g k) x‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frameDeriv_fun_const]
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk, Finset.sum_insert hk]
    have h : ContMDiff I 𝓘(ℝ) ∞ fun x => ∏ k ∈ s, g k x := contMDiff_finsetProd fun k _ => hg k
    rw [frameDeriv_fun_mul _ _ ((hg k).mdifferentiableAt (by simp)) (h.mdifferentiableAt (by simp)),
      add_comm, mul_comm _ (∏ k ∈ s, g k x)]
    exact (enorm_add_le _ _).trans (add_le_add (enorm_mul_le ⟨Finset.prod_nonneg fun k _ =>
      (hg1 k x).1, Finset.prod_le_one (fun k _ => (hg1 k x).1) fun k _ => (hg1 k x).2⟩)
        ((enorm_mul_le (hg1 k x)).trans ih))

/-- Squares of sums and sums of squares with weights. -/
private theorem sum_sq_le {κ : Type*} {δ : κ → ℝ≥0} (hδ : ∀ k, 0 < δ k) (s : Finset κ)
    (h1 : ∑ k ∈ s, δ k ≤ 1) (a : κ → ℝ) :
    (∑ k ∈ s, ‖a k‖ₑ) ^ 2 ≤ ∑ k ∈ s, (δ k : ℝ≥0∞)⁻¹ * ‖a k‖ₑ ^ 2 := by
  simp only [enorm_eq_nnnorm, ← ENNReal.coe_inv (hδ _).ne']
  norm_cast
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (f := δ) (fun _ _ => zero_le)
    (fun _ _ => zero_le) fun k _ => ?_).trans (mul_le_of_le_one_left' h1)
  rw [mul_inv_cancel_left₀ (hδ k).ne']

/-- **Countable unions**: a closed set which is covered by countably many thin sets is thin. -/
theorem isThin_of_countable [T2Space M] [SigmaCompactSpace M] {ι : Type*} [Countable ι]
    {A : ι → Set M} (hA : ∀ i, IsThin T (A i)) (hS : IsClosed S) (h : S ⊆ ⋃ i, A i) :
    IsThin T S := by
  obtain ⟨J, f, -⟩ := SmoothBumpCovering.exists_isSubordinate I hS fun _ _ => univ_mem
  have : Countable J := countable_univ_iff.1 (f.locallyFinite.countable_univ fun j =>
    (f j).nonempty_support)
  refine ⟨hS, 1, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable (lt_min hε one_pos).ne' (J × ι)
  have h1 (k : J × ι) := exists_eventually_eq (hA k.2) (f k.1).contMDiff (fun x => (f k.1).mem_Icc)
    (f k.1).hasCompactSupport (δ := (min (δ k) (δ k ^ 2) : ℝ≥0))
      (by exact_mod_cast lt_min (hδ k) (pow_pos (hδ k) 2))
  choose u h1 h2 h3 h4 h5 h6 using h1
  have h7 (j : J) : ∃ s : Finset ι, S ∩ tsupport (f j) ⊆
      ⋃ i ∈ s, interior {x | u (j, i) x = f j x} := by
    refine ((f j).hasCompactSupport.inter_left hS).elim_finite_subcover _
      (fun i => isOpen_interior) fun x hx => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h hx.1)
    exact mem_iUnion.2 ⟨i, subset_interior_iff_mem_nhdsSet.2 (h4 (j, i)) hi⟩
  choose s hs using h7
  classical
  let g (k : J × ι) (x : M) : ℝ := if k.2 ∈ s k.1 then 1 - u k x else 1
  have hg (k : J × ι) : ContMDiff I 𝓘(ℝ) ∞ (g k) := by
    by_cases hk : k.2 ∈ s k.1
    · simpa only [g, if_pos hk] using contMDiff_const.sub (h1 k)
    · simpa only [g, if_neg hk] using contMDiff_const
  have hg1 (k : J × ι) (x : M) : g k x ∈ Icc 0 1 := by
    by_cases hk : k.2 ∈ s k.1
    · simpa only [g, if_pos hk] using Icc.one_sub_mem (h2 k x)
    · simp [g, if_neg hk]
  have hgl : LocallyFinite fun k => Function.mulSupport (g k) := fun x => by
    obtain ⟨V, hV, hfin⟩ := f.locallyFinite x
    refine ⟨V, hV, (hfin.biUnion fun j _ => (s j).finite_toSet.image (Prod.mk j)).subset ?_⟩
    rintro ⟨j, i⟩ ⟨y, hy, hyV⟩
    have hi : i ∈ s j := by_contra fun hi => hy (if_neg hi)
    refine mem_biUnion (x := j) ⟨y, h3 (j, i) fun h0 => hy ?_, hyV⟩ ⟨i, hi, rfl⟩
    simp [g, hi, h0]
  refine ⟨fun x => ∏ᶠ k, g k x, contMDiff_finprod hg hgl, fun x => finprod_induction (· ∈ Icc 0 1)
    unitInterval.one_mem (fun _ _ => unitInterval.mul_mem) fun k => hg1 k x,
    eventually_nhdsSet_iff_forall.2 fun x hx => ?_, ?_, fun i => ?_⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs _ ⟨hx, subset_tsupport _ (f.mem_support_ind x hx)⟩)
    filter_upwards [f.eventuallyEq_one x hx, isOpen_interior.mem_nhds hxi] with y hy hy'
    have h8 : u (f.ind x hx, i) y = 1 := (interior_subset hy').trans hy
    exact finprod_eq_zero _ (f.ind x hx, i) (by simp [g, hi, h8]) (hgl.point_finite y)
  · have h8 : tsupport (fun x => 1 - ∏ᶠ k, g k x) ⊆ ⋃ k, tsupport (u k) := by
      refine (closure_mono (t := ⋃ k, Function.mulSupport (g k)) fun x hx => ?_).trans ?_
      · by_contra hx'
        simp only [mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hx'
        exact hx (by simp [hx'])
      · rw [hgl.closure_iUnion]
        refine iUnion_mono fun k => closure_mono fun x hx h0 => hx ?_
        simp [g, h0]
    refine (measure_mono h8).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun k =>
      (h5 k).trans ?_).trans (hδε.le.trans (min_le_left _ _))))
    exact_mod_cast min_le_left _ _
  · have h8 (x : M) : ‖frameDeriv T.frame i (fun x => ∏ᶠ k, g k x) x‖ₑ ^ 2 ≤
        ∑' k, (δ k : ℝ≥0∞)⁻¹ * ‖frameDeriv T.frame i (g k) x‖ₑ ^ 2 := by
      obtain ⟨F, hF⟩ := finprod_eventually_eq_prod hgl x
      have h9 : frameDeriv T.frame i (fun x => ∏ᶠ k, g k x) x =
          frameDeriv T.frame i (fun x => ∏ k ∈ F, g k x) x := by
        rw [frameDeriv, EventuallyEq.mfderiv_eq hF]
        rfl
      rw [h9]
      refine (pow_le_pow_left' (enorm_frameDeriv_prod_le hg hg1 F i x) 2).trans
        ((sum_sq_le hδ F ?_ _).trans (ENNReal.sum_le_tsum F))
      have h10 := (ENNReal.sum_le_tsum F).trans (hδε.le.trans (min_le_right _ _))
      exact_mod_cast h10
    refine (lintegral_mono h8).trans ?_
    rw [lintegral_tsum fun k => ((measurable_enorm_sq (hg k) i).const_mul _).aemeasurable]
    refine (ENNReal.tsum_le_tsum fun k => ?_).trans (hδε.le.trans (min_le_right _ _))
    rw [lintegral_const_mul _ (measurable_enorm_sq (hg k) i)]
    have h9 : ∫⁻ x, ‖frameDeriv T.frame i (g k) x‖ₑ ^ 2 ∂T.volume ≤ (δ k : ℝ≥0∞) ^ 2 := by
      by_cases hk : k.2 ∈ s k.1
      · simp only [g, if_pos hk, frameDeriv_one_sub (h1 k), enorm_neg]
        exact (h6 k i).trans (by exact_mod_cast min_le_right _ _)
      · simp [g, if_neg hk, frameDeriv_fun_const]
    rw [ENNReal.inv_mul_le_iff (by exact_mod_cast (hδ k).ne') ENNReal.coe_ne_top, ← sq]
    exact h9

end FurtherProofs.InstantonKnot
