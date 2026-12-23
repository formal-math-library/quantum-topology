/-
Borel's lemma with parameters.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Borel's lemma with parameters

Any sequence of smooth coefficients on an open set of a finite dimensional space is the Taylor
series in one further variable, at zero, of a smooth function.  For coefficients of compact
support the function is a series of cut-off monomials with shrinking cut-offs; in general the
coefficients are split by a locally finite sequence of cut-off functions of the parameter.

## Main results

* `Gauge.AxelrodSinger.Parametrix.exists_smooth_iteratedDeriv_eq`.
-/

open Set Filter Function Finset
open scoped Topology ContDiff Manifold Nat

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Composing with a linear map of norm at most one does not increase higher derivatives. -/
theorem norm_iteratedFDeriv_comp_clm_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) {f : F → G} (hf : ContDiff ℝ ∞ f) (x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ k f (L x)‖ := by
  show ‖iteratedFDeriv ℝ k (f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf x (WithTop.coe_le_coe.2 le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hL

/-- The derivatives of a product of a function of the last variable and one of the parameter. -/
theorem norm_iteratedFDeriv_smul_prod_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {d : P → W}
    (hd : ContDiff ℝ ∞ d) (k : ℕ) (q : P × ℝ) :
    ‖iteratedFDeriv ℝ k (fun q : P × ℝ => g q.2 • d q.1) q‖ ≤
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * |iteratedDeriv i g q.2| * ‖iteratedFDeriv ℝ (k - i) d q.1‖ := by
  refine (norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (hg.comp contDiff_snd) (hd.comp contDiff_fst) q
    (WithTop.coe_le_coe.2 le_top)).trans (Finset.sum_le_sum fun i _ => ?_)
  have h1 := norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.snd ℝ P ℝ)
    (ContinuousLinearMap.norm_snd_le ℝ P ℝ) hg q i
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv (f := g), Real.norm_eq_abs] at h1
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.fst ℝ P ℝ)
      (ContinuousLinearMap.norm_fst_le ℝ P ℝ) hd q (k - i)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))

/-- A cut-off monomial whose derivatives below its degree are as small as required. -/
theorem exists_cutoff_monomial (m : ℕ) (D : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (A : ℕ → ℝ), ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] (fun t => t ^ m) ∧
      (∀ i t, |iteratedDeriv i g t| ≤ A i) ∧
      ∀ k < m, ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A i * |D (k - i)| ≤ ε := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set h : ℝ → ℝ := fun s => χ s * s ^ m with hh
  have hsm : ContDiff ℝ ∞ h := χ.contDiff.mul (contDiff_id.pow m)
  have hcs : HasCompactSupport h := χ.hasCompactSupport.mul_right
  choose H hH using fun i => (hsm.continuous_iteratedFDeriv
    (m := i) (WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
      (hcs.iteratedFDeriv i)
  have hH0 : ∀ i, 0 ≤ H i := fun i => (norm_nonneg _).trans (hH i 0)
  set T := ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * H i * |D (k - i)|
    with hT
  set a := max 1 (T / ε)
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha : 0 < a := one_pos.trans_le ha1
  have hterm : ∀ k i : ℕ, 0 ≤ (k.choose i : ℝ) * H i * |D (k - i)| := fun k i =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hH0 i)) (abs_nonneg _)
  refine ⟨fun t => (a ^ m)⁻¹ * h (a * t), fun i => (a ^ m)⁻¹ * a ^ i * H i,
    contDiff_const.mul (hsm.comp (contDiff_const.mul contDiff_id)), ?_, fun i t => ?_,
    fun k hk => ?_⟩
  · have hc : Tendsto (fun t : ℝ => a * t) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero a)
    filter_upwards [hc.eventually χ.eventuallyEq_one] with t ht
    simp only [hh, ht, one_mul, mul_pow, Pi.one_apply]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
  · rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul
      (hsm.of_le (WithTop.coe_le_coe.2 le_top)) a, abs_mul, abs_mul, abs_of_pos (inv_pos.2
      (pow_pos ha m)), abs_of_pos (pow_pos ha i), ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hH i _
  · calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((a ^ m)⁻¹ * a ^ i * H i) * |D (k - i)|
        ≤ ∑ i ∈ Finset.range (k + 1), a⁻¹ * ((k.choose i : ℝ) * H i * |D (k - i)|) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hpow : (a ^ m)⁻¹ * a ^ i ≤ a⁻¹ := by
            rw [inv_mul_le_iff₀ (pow_pos ha m), ← div_eq_mul_inv, le_div_iff₀ ha, ← pow_succ]
            exact pow_le_pow_right₀ ha1 (by simp at hi; omega)
          calc (k.choose i : ℝ) * ((a ^ m)⁻¹ * a ^ i * H i) * |D (k - i)|
              = ((a ^ m)⁻¹ * a ^ i) * ((k.choose i : ℝ) * H i * |D (k - i)|) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hpow (hterm k i)
      _ = a⁻¹ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * H i * |D (k - i)| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ a⁻¹ * T := mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (f := fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * H i * |D (k - i)|)
          (fun j _ => Finset.sum_nonneg fun i _ => hterm j i) (Finset.mem_range.2 hk))
          (inv_nonneg.2 ha.le)
      _ ≤ ε := by
          rw [inv_mul_le_iff₀ ha, ← div_le_iff₀ hε]
          exact le_max_right _ _

variable [CompleteSpace W]

/-- **Borel's lemma for coefficients of compact support**, with value zero where all coefficients
vanish. -/
theorem exists_contDiff_iteratedDeriv_eq {d : ℕ → P → W} (hd : ∀ n, ContDiff ℝ ∞ (d n))
    (hc : ∀ n, HasCompactSupport (d n)) :
    ∃ Φ : P → ℝ → W, ContDiff ℝ ∞ (fun q : P × ℝ => Φ q.1 q.2) ∧
      (∀ p n, iteratedDeriv n (Φ p) 0 = (n ! : ℝ) • d n p) ∧
      ∀ p, (∀ n, d n p = 0) → Φ p = 0 := by
  choose D hD using fun n j => ((hd n).continuous_iteratedFDeriv
    (m := j) (WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
      ((hc n).iteratedFDeriv j)
  choose g A hg hg0 hA hsmall using fun m =>
    exists_cutoff_monomial m (D m) (pow_pos (one_half_pos (α := ℝ)) m)
  set B : ℕ → ℕ → ℝ := fun k m =>
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * A m i * |D m (k - i)|
  have hA0 : ∀ m i, 0 ≤ A m i := fun m i => (abs_nonneg _).trans (hA m i 0)
  have hB : ∀ k, Summable (B k) := fun k => by
    refine Summable.of_norm_bounded_eventually_nat (summable_geometric_two) ?_
    filter_upwards [eventually_gt_atTop k] with m hm
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA0 m i)) (abs_nonneg _))]
    simpa using hsmall m k hm
  have hF : ∀ k m (q : P × ℝ),
      ‖iteratedFDeriv ℝ k (fun q : P × ℝ => g m q.2 • d m q.1) q‖ ≤ B k m := fun k m q => by
    refine (norm_iteratedFDeriv_smul_prod_le (hg m) (hd m) k q).trans
      (Finset.sum_le_sum fun i _ => ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hA m i q.2) (Nat.cast_nonneg _))
      ((hD m _ q.1).trans (le_abs_self _)) (norm_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (hA0 m i))
  refine ⟨fun p t => ∑' m, g m t • d m p, contDiff_tsum (N := ⊤)
    (f := fun m (q : P × ℝ) => g m q.2 • d m q.1)
    (fun m => ((hg m).comp contDiff_snd).smul ((hd m).comp contDiff_fst)) (fun k _ => hB k)
    (fun k m q _ => hF k m q), fun p n => ?_, fun p hp => funext fun t => by simp [hp]⟩
  have hs : ∀ m, ContDiff ℝ ∞ (fun t => g m t • d m p) := fun m => (hg m).smul contDiff_const
  have hder : ∀ k m t, iteratedDeriv k (fun t => g m t • d m p) t =
      iteratedDeriv k (g m) t • d m p := fun k m t =>
    iteratedDeriv_smul_const ((hg m).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) _
  have hb : ∀ k m t, ‖iteratedFDeriv ℝ k (fun t => g m t • d m p) t‖ ≤ B k m := fun k m t => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hder, norm_smul, Real.norm_eq_abs]
    have h0 : ‖d m p‖ ≤ |D m 0| := by
      simpa using (hD m 0 p).trans (le_abs_self _)
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul (hA m k t) h0 (norm_nonneg _) (hA0 m k)))
      ((Finset.single_le_sum (f := fun i => (k.choose i : ℝ) * A m i * |D m (k - i)|)
        (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA0 m i)) (abs_nonneg _))
        (Finset.self_mem_range_succ k)).trans_eq' ?_)
    · rfl
    · simp
  have h := iteratedFDeriv_tsum_apply (N := ⊤) hs (fun k _ => hB k) (fun k m t _ => hb k m t)
    (k := n) le_top (0 : ℝ)
  have hsum : Summable fun m => iteratedFDeriv ℝ n (fun t => g m t • d m p) 0 :=
    Summable.of_norm_bounded (hB n) fun m => hb n m 0
  rw [iteratedDeriv, h]
  refine ((ContinuousMultilinearMap.hasSum_eval hsum.hasSum _).tsum_eq.symm).trans ?_
  simp only [← iteratedDeriv.eq_def, hder]
  have hval : ∀ m, iteratedDeriv n (g m) 0 = if n = m then (m ! : ℝ) else 0 := fun m =>
    ((hg0 m).iteratedDeriv_eq n).trans (by rw [iteratedDeriv_fun_pow_zero]; split_ifs <;> simp)
  rw [tsum_eq_single n fun m hm => by rw [hval, if_neg hm.symm, zero_smul], hval, if_pos rfl]

variable [FiniteDimensional ℝ P]

omit [CompleteSpace W] in
/-- A locally finite sequence of functions of compact support in an open set with sum one. -/
theorem exists_partition {V : Set P} (hV : IsOpen V) :
    ∃ (θ : ℕ → P → ℝ) (U : ℕ → Set P), (∀ j, ContDiff ℝ ∞ (θ j)) ∧
      (∀ j, HasCompactSupport (θ j)) ∧ (∀ j, tsupport (θ j) ⊆ V) ∧ (∀ n, IsOpen (U n)) ∧
      (∀ p ∈ V, ∃ n, p ∈ U n) ∧ (∀ n, ∀ p ∈ U n, ∀ j, n < j → θ j p = 0) ∧
      ∀ n, ∀ p ∈ U n, ∑ j ∈ Finset.range (n + 1), θ j p = 1 := by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let E : CompactExhaustion V := CompactExhaustion.choice V
  set K : ℕ → Set P := fun n => Subtype.val '' E n
  have hKc : ∀ n, IsCompact (K n) := fun n => (E.isCompact n).image continuous_subtype_val
  have hKV : ∀ n, K n ⊆ V := fun n => image_subset_iff.2 fun x _ => x.2
  have hKi : ∀ n, K n ⊆ interior (K (n + 1)) := fun n =>
    (image_mono (E.subset_interior_succ n)).trans (hV.isOpenMap_subtype_val.image_interior_subset _)
  choose ψ hψ0 hψ1 _ using fun n => exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, P)
    (isOpen_interior (s := K (n + 1))).isClosed_compl (hKc n).isClosed
    (disjoint_compl_left.mono_right (hKi n))
  have hs : ∀ n, tsupport (ψ n) ⊆ K (n + 1) := fun n =>
    closure_minimal (fun p hp => interior_subset (by_contra fun hc => hp (hψ0 n hc)))
      (hKc (n + 1)).isClosed
  have hKmono : Monotone K := fun a b hab => image_mono (E.subset hab)
  refine ⟨fun j p => ψ j p - if j = 0 then 0 else ψ (j - 1) p, fun n => interior (K n),
    fun j => ?_, fun j => ?_, fun j => ?_, fun n => isOpen_interior, fun p hp => ?_,
    fun n p hp j hj => ?_, fun n p hp => ?_⟩
  · by_cases hj : j = 0
    · simpa [hj] using (ψ 0).contMDiff.contDiff
    · simpa [hj] using ((ψ j).contMDiff.contDiff).sub (ψ (j - 1)).contMDiff.contDiff
  · refine HasCompactSupport.intro (hKc (j + 1)) fun p hp => ?_
    have h0 : ψ j p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hs j h)
    rcases eq_or_ne j 0 with rfl | hj
    · simp [h0]
    · have h1 : ψ (j - 1) p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hp (hKmono (by omega) (hs (j - 1) h))
      simp [h0, h1]
  · refine (closure_minimal (fun p hp => ?_) (hKc (j + 1)).isClosed).trans (hKV _)
    by_contra hc
    have h0 : ψ j p = 0 := image_eq_zero_of_notMem_tsupport fun h => hc (hs j h)
    rcases eq_or_ne j 0 with rfl | hj
    · exact hp (by simp [h0])
    · have h1 : ψ (j - 1) p = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hc (hKmono (by omega) (hs (j - 1) h))
      exact hp (by simp [h0, h1])
  · obtain ⟨n, hn⟩ := E.exists_mem ⟨p, hp⟩
    exact ⟨n + 1, hKi n ⟨⟨p, hp⟩, hn, rfl⟩⟩
  · have h1 : ∀ i, n ≤ i → ψ i p = 1 := fun i hi => hψ1 i (hKmono hi (interior_subset hp))
    have hj0 : j ≠ 0 := by omega
    simp [hj0, h1 j hj.le, h1 (j - 1) (by omega)]
  · rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, if_false, if_true, sub_zero]
    rw [Finset.sum_range_sub (fun i => ψ i p)]
    simp [hψ1 n (interior_subset hp)]

/-- **Borel's lemma with parameters.** -/
theorem exists_smooth_iteratedDeriv_eq {V : Set P} (hV : IsOpen V) (c : ℕ → P → W)
    (hc : ∀ n, ContDiffOn ℝ ∞ (c n) V) :
    ∃ Φ : P → ℝ → W, ContDiffOn ℝ ∞ (fun q : P × ℝ => Φ q.1 q.2) (V ×ˢ univ) ∧
      ∀ p ∈ V, ∀ n, iteratedDeriv n (Φ p) 0 = (n ! : ℝ) • c n p := by
  obtain ⟨θ, U, hθ, hθc, hθV, hU, hcover, hfar, hone⟩ := exists_partition hV
  have hd : ∀ j n, ContDiff ℝ ∞ (fun p => θ j p • c n p) := fun j n =>
    contDiff_iff_contDiffAt.2 fun p => by
      by_cases hp : p ∈ V
      · exact (hθ j).contDiffAt.smul ((hc n).contDiffAt (hV.mem_nhds hp))
      · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport (θ j)).isOpen_compl.mem_nhds fun h => hp (hθV j h)]
          with x hx
        simp [image_eq_zero_of_notMem_tsupport hx]
  choose Φ hΦ hΦd hΦ0 using fun j =>
    exists_contDiff_iteratedDeriv_eq (hd j) fun n => (hθc j).smul_right
  have hfin : ∀ n, ∀ p ∈ U n, ∀ t, ∑' j, Φ j p t = ∑ j ∈ Finset.range (n + 1), Φ j p t :=
    fun n p hp t => tsum_eq_sum fun j hj => by
      rw [hΦ0 j p fun m => by simp [hfar n p hp j (by simpa using hj)], Pi.zero_apply]
  refine ⟨fun p t => ∑' j, Φ j p t, fun q hq => ?_, fun p hp n => ?_⟩
  · obtain ⟨m, hm⟩ := hcover q.1 hq.1
    refine ((ContDiff.sum fun j _ => hΦ j).contDiffAt.congr_of_eventuallyEq
      (f := fun q : P × ℝ => ∑ j ∈ Finset.range (m + 1), Φ j q.1 q.2) ?_).contDiffWithinAt
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds ((hU m).mem_nhds hm)] with r hr
    exact hfin m r.1 hr r.2
  · obtain ⟨m, hm⟩ := hcover p hp
    have e : (fun t => ∑' j, Φ j p t) = fun t => ∑ j ∈ Finset.range (m + 1), Φ j p t :=
      funext (hfin m p hm)
    show iteratedDeriv n (fun t => ∑' j, Φ j p t) 0 = _
    have hs : ∀ j, ContDiff ℝ ∞ (fun t => Φ j p t) := fun j =>
      (hΦ j).comp (contDiff_prodMk_right p)
    rw [e, iteratedDeriv_fun_sum fun j _ =>
      (hs j).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)]
    simp only [hΦd, smul_smul, ← Finset.sum_smul, ← Finset.mul_sum,
      hone m p hm, mul_one]

end Gauge.AxelrodSinger.Parametrix
