/-
Tame perturbations, their sums and products with functions of the time, as tame families.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Slab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TimeFactor

/-!
# Families of tame perturbations

A tame perturbation satisfies the estimates for perturbations that depend on the time and on a
number, and so do sums, subsequences, and products with functions of the time which converge with
all derivatives.

## Main results

* `FurtherProofs.MonopoleKnot.isTameFamily_const`: a tame perturbation.
* `FurtherProofs.MonopoleKnot.IsTameFamily.comp`, `FurtherProofs.MonopoleKnot.IsTameFamily.add`,
  `FurtherProofs.MonopoleKnot.IsTameFamily.smul`: subsequences, sums and products.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A quadratic polynomial takes a value above the one at zero near zero. -/
private theorem exists_sq_le_and_eq {A V R : ℝ} (m : ℝ) (hV : 0 < V) (hA : 0 ≤ A) (hR : A ≤ R) :
    ∃ κ : ℝ, κ ^ 2 ≤ (R + 1) / V ∧ A + (2 * κ * m + κ ^ 2 * V) = R + 1 := by
  set f : ℝ → ℝ := fun κ => A + (2 * κ * m + κ ^ 2 * V)
  have hf : Continuous f := by fun_prop
  have h1 : √((R + 1) / V) ^ 2 = (R + 1) / V := Real.sq_sqrt (div_nonneg (by linarith) hV.le)
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ ^ 2 = (R + 1) / V ∧ R + 1 ≤ f σ := by
    have h2 : √((R + 1) / V) ^ 2 * V = R + 1 := by rw [h1, div_mul_cancel₀ _ hV.ne']
    by_contra! h
    have h3 := h _ h1
    have h4 := h (-√((R + 1) / V)) (by rw [neg_sq, h1])
    simp only [f, neg_sq, h2] at h3 h4
    linarith
  obtain ⟨κ, hκ, hκ'⟩ := intermediate_value_uIcc (a := 0) (b := σ) hf.continuousOn
    (mem_uIcc_of_le (by simp only [f]; linarith) hσ')
  have h5 := abs_sub_left_of_mem_uIcc hκ
  rw [sub_zero, sub_zero] at h5
  exact ⟨κ, (sq_le_sq.2 h5).trans_eq hσ, hκ'⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Tame perturbations are tame families.** -/
theorem isTameFamily_const {m : ℕ∞} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame he u q) : IsTameFamily he u m fun _ _ => q where
  smooth _ z hz := IsSmoothMap.isSmoothFamily hq.smooth hz
  apply_gaugeField _ _ g hg x hx :=
    apply_gaugeField_of_isTame hq hu0 (contMDiff_direction he u hu hu0) hg hx
  linear_bound := hq.linear_bound.imp fun _ h _ _ => h
  covariant_bound R := by
    obtain ⟨μ, hμ⟩ := hq.covariant_bound 0 0 contMDiff_const contMDiff_const
    set V := cylinderIntegral e fun _ : ℝ × Y => (1 : ℝ)
    have hV : 0 ≤ V := cylinderIntegral_nonneg fun _ => zero_le_one
    obtain hV | hV := hV.eq_or_lt
    · have := isLocallyFiniteMeasure_frameVolume he
      have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
      have h : frameVolume e = 0 := by
        simpa [V, cylinderIntegral, measureReal_def, ENNReal.toReal_eq_zero_iff] using hV.symm
      exact ⟨0, fun n s c z _ _ _ => by simp [covariantNormSq, h]⟩
    · refine ⟨(2 + (R + 1) / V / 2) * μ √(R + 1) ^ 2, fun n s c z hc hz h => ?_⟩
      have h0 (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) (w : ℝ → MonopoleFloer.Field Y) :
          0 ≤ covariantNormSq he u c a w := cylinderIntegral_nonneg fun p =>
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
          (sq_le_covariantSq he (u := u) (c := c) (a := a) (w := w) p.1 p.2)
      have hA := h0 0 0 z
      have hF : 0 ≤ functionNormSq e c := integral_nonneg fun t => integral_nonneg fun y =>
        add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hR : 0 ≤ R := (add_nonneg hA hF).trans h
      obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℝ, κ ^ 2 ≤ (R + 1) / V ∧
          covariantNormSq he u 0 0 z + functionNormSq e (fun t y => c t y + κ) = R + 1 := by
        simp only [functionNormSq_add_const he hc, ← add_assoc (covariantNormSq he u 0 0 z)]
        exact exists_sq_le_and_eq _ hV (add_nonneg hA hF) h
      have h1 := hμ (fun t y => c t y + κ) z (hc.add contMDiff_const) hz
      simp only [Pi.zero_apply, sub_zero] at h1
      rw [hκ'] at h1
      have h2 := covariantNormSq_le_add_const he (contMDiff_direction he u hu hu0) hc.continuous
        (a := fun t => (z t).1) hz.1 (IsSmoothMap.isSmoothFamily hq.smooth hz) hu0 κ
      exact h2.trans (mul_le_mul (by linarith)
        ((Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h1)).1 h1)
        (h0 _ _ _) (by positivity))
  cauchy j s l z hj _ hl hz h := by
    have h1 := (hq.continuous_sobolev j hj).2 z hz h
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
      ha.trans_le (Real.sqrt_nonneg _), fun ε hε => ?_⟩
    filter_upwards [h1 (ε / 2) (half_pos hε)] with m hm
    have := hm ![] fun i => i.elim0
    rw [Fin.prod_univ_zero, mul_one] at this
    exact this.trans_lt (half_lt_self hε)

variable {m : ℕ∞} {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {he}
  (hp : IsTameFamily he u m p)
include hp

omit [T2Space Y] [CompactSpace Y] hu hu0 in
/-- Subsequences of tame families. -/
theorem IsTameFamily.comp {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) :
    IsTameFamily he u m fun n => p (l n) where
  smooth n := hp.smooth (l n)
  apply_gaugeField n := hp.apply_gaugeField (l n)
  linear_bound := hp.linear_bound.imp fun _ h n => h (l n)
  covariant_bound R := (hp.covariant_bound R).imp fun _ h n => h (l n)
  cauchy j s k z hj hjm hk := hp.cauchy j s (fun n => l (k n)) z hj hjm (hl.comp hk)

omit [T2Space Y] [CompactSpace Y] hu hu0 in
/-- The perturbations of a tame family after a shift of the time take smooth paths to smooth
paths. -/
theorem IsTameFamily.isSmoothFamily_shift (n : ℕ) (s : ℝ) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) : IsSmoothFamily fun t => p n (t + s) (z t) := by
  have h := hp.smooth n _ (isSmoothFamily_comp hz (contDiff_id.sub (contDiff_const (c := s))))
  simpa using isSmoothFamily_comp h (contDiff_id.add (contDiff_const (c := s)))

omit [T2Space Y] [CompactSpace Y] hu hu0 in
/-- The values of a tame family at smooth pairs are smooth. -/
theorem IsTameFamily.isSmoothField (n : ℕ) (t : ℝ) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) : IsSmoothField (p n t x) :=
  isSmoothField_slice (hp.smooth n _ (isSmoothFamily_const hx)) t

omit [T2Space Y] in
/-- Sums of tame families. -/
theorem IsTameFamily.add {p' : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp' : IsTameFamily he u m p') : IsTameFamily he u m fun n t x => p n t x + p' n t x where
  smooth n z hz := isSmoothFamily_add (hp.smooth n z hz) (hp'.smooth n z hz)
  apply_gaugeField n t g hg x hx := by
    rw [hp.apply_gaugeField n t g hg x hx, hp'.apply_gaugeField n t g hg x hx]
    exact Prod.ext rfl (funext fun _ => (spinorSMul_add _ _ _ _).symm)
  linear_bound := by
    obtain ⟨B, hB⟩ := hp.linear_bound
    obtain ⟨B', hB'⟩ := hp'.linear_bound
    refine ⟨B + B', fun n t x hx => ?_⟩
    rw [add_mul]
    exact (fieldNorm_add_le he 0 (hp.isSmoothField n t hx) (hp'.isSmoothField n t hx)).trans
      (add_le_add (hB n t x hx) (hB' n t x hx))
  covariant_bound R := by
    obtain ⟨C, hC⟩ := hp.covariant_bound R
    obtain ⟨C', hC'⟩ := hp'.covariant_bound R
    refine ⟨2 * C + 2 * C', fun n s c z hc hz h => ?_⟩
    exact (covariantNormSq_add_le (contMDiff_direction he u hu hu0) hc.continuous
      (a := fun t => (z t).1) hz.1 (hp.isSmoothFamily_shift n s hz)
      (hp'.isSmoothFamily_shift n s hz)).trans
        (by linarith [hC n s c z hc hz h, hC' n s c z hc hz h])
  cauchy j s l z hj hjm hl hz h := by
    have h1 := (hp.cauchy j s l z hj hjm hl hz h).add (hp'.cauchy j s l z hj hjm hl hz h)
    rw [add_zero] at h1
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun m => ?_) h1
    have h2 (n : ℕ) := hp.isSmoothFamily_shift (l n) s (hz n)
    have h3 (n : ℕ) := hp'.isSmoothFamily_shift (l n) s (hz n)
    refine (congrArg (pathNormNat e j) (add_sub_add_comm (fun t => p (l m.1) (t + s) (z m.1 t))
      (fun t => p' (l m.1) (t + s) (z m.1 t)) (fun t => p (l m.2) (t + s) (z m.2 t))
      fun t => p' (l m.2) (t + s) (z m.2 t))).trans_le ?_
    exact pathNormNat_add_le he j ((smoothPaths Y).sub_mem (h2 m.1) (h2 m.2))
      ((smoothPaths Y).sub_mem (h3 m.1) (h3 m.2))

/-- Products of tame families with functions of the time that converge with all derivatives. -/
theorem IsTameFamily.smul {β : ℕ → ℝ → ℝ} {β₀ : ℝ → ℝ} (hβ : ∀ n, ContDiff ℝ ∞ (β n))
    (hb : ∀ k, ∃ B : ℝ, ∀ n t, |iteratedDeriv k (β n) t| ≤ B)
    (hlim : ∀ k, TendstoLocallyUniformly (fun n => iteratedDeriv k (β n)) (iteratedDeriv k β₀)
      atTop) : IsTameFamily he u m fun n t x => β n t • p n t x where
  smooth n z hz := isSmoothFamily_smul (hp.smooth n z hz) (hβ n)
  apply_gaugeField n t g hg x hx := by
    rw [hp.apply_gaugeField n t g hg x hx]
    exact Prod.ext rfl (funext fun _ => (spinorSMul_smul _ _ _ _).symm)
  linear_bound := by
    obtain ⟨B, hB⟩ := hp.linear_bound
    obtain ⟨B', hB'⟩ := hb 0
    simp only [iteratedDeriv_zero] at hB'
    refine ⟨B' * B, fun n t x hx => ?_⟩
    rw [fieldNorm_smul he 0 (hp.isSmoothField n t hx), mul_assoc]
    exact mul_le_mul (hB' n t) (hB n t x hx) (Real.sqrt_nonneg _) ((abs_nonneg _).trans (hB' n t))
  covariant_bound R := by
    obtain ⟨C, hC⟩ := hp.covariant_bound R
    obtain ⟨B, hB⟩ := hb 0
    obtain ⟨B', hB'⟩ := hb 1
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at hB hB'
    refine ⟨4 * (max B B') ^ 2 * C, fun n s c z hc hz h => ?_⟩
    refine (covariantNormSq_smul_le he (contMDiff_direction he u hu hu0) hc.continuous
      (a := fun t => (z t).1) hz.1 (hp.isSmoothFamily_shift n s hz)
      (β := fun t => β n (t + s)) (B := max B B') ((hβ n).comp (contDiff_id.add contDiff_const))
      (fun t => (hB n _).trans (le_max_left _ _)) fun t => ?_).trans
        (mul_le_mul_of_nonneg_left (hC n s c z hc hz h) (by positivity))
    rw [deriv_comp_add_const]
    exact (hB' n _).trans (le_max_right _ _)
  cauchy j s l z hj hjm hl hz h := by
    have h1 := hp.cauchy j s l z hj hjm hl hz h
    set P : ℕ → ℝ → MonopoleFloer.Field Y := fun n t => p (l n) (t + s) (z n t)
    set b : ℕ → ℝ → ℝ := fun n t => β (l n) (t + s)
    have hP (n : ℕ) : IsSmoothFamily (P n) := hp.isSmoothFamily_shift (l n) s (hz n)
    have hb' (n : ℕ) : ContDiff ℝ ∞ (b n) := (hβ (l n)).comp (contDiff_id.add contDiff_const)
    have h0 (w : ℝ → MonopoleFloer.Field Y) : 0 ≤ pathNormNat e j w := Real.sqrt_nonneg _
    have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_fst
    have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_snd
    have h2 : Tendsto (fun m : ℕ × ℕ => pathNormNat e j fun t => b m.1 t • (P m.1 - P m.2) t) atTop
        (𝓝 0) := by
      choose B hB using hb
      have h3 := h1.const_mul (6 ^ j * ∑ i ∈ Finset.range (j + 1), |B i|)
      rw [mul_zero] at h3
      refine squeeze_zero (fun _ => h0 _) (fun m => pathNormNat_smul_le he j (hb' m.1)
        (fun i hi t _ => ?_) ((smoothPaths Y).sub_mem (hP m.1) (hP m.2))) h3
      simp only [b, iteratedDeriv_comp_add_const]
      exact (hB i (l m.1) (t + s)).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
    have h3 : Tendsto (fun m : ℕ × ℕ => pathNormNat e j fun t => (b m.1 t - b m.2 t) • P m.2 t)
        atTop (𝓝 0) := by
      obtain ⟨M, hM, hM'⟩ : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, pathNormNat e j (P n) ≤ M := by
        obtain ⟨⟨N, N'⟩, hN⟩ := eventually_atTop.1 (h1.eventually_le_const zero_lt_one)
        refine ⟨pathNormNat e j (P N') + 1, by linarith [h0 (P N')],
          (eventually_ge_atTop N).mono fun n hn => ?_⟩
        have h5 := pathNormNat_add_le he j ((smoothPaths Y).sub_mem (hP n) (hP N')) (hP N')
        rw [sub_add_cancel] at h5
        linarith [hN (n, N') ⟨hn, le_rfl⟩]
      refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (h0 _),
        fun ε hε => ?_⟩
      set δ : ℝ := ε / (2 * (6 ^ j * M))
      have hδ : 0 < δ := by positivity
      have h5 : ∀ᶠ n in atTop, ∀ i ≤ j, ∀ t ∈ Icc (0 : ℝ) 1,
          |iteratedDeriv i (b n) t - iteratedDeriv i β₀ (t + s)| ≤ δ / 2 := by
        refine hl.eventually (p := fun n => ∀ i ≤ j, ∀ t ∈ Icc (0 : ℝ) 1,
          |iteratedDeriv i (fun t => β n (t + s)) t - iteratedDeriv i β₀ (t + s)| ≤ δ / 2)
          ((finite_Iic j).eventually_all.2 fun i _ => ?_)
        filter_upwards [Metric.tendstoUniformlyOn_iff.1
          (tendstoLocallyUniformly_iff_forall_isCompact.1 (hlim i) (Icc s (1 + s)) isCompact_Icc)
          (δ / 2) (half_pos hδ)] with n hn t ht
        rw [iteratedDeriv_comp_add_const, ← Real.dist_eq, dist_comm]
        exact (hn _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).le
      filter_upwards [hfst.eventually h5, hsnd.eventually h5, hsnd.eventually hM'] with m h6 h7 h8
      refine (pathNormNat_smul_le he j ((hb' m.1).sub (hb' m.2)) (B := δ) (fun i hi t ht => ?_)
        (hP m.2)).trans_lt ?_
      · have hi' : ((i : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
        rw [iteratedDeriv_fun_sub ((hb' m.1).of_le hi').contDiffAt ((hb' m.2).of_le hi').contDiffAt]
        have h9 := abs_sub_le (iteratedDeriv i (b m.1) t) (iteratedDeriv i β₀ (t + s))
          (iteratedDeriv i (b m.2) t)
        rw [abs_sub_comm (iteratedDeriv i β₀ (t + s))] at h9
        linarith [h6 i hi t ht, h7 i hi t ht]
      · have h9 : 6 ^ j * δ * M = ε / 2 := by
          simp only [δ]
          field_simp
        linarith [mul_le_mul_of_nonneg_left h8 (show 0 ≤ 6 ^ j * δ by positivity)]
    have h4 := h2.add h3
    rw [add_zero] at h4
    refine squeeze_zero (fun _ => h0 _) (fun m => ?_) h4
    refine le_trans (le_of_eq (congrArg (pathNormNat e j) (funext fun t => ?_)))
      (pathNormNat_add_le he j (isSmoothFamily_smul ((smoothPaths Y).sub_mem (hP m.1) (hP m.2))
        (hb' m.1)) (isSmoothFamily_smul (hP m.2) ((hb' m.1).sub (hb' m.2))))
    simp only [Pi.sub_apply, Pi.add_apply, smul_sub, sub_smul]
    simp [P, b]

end FurtherProofs.MonopoleKnot
