/-
Primitives of exponentially decaying paths.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer

/-!
# Primitives of decaying paths

A path in a Banach space that decays exponentially is from some time on the derivative of a path
which decays in the same way and vanishes at negative times.

## Main result

* `FurtherProofs.InstantonKnot.exists_decaying_primitive`: the primitive.
-/

open Set Filter Topology MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- A smooth path which vanishes off a compact interval is bounded with all derivatives. -/
theorem isBddSmooth_of_eq_zero {u : ℝ → N} (hu : ContDiff ℝ ∞ u)
    (h : ∀ t ∉ Icc (0 : ℝ) 1, u t = 0) (j : ℕ) : IsBddSmooth j u := by
  have hb {v : ℝ → N} (hv : Continuous v) (h0 : ∀ t ∉ Icc (0 : ℝ) 1, v t = 0) :
      ∃ C, ∀ t, ‖v t‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hv.continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hC t ht).trans (le_max_left _ _)
    · simp [h0 t ht]
  induction j generalizing u with
  | zero => exact ⟨hu.continuous, hb hu.continuous h⟩
  | succ j ih =>
    refine ⟨hb hu.continuous h, deriv u, fun t => (hu.differentiable (by simp) t).hasDerivAt,
      ih (contDiff_infty_iff_deriv.1 hu).2 fun t ht => ?_⟩
    have h0 : u =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs using h s hs
    rw [h0.deriv_eq, deriv_const]

/-- The integral of an exponentially decaying path from the time `t` on. -/
theorem norm_integral_Ioi_le {b C : ℝ} (hb : 0 < b) {c : ℝ → N}
    (hc : ∀ t, 0 ≤ t → ‖c t‖ ≤ C * Real.exp (-b * t)) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in Ioi t, c s‖ ≤ C / b * Real.exp (-b * t) := by
  have hi : IntegrableOn (fun s => C * Real.exp (-b * s)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hb) t).const_mul C
  refine (norm_integral_le_of_norm_le hi ((ae_restrict_mem measurableSet_Ioi).mono
    fun s hs => hc s (ht.trans (le_of_lt hs)))).trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hb)]
  field_simp

/-- At positive times the weight does not depend on the rate at negative ones. -/
theorem weightExponent_of_nonneg (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    weightExponent a b t = b * (t * Real.smoothTransition t) := by
  rw [weightExponent, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)]
  ring

/-- **Primitives of decaying paths.**  A path which decays exponentially has from the time `1` on a
primitive that decays in the same way and vanishes at negative times. -/
theorem exists_decaying_primitive [CompleteSpace N] {a b : ℝ} (hb : 0 < b) {c : ℝ → N}
    (hc : ∀ j, IsBddSmooth j fun t => Real.exp (weightExponent a b t) • c t) :
    ∃ q q' : ℝ → N, (∀ t ≤ 0, q t = 0 ∧ q' t = 0) ∧ (∀ t, HasDerivAt q (q' t) t) ∧
      (∀ t, 1 ≤ t → q' t = c t) ∧
      ∀ a' j, IsBddSmooth j fun t => Real.exp (weightExponent a' b t) • q t := by
  have hcs : ContDiff ℝ ∞ c := by
    have h := ((contDiff_weightExponent a b).neg.exp).smul (contDiff_of_forall_isBddSmooth hc)
    rwa [show (fun t => Real.exp (-weightExponent a b t)) •
        (fun t => Real.exp (weightExponent a b t) • c t) = c from funext fun t => by
      rw [Pi.smul_apply', smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]] at h
  -- the tail of the integral
  set G : ℝ → N := fun t => ∫ s in Ioi t, c s
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, 0 ≤ t → ‖c t‖ ≤ C * Real.exp (-b * t) := by
    obtain ⟨C, hC⟩ := (hc 0).exists_bound
    refine ⟨C * Real.exp |b|, fun t ht => ?_⟩
    have h1 := hC t
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    have h2 := (abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := a) (b := b) ht)).1
    have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans h1
    calc ‖c t‖ = Real.exp (-weightExponent a b t) * (Real.exp (weightExponent a b t) * ‖c t‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (|b| + -b * t) * C := by
          gcongr
          linarith
      _ = _ := by rw [Real.exp_add]; ring
  have hint : ∀ t, IntegrableOn c (Ioi t) := fun t => by
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := t) (b := 0)).exists_bound_of_continuousOn
      hcs.continuous.continuousOn
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hb) t).const_mul (max C D)).mono'
      hcs.continuous.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    rcases le_total 0 s with h | h
    · exact (hC s h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have h1 := hD s ⟨le_of_lt hs, h⟩
      refine (h1.trans (le_max_right C D)).trans (le_mul_of_one_le_right
        ((norm_nonneg _).trans (h1.trans (le_max_right C D))) (Real.one_le_exp (by nlinarith)))
  have hG : ∀ t, HasDerivAt G (-c t) t := fun t => by
    have h : G = fun t => G 0 - ∫ s in (0 : ℝ)..t, c s := funext fun t => by
      rw [eq_sub_iff_add_eq', intervalIntegral.integral_interval_add_Ioi (hint 0) (hint t)]
    rw [h]
    simpa using (hcs.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub (G 0)
  have hGs : ContDiff ℝ ∞ G := contDiff_infty_iff_deriv.2
    ⟨fun t => (hG t).differentiableAt, by
      rw [show deriv G = fun t => -c t from funext fun t => (hG t).deriv]
      exact hcs.neg⟩
  set ψ := Real.smoothTransition
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff
  have hψ' : ∀ t ∉ Ioo (0 : ℝ) 1, deriv ψ t = 0 := fun t ht => by
    rcases le_or_gt t 0 with h | h
    · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
        simpa only [ψ, Real.smoothTransition.zero_of_nonpos h] using Real.smoothTransition.nonneg s)
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      simpa only [ψ, Real.smoothTransition.one_of_one_le (not_lt.1 fun h' => ht ⟨h, h'⟩)]
        using Real.smoothTransition.le_one s
  have hψd : ∀ t, HasDerivAt ψ (deriv ψ t) t := fun t => (hψ.differentiable (by simp) t).hasDerivAt
  have hψ0 : ∀ t ≤ 0, ψ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos ht
  set q : ℝ → N := fun t => -(ψ t • G t)
  set q' : ℝ → N := fun t => ψ t • c t - deriv ψ t • G t
  have hq : ∀ t, HasDerivAt q (q' t) t := fun t => by
    refine ((hψd t).smul (hG t)).neg.congr_deriv ?_
    simp only [q', smul_neg]
    abel
  have hqs : ContDiff ℝ ∞ q := (hψ.smul hGs).neg
  refine ⟨q, q', fun t ht => ?_, hq, fun t ht => ?_, fun a' j => ?_⟩
  · simp [q, q', hψ0 t ht, hψ' t fun h => absurd h.1 ht.not_gt]
  · simp [q', hψ' t fun h => absurd h.2 ht.not_gt, ψ, Real.smoothTransition.one_of_one_le ht]
  · set W := weightExponent a' b
    have hW : ContDiff ℝ ∞ W := contDiff_weightExponent a' b
    have hWd : ∀ t, HasDerivAt (fun s => Real.exp (W s)) (Real.exp (W t) * deriv W t) t :=
      fun t => ((hW.differentiable (by simp) t).hasDerivAt).exp
    have hbound : ∃ D, ∀ t, ‖Real.exp (W t) • q t‖ ≤ D := by
      refine ⟨Real.exp |b| * (C / b), fun t => ?_⟩
      have hCb : 0 ≤ C / b := div_nonneg (by simpa using (norm_nonneg _).trans (hC 0 le_rfl)) hb.le
      rcases le_total t 0 with ht | ht
      · simp only [q, hψ0 t ht, zero_smul, neg_zero, smul_zero, norm_zero]
        positivity
      have h1 := (abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := a') (b := b) ht)).2
      have h2 : ‖q t‖ ≤ C / b * Real.exp (-b * t) := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)).trans
          (norm_integral_Ioi_le hb hC ht)
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc Real.exp (W t) * ‖q t‖ ≤ Real.exp (|b| + b * t) * (C / b * Real.exp (-b * t)) := by
            gcongr
            linarith
        _ = _ := by
            rw [Real.exp_add, show -b * t = -(b * t) by ring, Real.exp_neg]
            field_simp
    have hR : ∀ j, IsBddSmooth j fun t => Real.exp (W t) • q' t := fun j => by
      have h1 : IsBddSmooth j fun t => ψ t • Real.exp (weightExponent a b t) • c t :=
        (isBddSmooth_of_eventually_const hψ (p := 0) (q := 1)
          (fun t ht => hψ0 t (by linarith)) (fun t ht => Real.smoothTransition.one_of_one_le ht.le)
          j).bilinear (hc j) (ContinuousLinearMap.lsmul ℝ ℝ)
      have h2 : IsBddSmooth j fun t => Real.exp (W t) • deriv ψ t • G t :=
        isBddSmooth_of_eq_zero (hW.exp.smul ((contDiff_infty_iff_deriv.1 hψ).2.smul hGs))
          (fun t ht => by
            simp [hψ' t fun h => ht ⟨h.1.le, h.2.le⟩]) j
      refine (congrArg (IsBddSmooth j) (funext fun t => ?_)).mp (h1.sub h2)
      rcases le_total t 0 with ht | ht
      · simp [q', hψ0 t ht]
      · simp only [q', W, smul_sub, weightExponent_of_nonneg _ _ ht]
        rw [smul_comm (ψ t)]
    induction j with
    | zero => exact ⟨(hW.exp.smul hqs).continuous, hbound⟩
    | succ j ih =>
      refine ⟨hbound, fun t => deriv W t • (Real.exp (W t) • q t) + Real.exp (W t) • q' t,
        fun t => ((hWd t).smul (hq t)).congr_deriv ?_,
        ((isBddSmooth_deriv_weightExponent a' b j).bilinear ih
          (ContinuousLinearMap.lsmul ℝ ℝ)).add (hR j)⟩
      simp only [smul_smul, mul_comm (deriv W t), add_comm]

end FurtherProofs.InstantonKnot
