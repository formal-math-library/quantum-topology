/-
Functions on manifolds with cylindrical ends which tend to zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Class
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TrivialEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Product
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Potential
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.TimeIntegral
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Functions which tend to zero on the ends

A function on a manifold with cylindrical ends is in `L²` if its derivative is and if, on the
slices, its products with functions which are not zero on any component are.  It tends to zero if it
is in `L²` and bounded with its derivative.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.tendsto_cocompact_of_norm_gradient_le`
* `FurtherProofs.InstantonKnot.IsEndSystem.memLp_of_potential`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (stepCutoff contDiff_stepCutoff stepCutoff_eq_one stepCutoff_eq_zero
  abs_stepCutoff_le_one)

noncomputable section

namespace FurtherProofs.InstantonKnot.IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → T.End (𝓡 3)}
  {f : M → ℝ} {R C : ℝ}

/-- **Functions with bounded derivatives** which are in `L²` tend to zero on cylindrical ends. -/
theorem tendsto_cocompact_of_norm_gradient_le (h : IsEndSystem τ Φ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf2 : MemLp f 2 (T.volume.restrict {x | R < τ x}))
    (hC : ∀ x, R < τ x → |f x| ≤ C ∧ ‖(MetricBundle.trivial T ℝ).gradient f x‖ ≤ C) :
    Tendsto f (cocompact M) (𝓝 0) := by
  set F := MetricBundle.trivial T ℝ
  have hg : F.forms.IsSmooth (F.gradient τ) :=
    MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 h.contMDiff)
  have hm : MeasurableSet {x | R < τ x} :=
    (isOpen_lt continuous_const h.contMDiff.continuous).measurableSet
  obtain ⟨B, hB⟩ := h.isSecondExhaustion.exists_bound
  obtain ⟨D, hD⟩ := h.isSecondExhaustion.exists_bound_gradient
  obtain ⟨B', hB'⟩ : ∃ B', ∀ x, ‖F.gradient τ x‖ ≤ B' := by
    refine ⟨√(4 : ℕ) * |B| * ‖(1 : ℝ)‖, fun x => ?_⟩
    have h1 : F.gradient τ x = T.tensorDeriv ℝ τ x 1 := PiLp.ext fun i => by
      rw [T.tensorDeriv_apply, smul_eq_mul, mul_one]
      exact MetricBundle.deriv_trivial i τ x
    exact h1 ▸ (T.tensorDeriv ℝ τ x).le_of_opNorm_le (T.norm_tensorDeriv_le (abs_nonneg B) fun i =>
      (hB x i).trans (le_abs_self B)) 1
  -- the product with the gradient of the time is a one-form
  set χ : M → ℝ := fun x => (1 - stepCutoff R (τ x)) * f x
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ :=
    (contMDiff_const.sub ((contDiff_stepCutoff R).contMDiff.comp h.contMDiff)).mul hf
  have hχf (x : M) (hx : R + 1 ≤ τ x) : χ x = f x := by
    show (1 - stepCutoff R (τ x)) * f x = _
    rw [stepCutoff_eq_zero hx, sub_zero, one_mul]
  have hw : F.forms.IsSmooth fun x => χ x • F.gradient τ x := hg.smul hχ
  have h1 := h.tendsto_cocompact_of_memLp (F := F) (w := fun x => χ x • F.gradient τ x) (R := R + 2)
    (B := (4 : ℕ) * (C * D + B' * C)) (fun k => (Φ k).isIdentification_trivial ℝ) hw ?_ ?_
  · rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
    refine h1.congr' ?_
    filter_upwards [(h.isCompact_le (max 0 (R + 1))).compl_mem_cocompact] with x hx
    obtain ⟨hx0, hxR⟩ := max_lt_iff.1 (not_le.1 (show ¬τ x ≤ max 0 (R + 1) from hx))
    rw [hχf x hxR.le]
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx0
    rw [norm_smul, h.gradient_map hp, PiLp.norm_single, Real.norm_eq_abs (Φ k).sign,
      (Φ k).abs_sign, mul_one]
  · have h2 : T.IsNear ({x | R < τ x}.indicator f) 0 := by
      refine ⟨by simpa using (memLp_indicator_iff_restrict hm).2 hf2, |C|, fun x => ?_⟩
      rw [Pi.zero_apply, sub_zero]
      by_cases hx : R < τ x
      · rw [indicator_of_mem (s := {x | R < τ x}) hx]
        exact (hC x hx).1.trans (le_abs_self C)
      · rw [indicator_of_notMem (s := {x | R < τ x}) hx, norm_zero]
        exact abs_nonneg C
    refine (h2.memLp_four.const_mul (2 * B')).of_le hw.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rcases le_or_gt (τ x) R with hx | hx
    · have h3 : χ x = 0 := by
        show (1 - stepCutoff R (τ x)) * f x = 0
        rw [stepCutoff_eq_one hx, sub_self, zero_mul]
      rw [h3, zero_smul, norm_zero]
      exact norm_nonneg _
    · have h3 : ‖1 - stepCutoff R (τ x)‖ ≤ 1 + 1 :=
        norm_sub_le_of_le norm_one.le (abs_stepCutoff_le_one _ _)
      rw [Pi.zero_apply, sub_zero, indicator_of_mem (s := {x | R < τ x}) hx, norm_smul, norm_mul,
        norm_mul, norm_mul, Real.norm_ofNat, mul_right_comm]
      refine mul_le_mul_of_nonneg_right (mul_le_mul (h3.trans_eq one_add_one_eq_two)
        ((hB' x).trans (le_abs_self B')) (norm_nonneg _) zero_le_two) (norm_nonneg _)
  · intro x hx
    have h2 : ‖F.forms.gradient (fun x => f x • F.gradient τ x) x‖ ≤ C * D + B' * C := by
      obtain ⟨h3, h4⟩ := hC x ((lt_add_of_pos_right _ zero_lt_two).trans_le hx)
      refine (congrArg norm (F.forms.isParallelPairing_smul.gradient
        (MetricBundle.isDiffAt_trivial.2 (hf.mdifferentiableAt (by simp)))
          (hg.isDiffAt x))).trans_le ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      · exact (MetricBundle.norm_mapForm_le_mul (norm_nonneg (f x)) (fun p => (norm_smul _ p).le)
          _).trans (mul_le_mul h3 (hD x) (norm_nonneg _) ((abs_nonneg _).trans h3))
      · exact (MetricBundle.norm_mapForm_le_mul (norm_nonneg (F.gradient τ x)) (fun r =>
          (norm_smul r _).le.trans_eq (mul_comm _ _)) _).trans
            (mul_le_mul (hB' x) h4 (norm_nonneg _) ((norm_nonneg _).trans (hB' x)))
    have h5 : (fun x => χ x • F.gradient τ x) =ᶠ[𝓝 x] fun x => f x • F.gradient τ x := by
      filter_upwards [(isOpen_lt continuous_const h.contMDiff.continuous).mem_nhds
        (show R + 1 < τ x from (add_lt_add_of_le_of_lt le_rfl one_lt_two).trans_le hx)] with y hy
            using by rw [hχf y (le_of_lt hy)]
    rw [← MetricBundle.gradient_congr h5] at h2
    set w := fun x => χ x • F.gradient τ x
    refine (norm_sum_le_of_le (f := fun i => valueSymbol ℝ i (F.forms.deriv i w x)) Finset.univ
      fun i _ => (isDiracSymbol_valueSymbol.norm_map i _).trans_le
        ((PiLp.norm_apply_le (F.forms.gradient w x) i).trans h2)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) ((norm_nonneg _).trans h2))
      (by nlinarith [norm_nonneg (w x), sq_nonneg ‖w x‖])

/-- **Functions with a potential on the slices** are in `L²` if their derivatives and their products
with the potential are. -/
theorem memLp_of_potential (h : IsEndSystem τ Φ) {ℓ : ∀ k, (Φ k).Slice → ℝ}
    (hℓ : ∀ k, Continuous (ℓ k))
    (h0 : ∀ k, ∀ U : Set (Φ k).Slice, IsClopen U → U.Nonempty → ∃ y ∈ U, ℓ k y ≠ 0)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hR : 0 ≤ R) {p : M → ℝ} (hp : MemLp p 2 T.volume)
    (h1 : ∀ x, R < τ x → ‖(MetricBundle.trivial T ℝ).gradient f x‖ ≤ p x)
    (h2 : ∀ k t y, R < (Φ k).sign * t →
      |ℓ k y * f ((Φ k).map (t, y))| ≤ p ((Φ k).map (t, y))) :
    MemLp f 2 (T.volume.restrict {x | R < τ x}) := by
  choose C hC using fun k => (Φ k).frame.exists_eLpNorm_le (hℓ k) (h0 k)
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨hf.continuous.aestronglyMeasurable, ((h.eLpNorm_le hR (g := p) (C := 2 * D)
    hf.continuous.aestronglyMeasurable hp.1 fun k s hs => ?_).trans_lt (ENNReal.mul_lt_top
      ENNReal.coe_lt_top ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hp.2)))⟩
  have hs0 : 0 < (Φ k).sign * s := hR.trans_lt hs
  refine (hC k (ℓ k) (hℓ k).aestronglyMeasurable (by simp) _
    ((Φ k).contMDiff_comp_slice hf hs0)).trans ?_
  have h3 : eLpNorm ((MetricBundle.trivial (Φ k).frame ℝ).gradient fun y => f ((Φ k).map (s, y))) 2
      (Φ k).frame.volume ≤ eLpNorm (fun y => p ((Φ k).map (s, y))) 2 (Φ k).frame.volume :=
    eLpNorm_mono_real fun y => ((Φ k).norm_gradient_slice_le hf hs0 y).trans (h1 _ (hs.trans_eq
      (h.apply_map k _ (((Φ k).mem_source_map (s, y)).2 hs0)).symm))
  have h4 : eLpNorm (fun y => ℓ k y * f ((Φ k).map (s, y))) 2 (Φ k).frame.volume ≤
      eLpNorm (fun y => p ((Φ k).map (s, y))) 2 (Φ k).frame.volume :=
    eLpNorm_mono_real fun y => h2 k s y hs
  refine (mul_le_mul' (ENNReal.coe_le_coe.2 (hD ⟨k, rfl⟩)) (add_le_add h3 h4)).trans_eq ?_
  push_cast
  ring

end FurtherProofs.InstantonKnot.IsEndSystem
