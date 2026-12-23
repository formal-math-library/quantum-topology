/-
Approximate solutions of the Laplace equation with compact support.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LaplaceSolution

/-!
# Approximate solutions of the Laplace equation

The solutions of the Laplace equation with a test function on the right need not have compact
support.  If the manifold has a proper function with bounded derivatives of first and second order,
then they are cut off with an error that is small in the norm of the right sides: a solution and
its covariant derivative have finite norms, and the derivatives of the cut-offs are small.

## Main results

* `FurtherProofs.PropertyP.IsKernelFamily.sourceNorm_ne_top`: solutions have finite norms.
* `FurtherProofs.PropertyP.exists_sourceNorm_covLaplacian_sub_le`: the Laplacians of test
  functions are dense.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The norm in the mean of a bounded function. -/
private theorem eLpNorm_one_le {Y V : Type*} [MeasurableSpace Y] [NormedAddCommGroup V]
    {ν : Measure Y} {C s : ℝ≥0} (hν : ν univ ≤ C) {f : Y → V} (hf : ∀ x, ‖f x‖ ≤ s) :
    eLpNorm f 1 ν ≤ C * s := by
  refine (eLpNorm_le_of_ae_bound (ae_of_all _ hf)).trans ?_
  rw [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_left hν _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}

/-- Cut-offs with small derivatives of first and second order. -/
private theorem exists_cutoff [T2Space M] (he : IsLocalFrameOn I E ∞ e univ) (hτ : IsExhaustion e τ)
    (hτ2 : ∃ B : ℝ, ∀ x i, |frameDeriv e i (frameDeriv e i τ) x| ≤ B) {K : Set M}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (HasCompactSupport fun x => ψ (τ x)) ∧ (∀ x ∈ K, ψ (τ x) = 1) ∧
      ∀ x i, |frameDeriv e i (fun y => ψ (τ y)) x| ≤ ε ∧
        |frameDeriv e i (frameDeriv e i fun y => ψ (τ y)) x| ≤ ε := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  obtain ⟨B, hB⟩ := hτ.exists_bound
  obtain ⟨B', hB'⟩ := hτ2
  have h1 : ContDiff ℝ ∞ (deriv (stepCutoff 1)) := (contDiff_stepCutoff 1).iterate_deriv 1
  obtain ⟨D', hD'⟩ := (h1.continuous_deriv (by simp)).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc fun t ht => deriv_stepCutoff_eq_zero (r := 1) ht).deriv
  obtain ⟨T, hT⟩ := (hK.image hτ.contMDiff.continuous).bddAbove
  have h2 : ∀ b c : ℝ, 0 < c → ∀ᶠ a in 𝓝[>] (0 : ℝ), a * b < c := fun b c hc =>
    nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' 0 0
      (zero_mul b)).eventually_lt_const hc)
  obtain ⟨a, ⟨⟨h3, h4⟩, h5, h6⟩, ha⟩ := (((h2 (D * B) ε hε).and
    (h2 (D' * B ^ 2 + D * B') ε hε)).and ((h2 1 1 one_pos).and (h2 T 1 one_pos))).and
      self_mem_nhdsWithin |>.exists
  have hσ : ContDiff ℝ ∞ fun t => stepCutoff 1 (a * t) :=
    (contDiff_stepCutoff 1).comp (contDiff_const.mul contDiff_id)
  have h7 : deriv (fun t => stepCutoff 1 (a * t)) = fun t => a * deriv (stepCutoff 1) (a * t) :=
    funext fun t => deriv_comp_mul_left a _ t
  have h8 : ContDiff ℝ ∞ fun t => a * deriv (stepCutoff 1) (a * t) :=
    contDiff_const.mul (h1.comp (contDiff_const.mul contDiff_id))
  have h9 : ∀ t, deriv (fun t => a * deriv (stepCutoff 1) (a * t)) t =
      a * (a * deriv (deriv (stepCutoff 1)) (a * t)) := fun t => by
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have h10 : ∀ i, frameDeriv e i (fun y => stepCutoff 1 (a * τ y)) =
      fun x => a * deriv (stepCutoff 1) (a * τ x) * frameDeriv e i τ x := fun i => by
    ext x
    rw [hτ.frameDeriv_comp (hσ.differentiable (by simp)), h7]
  refine ⟨_, hσ, hτ.hasCompactSupport_comp (r := a⁻¹ * 2) fun t ht => stepCutoff_eq_zero ?_,
    fun x hx => stepCutoff_eq_one ?_, fun x i => ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ ha] at ht
    linarith
  · exact (mul_le_mul_of_nonneg_left (hT (mem_image_of_mem τ hx)) (le_of_lt ha)).trans h6.le
  · rw [h10, abs_mul, abs_mul, abs_of_pos ha]
    refine le_trans ?_ h3.le
    rw [mul_assoc]
    gcongr
    exacts [hD _ _, hB _ _]
  · have h12 : MDifferentiableAt I 𝓘(ℝ) (fun y => a * deriv (stepCutoff 1) (a * τ y)) x :=
      (h8.contMDiff.comp hτ.contMDiff).mdifferentiableAt (by simp)
    rw [h10, frameDeriv_fun_mul e i h12 ((contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i) hτ.contMDiff).mdifferentiableAt (by simp)),
      hτ.frameDeriv_comp (h8.differentiable (by simp)), h9]
    refine (abs_add_le _ _).trans (le_trans ?_ h4.le)
    have h11 : a * |deriv (deriv (stepCutoff 1)) (a * τ x)| ≤ 1 * D' :=
      mul_le_mul (by linarith) (hD' _) (abs_nonneg _) zero_le_one
    have h13 : |deriv (stepCutoff 1) (a * τ x)| * |frameDeriv e i (frameDeriv e i τ) x| ≤ D * B' :=
      mul_le_mul (hD _ _) (hB' _ _) (abs_nonneg _) hD0
    have h14 := mul_le_mul h11 (pow_le_pow_left₀ (abs_nonneg _) (hB x i) 2) (sq_nonneg _)
      (by linarith [(norm_nonneg _).trans (hD' 0)])
    simp only [abs_mul, abs_of_pos ha]
    linarith [mul_le_mul_of_nonneg_left (add_le_add h14 h13) (le_of_lt ha)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {C C₀ : ℝ≥0} {X : Type*} {κ : X → Measure M} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} {r : M → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}

/-- A solution in `L²` with finite energy of a Laplace equation with bounded right side has finite
norms. -/
theorem IsKernelFamily.sourceNorm_ne_top (hκ : IsKernelFamily he κ C) (hA : IsConnection I q A)
    {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hf2 : MemLp f 2 (frameVolume e))
    (hd2 : MemLp (covForm e A f) 2 (frameVolume e)) {R : ℝ≥0}
    (hR : ∀ x, ‖covLaplacian he A f x‖ ≤ R) :
    sourceNorm (frameVolume e) κ f ≠ ⊤ ∧ sourceNorm (frameVolume e) κ (covForm e A f) ≠ ⊤ := by
  have h1 : ∀ x, eLpNorm (covLaplacian he A f) 1 (κ x) ≤ C * R := fun x =>
    eLpNorm_one_le (hκ.measure_univ_le x) hR
  have hA' := fun i => (hA i).1
  have hA0 := fun i => (hA i).2.1
  have ha : C * (eLpNorm f 2 (frameVolume e) + C * R) ≠ ⊤ := by finiteness [hf2.2]
  set s := (C * (eLpNorm f 2 (frameVolume e) + C * R)).toNNReal
  have hs : ∀ y, ‖f y‖ ≤ s := fun y => by
    have h2 := (hκ.enorm_le A f y hA' hA0 hf).trans
      (mul_le_mul_right (add_le_add_right (iSup_le h1) _) _)
    rwa [← ENNReal.coe_toNNReal ha, enorm_le_coe] at h2
  obtain ⟨B, hB, h3⟩ : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ x, eLpNorm (covForm e A f) 1 (κ x) ≤ B := by
    refine ⟨_, ENNReal.mul_ne_top (a := 1 + C * s * (s + C * R)) (by finiteness)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.coe_ne_top (r := C))), fun x =>
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
          (continuous_covForm he (fun i => (hA' i).continuous) hf).aestronglyMeasurable).trans
            (mul_le_mul' ?_ (ENNReal.rpow_le_rpow (hκ.measure_univ_le x) (by norm_num)))⟩
    rcases le_total (eLpNorm (covForm e A f) 2 (κ x)) 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow h two_ne_zero).trans ((hκ.eLpNorm_covForm_sq_le A f s x hA' hA0 hf
        hs).trans ((mul_le_mul_right (add_le_add_right (h1 x) _) _).trans le_add_self))
  exact ⟨ne_top_of_le_ne_top (b := eLpNorm f 2 (frameVolume e) + C * s) (by finiteness [hf2.2])
    (sourceNorm_le_iff.2 ⟨le_self_add, fun x =>
      (eLpNorm_one_le (hκ.measure_univ_le x) hs).trans le_add_self⟩),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hd2.eLpNorm_ne_top, hB⟩)
      (sourceNorm_le_iff.2 ⟨le_self_add, fun x => (h3 x).trans le_add_self⟩)⟩

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G]

/-- **Approximate solutions with compact support.**  The Laplacians of test functions are dense in
the test functions, for the norm of the right sides. -/
theorem exists_sourceNorm_covLaplacian_sub_le (ht : IsTwist e q) {N : ℝ≥0}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hκ : IsKernelFamily he κ C)
    (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) x, τ (g • x) = τ x)
    (hτ2 : ∃ B : ℝ, ∀ x i, |frameDeriv e i (frameDeriv e i τ) x| ≤ B)
    (hA : IsConnection I q A) (hC : HasGap (I := I) e q A C₀) (hr : IsTwistedTest I q r)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ η, IsTwistedTest I q η ∧
      sourceNorm (frameVolume e) κ (fun x => covLaplacian he A η x - r x) ≤ δ := by
  obtain ⟨f, hf, hf0, hft, hf2, hd2, hL⟩ := hC.exists_covLaplacian_eq ht hN hτ hA hr
  obtain ⟨R, hR⟩ := hr.contMDiff.continuous.bounded_above_of_compact_support hr.hasCompactSupport
  obtain ⟨h1, h2⟩ := hκ.sourceNorm_ne_top hA hf hf2 hd2 (R := R.toNNReal) fun x =>
    (hL x ▸ hR x).trans (Real.le_coe_toNNReal R)
  obtain ⟨ε, hε, h3⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 8)) h2,
      ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := 4 * (1 + 4 * N))) h1⟩) hδ.ne'
  obtain ⟨ψ, hψ, hψc, hψ1, hψb⟩ := exists_cutoff he hτ hτ2 hr.hasCompactSupport hε
  have hχ : ContMDiff I 𝓘(ℝ) ∞ fun x => ψ (τ x) := hψ.contMDiff.comp hτ.contMDiff
  have hA' := fun i => (hA i).1
  have hd := fun i => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hχ
  have hdd := fun i => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hd i)
  have hD := fun i => contMDiff_covDeriv he hA' hf i
  have h4 : (fun x => covLaplacian he A (fun y => ψ (τ y) • f y) x - r x) =
      (fun x => ∑ i, (2 * frameDeriv e i (fun y => ψ (τ y)) x) • covDeriv e A f i x) +
        fun x => ∑ i, (frameDeriv e i (frameDeriv e i fun y => ψ (τ y)) x +
          frameDivergence he i x * frameDeriv e i (fun y => ψ (τ y)) x) • f x := funext fun x => by
    have h5 : ψ (τ x) • r x = r x := by
      by_cases hx : x ∈ tsupport r
      · rw [hψ1 x hx, one_smul]
      · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
    have h6 : ∀ i, covDeriv e A (fun y => ψ (τ y) • f y) i = fun x => ψ (τ x) • covDeriv e A f i x +
        frameDeriv e i (fun y => ψ (τ y)) x • f x := fun i => funext fun x =>
      covDeriv_fun_smul A (hχ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) i
    have h7 : ∀ i, covDeriv e A (covDeriv e A (fun y => ψ (τ y) • f y) i) i x =
        ψ (τ x) • covDeriv e A (covDeriv e A f i) i x +
          frameDeriv e i (fun y => ψ (τ y)) x • covDeriv e A f i x +
          (frameDeriv e i (fun y => ψ (τ y)) x • covDeriv e A f i x +
            frameDeriv e i (frameDeriv e i fun y => ψ (τ y)) x • f x) := fun i => by
      rw [h6]
      exact (covDeriv_fun_add A ((hχ.smul (hD i)).mdifferentiableAt (by simp))
        (((hd i).smul hf).mdifferentiableAt (by simp)) i).trans (congrArg₂ _ (covDeriv_fun_smul A
          (hχ.mdifferentiableAt (by simp)) ((hD i).mdifferentiableAt (by simp)) i)
            (covDeriv_fun_smul A ((hd i).mdifferentiableAt (by simp))
              (hf.mdifferentiableAt (by simp)) i))
    rw [← h5, ← hL, covLaplacian_apply, covLaplacian_apply, Finset.smul_sum,
      ← Finset.sum_sub_distrib, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h7, h6]
    module
  refine ⟨fun x => ψ (τ x) • f x, ⟨hχ.smul hf, hψc.smul_right, fun x => ?_,
    hft.smul fun g x => by rw [hτG]⟩, ?_⟩
  · rw [Quaternion.re_smul, hf0, smul_zero]
  rw [h4]
  refine (sourceNorm_add_le ?_ ?_).trans ((add_le_add (sourceNorm_le_mul (c := 8 * ε)
    (g := covForm e A f) fun x => ?_) (sourceNorm_le_mul (c := 4 * (1 + 4 * N) * ε) (g := f)
      fun x => ?_)).trans (le_trans (le_of_eq ?_) h3.le))
  · exact continuous_finsetSum _ fun i _ => (continuous_const.mul (hd i).continuous).smul
      (hD i).continuous
  · exact continuous_finsetSum _ fun i _ => ((hdd i).continuous.add
      ((continuous_frameDivergence he i).mul (hd i).continuous)).smul hf.continuous
  · refine (norm_sum_le_of_le _ (n := fun _ => 2 * ε * ‖covForm e A f x‖) fun i _ => ?_).trans_eq ?_
    · rw [norm_smul, norm_mul, Real.norm_two]
      gcongr
      exacts [(hψb x i).1, PiLp.norm_apply_le (covForm e A f x) i]
    · simp
      ring
  · refine (norm_sum_le_of_le _ (n := fun _ => (ε + 4 * N * ε) * ‖f x‖) fun i _ => ?_).trans_eq ?_
    · have h5 : |frameDivergence he i x| ≤ 4 * N := (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => hN x j i j).trans_eq (by simp))
      rw [norm_smul]
      gcongr
      refine norm_add_le_of_le (hψb x i).2 ((norm_mul _ _).trans_le ?_)
      exact mul_le_mul h5 (hψb x i).1 (abs_nonneg _) (by positivity)
    · simp
      ring
  · push_cast
    ring

end FurtherProofs.PropertyP
