/-
The inequality of Sobolev for vector valued functions and covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece

/-!
# The inequality of Sobolev and Kato

The length of a vector valued function changes at most as fast as the function, and no faster than
its covariant derivative for any connection which preserves lengths.  So the inequality of Sobolev
for real functions gives it for vector valued functions and covariant derivatives, with the same
constant.  Only the square of the length has to be smooth, so the same holds for sections of
bundles, which are functions that need not be continuous.

## Main results

* `FurtherProofs.PropertyP.exists_seq_tendsto_norm_of_sq`: smooth approximations of the length.
* `FurtherProofs.PropertyP.IsSobolevPiece.lintegral_pow_four_le_of_sq`: the inequality.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth approximation of the root. -/
private def smoothRoot (ε s : ℝ) : ℝ := √(s + ε ^ 2) - ε

private theorem abs_smoothRoot_sq_le {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 ≤ r) :
    |smoothRoot ε (r ^ 2)| ≤ r := by
  have h1 : ε ≤ √(r ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg r])
  have h2 : √(r ^ 2 + ε ^ 2) ≤ r + ε := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  rw [smoothRoot, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith

private theorem tendsto_smoothRoot {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => smoothRoot (1 / (n + 1)) (r ^ 2)) atTop (𝓝 r) := by
  have h1 : Continuous fun ε : ℝ => √(r ^ 2 + ε ^ 2) - ε := by fun_prop
  have h2 := (h1.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h3 : √(r ^ 2 + 0 ^ 2) - 0 = r := by simp [Real.sqrt_sq hr]
  rwa [h3] at h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

section Square

variable {V : Type*} [NormedAddCommGroup V] {w : M → V} {g : ι → M → ℝ}

/-- **The inequality of Kato**: the length of a function with smooth square of the length is a limit
of smooth functions which change at most as fast as the length. -/
theorem exists_seq_tendsto_norm_of_sq (hw : ContMDiff I 𝓘(ℝ) ∞ fun x => ‖w x‖ ^ 2)
    (hg : ∀ i x, |frameDeriv e i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x|) :
    ∃ f : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (f n)) ∧ (∀ n x, |f n x| ≤ ‖w x‖) ∧
      (∀ n i x, |frameDeriv e i (f n) x| ≤ |g i x|) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 ‖w x‖) := by
  have hε (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
  have hpos (n : ℕ) (x : M) : 0 < ‖w x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 := by positivity
  have hd (n : ℕ) (x : M) : HasDerivAt (smoothRoot (1 / (n + 1)))
      (1 / (2 * √(‖w x‖ ^ 2 + (1 / (n + 1)) ^ 2))) (‖w x‖ ^ 2) :=
    (((hasDerivAt_id (‖w x‖ ^ 2)).add_const _).sqrt (hpos n x).ne').sub_const _
  refine ⟨fun n x => smoothRoot (1 / (n + 1)) (‖w x‖ ^ 2), fun n x => ?_,
    fun n x => abs_smoothRoot_sq_le (hε n) (norm_nonneg _), fun n i x => ?_,
    fun x => tendsto_smoothRoot (norm_nonneg _)⟩
  · have h1 : ContDiffAt ℝ ∞ (smoothRoot (1 / (n + 1))) (‖w x‖ ^ 2) :=
      ((contDiffAt_id.add contDiffAt_const).sqrt (hpos n x).ne').sub contDiffAt_const
    exact h1.comp_contMDiffAt (f := fun y => ‖w y‖ ^ 2) (hw x)
  · have h2 : frameDeriv e i (fun x => smoothRoot (1 / (n + 1)) (‖w x‖ ^ 2)) x =
        1 / (2 * √(‖w x‖ ^ 2 + (1 / (n + 1)) ^ 2)) * frameDeriv e i (fun y => ‖w y‖ ^ 2) x := by
      have h3 := (hasMFDerivAt_iff_hasFDerivAt.2 (hd n x).hasFDerivAt).comp x
        (hw.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
      refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h3.mfderiv).trans ?_
      exact mul_comm _ _
    have h4 : 0 < √(‖w x‖ ^ 2 + (1 / (n + 1)) ^ 2) := Real.sqrt_pos.2 (hpos n x)
    have h5 : ‖w x‖ ≤ √(‖w x‖ ^ 2 + (1 / (n + 1)) ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (1 / ((n : ℝ) + 1))])
    rw [h2, abs_mul, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ (by positivity)]
    exact (hg i x).trans (by gcongr)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]

/-- **The inequality of Sobolev and Kato**: for a vector valued function the derivatives may be
replaced by any functions which bound the change of its length. -/
theorem IsSobolevPiece.lintegral_pow_four_le_of_sq {S : Set M} {C : ℝ≥0}
    (h : IsSobolevPiece I e S C) (hw : ContMDiff I 𝓘(ℝ) ∞ fun x => ‖w x‖ ^ 2)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ S)
    (hg : ∀ i x, |frameDeriv e i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x|) :
    ∫⁻ x, ‖w x‖ₑ ^ 4 ∂frameVolume e ≤
      C * (∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖g i x‖ₑ ^ 2) ∂frameVolume e) ^ 2 := by
  obtain ⟨f, hf, hfw, hfg, hlim⟩ := exists_seq_tendsto_norm_of_sq hw hg
  have hf0 (n : ℕ) : Function.support (f n) ⊆ Function.support w := fun x hx hx0 =>
    hx (abs_nonpos_iff.1 ((hfw n x).trans_eq (by rw [hx0, norm_zero])))
  have hb (n : ℕ) : ∫⁻ x, ‖f n x‖ₑ ^ 4 ∂frameVolume e ≤
      C * (∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖g i x‖ₑ ^ 2) ∂frameVolume e) ^ 2 := by
    refine (h (f n) (hf n) (hc.mono (hf0 n)) ((closure_mono (hf0 n)).trans hs)).trans ?_
    unfold frameEnergy
    gcongr with x i
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hfw n x)
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hfg n i x)
  calc ∫⁻ x, ‖w x‖ₑ ^ 4 ∂frameVolume e
      = ∫⁻ x, liminf (fun n => ‖f n x‖ₑ ^ 4) atTop ∂frameVolume e := by
        refine lintegral_congr fun x => (Tendsto.liminf_eq ?_).symm
        have h1 := ENNReal.Tendsto.pow (n := 4) (hlim x).enorm
        rwa [enorm_norm] at h1
    _ ≤ liminf (fun n => ∫⁻ x, ‖f n x‖ₑ ^ 4 ∂frameVolume e) atTop :=
        lintegral_liminf_le fun n => (hf n).continuous.measurable.enorm.pow_const 4
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb' => by
        obtain ⟨n, hn⟩ := hb'.exists
        exact hn.trans (hb n)

end Square

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {w : M → V} {g : ι → M → ℝ}

/-- The change of the square of the length. -/
theorem abs_frameDeriv_norm_sq_le (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (hg : ∀ i x, |⟪w x, frameDeriv e i w x⟫| ≤ ‖w x‖ * |g i x|) (i : ι) (x : M) :
    |frameDeriv e i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x| := by
  have h : frameDeriv e i (fun y => ‖w y‖ ^ 2) x = 2 * ⟪w x, frameDeriv e i w x⟫ := by
    have h1 := (hasMFDerivAt_iff_hasFDerivAt.2 (hasStrictFDerivAt_norm_sq (w x)).hasFDerivAt).comp x
      (hw.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1.mfderiv).trans ?_
    show (2 • innerSL ℝ (w x)) (frameDeriv e i w x) = _
    simp [two_mul]
  rw [h, abs_mul, abs_of_pos two_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg i x) two_pos.le

/-- **The inequality of Kato** for smooth functions. -/
theorem exists_seq_tendsto_norm (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (hg : ∀ i x, |⟪w x, frameDeriv e i w x⟫| ≤ ‖w x‖ * |g i x|) :
    ∃ f : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (f n)) ∧ (∀ n x, |f n x| ≤ ‖w x‖) ∧
      (∀ n i x, |frameDeriv e i (f n) x| ≤ |g i x|) ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 ‖w x‖) :=
  exists_seq_tendsto_norm_of_sq ((contDiff_norm_sq ℝ).contMDiff.comp hw)
    (abs_frameDeriv_norm_sq_le hw hg)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι]

/-- **The inequality of Sobolev and Kato** for smooth functions. -/
theorem IsSobolevPiece.lintegral_pow_four_le {S : Set M} {C : ℝ≥0} (h : IsSobolevPiece I e S C)
    (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ S)
    (hg : ∀ i x, |⟪w x, frameDeriv e i w x⟫| ≤ ‖w x‖ * |g i x|) :
    ∫⁻ x, ‖w x‖ₑ ^ 4 ∂frameVolume e ≤
      C * (∫⁻ x, (‖w x‖ₑ ^ 2 + ∑ i, ‖g i x‖ₑ ^ 2) ∂frameVolume e) ^ 2 :=
  h.lintegral_pow_four_le_of_sq ((contDiff_norm_sq ℝ).contMDiff.comp hw) hc hs
    (abs_frameDeriv_norm_sq_le hw hg)

end FurtherProofs.PropertyP
