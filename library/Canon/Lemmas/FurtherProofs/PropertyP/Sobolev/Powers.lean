/-
The inequality of Sobolev in dimension four for higher exponents.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Compact
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Kato
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Higher exponents in dimension four

In dimension four a function with derivatives in `L²` lies in `L⁴`, and one with derivatives in `L⁴`
lies in all Lebesgue spaces of finite exponent: apply the inequality of Sobolev to its powers.  By
the inequality of Kato the derivatives may be replaced by any functions which bound the change of
the length.

## Main definition

* `FurtherProofs.PropertyP.jetNorm e p w`: the norm of a function and of its derivatives in `Lᵖ`.

## Main results

* `FurtherProofs.PropertyP.IsSobolevPiece.eLpNorm_four_le_of_sq`,
  `FurtherProofs.PropertyP.IsSobolevPiece.eLpNorm_four_le_jetNorm`: from `L²` to `L⁴`.
* `FurtherProofs.PropertyP.IsSobolevPiece.exists_eLpNorm_le_of_sq`,
  `FurtherProofs.PropertyP.IsSobolevPiece.exists_eLpNorm_le_jetNorm`: from `L⁴` to higher
  exponents.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The norm of the power of a function. -/
private theorem eLpNorm_pow {X : Type*} [MeasurableSpace X] (w : X → ℝ) (μ : Measure X) (n : ℕ)
    [NeZero n] : eLpNorm (fun x => w x ^ n) 4 μ = eLpNorm w (4 * n : ℕ) μ ^ n := by
  have h1 : eLpNorm (fun x => w x ^ n) 4 μ ^ 4 = ∫⁻ x, ‖w x ^ n‖ₑ ^ 4 ∂μ :=
    eLpNorm_pow_eq_lintegral _ _ 4
  refine (ENNReal.pow_right_strictMono four_ne_zero).injective (h1.trans ?_)
  rw [← pow_mul, mul_comm n 4, eLpNorm_pow_eq_lintegral w μ (4 * n)]
  refine lintegral_congr fun x => ?_
  rw [enorm_pow, ← pow_mul, mul_comm n 4]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- The derivative of the power of a function. -/
private theorem frameDeriv_pow {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (n : ℕ) (i : ι) (x : M) :
    frameDeriv e i (fun x => w x ^ (n + 1)) x = (n + 1) * (w x ^ n * frameDeriv e i w x) := by
  have h : HasDerivAt (fun t : ℝ => t ^ (n + 1)) ((n + 1 : ℕ) * w x ^ n) (w x) :=
    hasDerivAt_pow (n + 1) (w x)
  show mfderiv I 𝓘(ℝ) ((fun t : ℝ => t ^ (n + 1)) ∘ w) x (e i x) = _
  rw [mfderiv_comp x h.differentiableAt.mdifferentiableAt (hw.mdifferentiable (by simp) x),
    mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  show frameDeriv e i w x • ((n + 1 : ℕ) * w x ^ n) = _
  rw [smul_eq_mul]
  push_cast
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] {S : Set M} {C : ℝ≥0}

/-- The norm of a function and of its derivatives along a frame. -/
def jetNorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : ι → (x : M) → TangentSpace I x) (p : ℝ≥0∞) (w : M → V) : ℝ≥0∞ :=
  eLpNorm w p (frameVolume e) + ∑ i, eLpNorm (frameDeriv e i w) p (frameVolume e)

/-- Bounds for real functions hold for the lengths of vector valued functions. -/
private theorem eLpNorm_le_of_real {p q D : ℝ≥0∞} (h : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      HasCompactSupport f → tsupport f ⊆ S → eLpNorm f q (frameVolume e) ≤ D * jetNorm e p f)
    {V : Type*} [NormedAddCommGroup V] {w : M → V} {g : ι → M → ℝ}
    (hw : ContMDiff I 𝓘(ℝ) ∞ fun x => ‖w x‖ ^ 2) (hc : HasCompactSupport w) (hs : tsupport w ⊆ S)
    (hg : ∀ i x, |frameDeriv e i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x|) :
    eLpNorm w q (frameVolume e) ≤
      D * (eLpNorm w p (frameVolume e) + ∑ i, eLpNorm (g i) p (frameVolume e)) := by
  obtain ⟨f, hf, hfw, hfg, hlim⟩ := exists_seq_tendsto_norm_of_sq hw hg
  have hf0 (n : ℕ) : Function.support (f n) ⊆ Function.support w := fun x hx hx0 =>
    hx (abs_nonpos_iff.1 ((hfw n x).trans_eq (by rw [hx0, norm_zero])))
  rw [← eLpNorm_norm w]
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hf n).continuous.aestronglyMeasurable) _
    (ae_of_all _ hlim)).trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
  obtain ⟨n, hn⟩ := hb.exists
  refine hn.trans ((h (f n) (hf n) (hc.mono (hf0 n)) ((closure_mono (hf0 n)).trans hs)).trans ?_)
  unfold jetNorm
  gcongr with i
  · exact eLpNorm_mono fun x => hfw n x
  · exact eLpNorm_mono fun x => hfg n i x

namespace IsSobolevPiece

/-- From `L²` to `L⁴`, for real functions. -/
private theorem eLpNorm_four_le_real (h : IsSobolevPiece I e S C) (he : IsMeasurableFrame I e)
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ S) :
    eLpNorm w 4 (frameVolume e) ≤ (C + 1) * jetNorm e 2 w := by
  have h1 : frameEnergy e w ≤ jetNorm e 2 w ^ 2 := by
    rw [frameEnergy, lintegral_add_left (hw.continuous.enorm.measurable.pow_const 2),
      lintegral_finsetSum _ fun i _ => (he i w hw).enorm.pow_const 2]
    simp only [← eLpNorm_pow_eq_lintegral]
    refine (add_le_add le_rfl (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le)).trans ?_
    rw [jetNorm, add_sq]
    exact add_le_add le_self_add le_rfl
  have h5 : eLpNorm w 4 (frameVolume e) ^ 4 ≤ ((C + 1) * jetNorm e 2 w) ^ 4 :=
    calc eLpNorm w 4 (frameVolume e) ^ 4
        = ∫⁻ x, ‖w x‖ₑ ^ 4 ∂frameVolume e := eLpNorm_pow_eq_lintegral w _ 4
      _ ≤ C * (jetNorm e 2 w ^ 2) ^ 2 := (h w hw hc hs).trans (by gcongr)
      _ ≤ (C + 1) ^ 4 * jetNorm e 2 w ^ 4 := by
          rw [← pow_mul]
          gcongr
          exact le_self_add.trans (le_self_pow₀ le_add_self four_ne_zero)
      _ = _ := (mul_pow _ _ _).symm
  exact (ENNReal.pow_le_pow_left_iff four_ne_zero).1 h5

/-- From `L⁴` to higher exponents, for real functions. -/
private theorem exists_eLpNorm_le_real (h : IsSobolevPiece I e S C)
    (he : IsMeasurableFrame I e) (n : ℕ) : ∃ D : ℝ≥0, ∀ w : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ w → HasCompactSupport w → tsupport w ⊆ S →
        eLpNorm w (4 * (n + 1) : ℕ) (frameVolume e) ≤ D * jetNorm e 4 w := by
  induction n with
  | zero => exact ⟨1, fun w _ _ _ => by simp [jetNorm]⟩
  | succ n ih =>
    obtain ⟨D, hD⟩ := ih
    set K : ℝ≥0 := (C + 1) * (n + 2) * D ^ (n + 1)
    refine ⟨1 + K, fun w hw hc hs => ?_⟩
    have h0 : Function.support (fun x => w x ^ (n + 2)) ⊆ Function.support w := fun x hx hx0 =>
      hx (by simp [hx0])
    have h1 := hD w hw hc hs
    have h2 : eLpNorm (fun x => w x ^ (n + 2)) 4 (frameVolume e) ≤
        (C + 1) * jetNorm e 2 fun x => w x ^ (n + 2) :=
      h.eLpNorm_four_le_real he (hw.pow _) (hc.mono h0) ((closure_mono h0).trans hs)
    have h3 {u : M → ℝ} (hu : Measurable u) :
        eLpNorm (fun x => w x ^ (n + 1) * u x) 2 (frameVolume e) ≤
          (D * jetNorm e 4 w) ^ (n + 1) * eLpNorm u 4 (frameVolume e) := by
      have h4 := eLpNorm_mul_le_two (μ := frameVolume e)
        ((hw.continuous.pow (n + 1)).enorm.measurable.aemeasurable) hu.enorm.aemeasurable
      simp only [← enorm_mul, Pi.pow_apply] at h4
      rw [eLpNorm_enorm, eLpNorm_enorm, eLpNorm_enorm, eLpNorm_pow] at h4
      refine h4.trans ?_
      gcongr
    have h5 : jetNorm e 2 (fun x => w x ^ (n + 2)) ≤
        (n + 2) * ((D * jetNorm e 4 w) ^ (n + 1) * jetNorm e 4 w) := by
      have h6 : eLpNorm (fun x => w x ^ (n + 2)) 2 (frameVolume e) ≤
          (n + 2) * ((D * jetNorm e 4 w) ^ (n + 1) * eLpNorm w 4 (frameVolume e)) := by
        simp only [pow_succ (w _) (n + 1)]
        exact (h3 hw.continuous.measurable).trans
          (le_mul_of_one_le_left zero_le (by norm_cast; omega))
      have h7 (i : ι) : eLpNorm (frameDeriv e i fun x => w x ^ (n + 2)) 2 (frameVolume e) ≤
          (n + 2) * ((D * jetNorm e 4 w) ^ (n + 1) *
            eLpNorm (frameDeriv e i w) 4 (frameVolume e)) := by
        have h8 : (frameDeriv e i fun x => w x ^ (n + 2)) =
            ((n : ℝ) + 2) • fun x => w x ^ (n + 1) * frameDeriv e i w x := funext fun x => by
          rw [frameDeriv_pow hw (n + 1), Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
        rw [h8, eLpNorm_const_smul]
        gcongr
        · rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_add (by positivity) zero_le_two]
          simp
        · exact h3 (he i w hw)
      refine (add_le_add h6 (Finset.sum_le_sum fun i _ => h7 i)).trans_eq ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← mul_add]
      rfl
    have h6 : eLpNorm w (4 * (n + 1 + 1) : ℕ) (frameVolume e) ^ (n + 2) ≤
        ((1 + K : ℝ≥0) * jetNorm e 4 w) ^ (n + 2) := by
      rw [← eLpNorm_pow]
      calc eLpNorm (fun x => w x ^ (n + 2)) 4 (frameVolume e)
          ≤ (C + 1) * ((n + 2) * ((D * jetNorm e 4 w) ^ (n + 1) * jetNorm e 4 w)) :=
            h2.trans (by gcongr)
        _ = K * jetNorm e 4 w ^ (n + 2) := by
            simp only [K]
            push_cast
            ring
        _ ≤ (1 + K) ^ (n + 2) * jetNorm e 4 w ^ (n + 2) := by
            gcongr
            exact le_add_self.trans (le_self_pow₀ le_self_add (by omega))
        _ = _ := by rw [mul_pow, ENNReal.coe_add, ENNReal.coe_one]
    exact (ENNReal.pow_le_pow_left_iff (by omega)).1 h6

section Square

variable {V : Type*} [NormedAddCommGroup V]

/-- **From `L²` to `L⁴`**, for functions whose length changes at most as fast as `g`. -/
theorem eLpNorm_four_le_of_sq (h : IsSobolevPiece I e S C) (he : IsMeasurableFrame I e)
    {w : M → V} {g : ι → M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ fun x => ‖w x‖ ^ 2)
    (hc : HasCompactSupport w) (hs : tsupport w ⊆ S)
    (hg : ∀ i x, |frameDeriv e i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x|) :
    eLpNorm w 4 (frameVolume e) ≤
      (C + 1) * (eLpNorm w 2 (frameVolume e) + ∑ i, eLpNorm (g i) 2 (frameVolume e)) :=
  eLpNorm_le_of_real (fun _ => h.eLpNorm_four_le_real he) hw hc hs hg

/-- **From `L⁴` to higher exponents**, for functions whose length changes at most as fast as `g`. -/
theorem exists_eLpNorm_le_of_sq (h : IsSobolevPiece I e S C) (he : IsMeasurableFrame I e) (n : ℕ) :
    ∃ D : ℝ≥0, ∀ (w : M → V) (g : ι → M → ℝ), ContMDiff I 𝓘(ℝ) ∞ (fun x => ‖w x‖ ^ 2) →
      HasCompactSupport w → tsupport w ⊆ S →
      (∀ i x, |frameDeriv e i (fun y => ‖w y‖ ^ 2) x| ≤ 2 * ‖w x‖ * |g i x|) →
        eLpNorm w (4 * (n + 1) : ℕ) (frameVolume e) ≤
          D * (eLpNorm w 4 (frameVolume e) + ∑ i, eLpNorm (g i) 4 (frameVolume e)) := by
  obtain ⟨D, hD⟩ := h.exists_eLpNorm_le_real he n
  exact ⟨D, fun _ _ => eLpNorm_le_of_real hD⟩

end Square

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
private theorem abs_frameDeriv_norm_sq_le' {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (i : ι)
    (x : M) : |frameDeriv e i (fun y => ‖w y‖ ^ 2) x| ≤
      2 * ‖w x‖ * |(fun (i : ι) (x : M) => ‖frameDeriv e i w x‖) i x| :=
  abs_frameDeriv_norm_sq_le (g := fun i x => ‖frameDeriv e i w x‖) hw (fun i x => by
    rw [abs_norm]
    exact abs_real_inner_le_norm _ _) i x

/-- **From `L²` to `L⁴`.** -/
theorem eLpNorm_four_le_jetNorm (h : IsSobolevPiece I e S C) (he : IsLocalFrameOn I E ∞ e univ)
    {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (hc : HasCompactSupport w) (hs : tsupport w ⊆ S) :
    eLpNorm w 4 (frameVolume e) ≤ (C + 1) * jetNorm e 2 w := by
  have h1 := h.eLpNorm_four_le_of_sq (isMeasurableFrame he)
    ((contDiff_norm_sq ℝ).contMDiff.comp hw) hc hs (abs_frameDeriv_norm_sq_le' hw)
  simpa only [jetNorm, eLpNorm_norm] using h1

/-- **From `L⁴` to higher exponents.** -/
theorem exists_eLpNorm_le_jetNorm (h : IsSobolevPiece I e S C)
    (he : IsLocalFrameOn I E ∞ e univ) (n : ℕ) : ∃ D : ℝ≥0, ∀ w : M → V,
      ContMDiff I 𝓘(ℝ, V) ∞ w → HasCompactSupport w → tsupport w ⊆ S →
        eLpNorm w (4 * (n + 1) : ℕ) (frameVolume e) ≤ D * jetNorm e 4 w := by
  obtain ⟨D, hD⟩ := h.exists_eLpNorm_le_of_sq (V := V) (isMeasurableFrame he) n
  refine ⟨D, fun w hw hc hs => ?_⟩
  have h1 := hD w _ ((contDiff_norm_sq ℝ).contMDiff.comp hw) hc hs (abs_frameDeriv_norm_sq_le' hw)
  simpa only [jetNorm, eLpNorm_norm] using h1

end IsSobolevPiece

end FurtherProofs.PropertyP
