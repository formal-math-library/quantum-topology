/-
Phase functions grow at most linearly in square mean.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PhaseGradient

/-!
# Growth of phase functions

The gradient of a phase function grows at most linearly with the spinor in square mean, and its
spinor is bounded.

## Main result

* `FurtherProofs.MonopoleKnot.IsPhaseFunction.exists_norm_le`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.IsPhaseFunction

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {c : L → MonopoleFloer.Field Y → ℝ} {G : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {K : Set L}
include he

omit [T2Space Y] in
/-- The square mean of a continuous function as an integral of real numbers. -/
private theorem lintegral_enorm_sq {f : Y → ℝ} (hf : Continuous f) :
    ∫⁻ y, ‖f y‖ₑ ^ 2 ∂frameVolume e = ENNReal.ofReal (∫ y, f y ^ 2 ∂frameVolume e) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_frameVolume he (hf.fun_pow 2))
    (ae_of_all _ fun y => sq_nonneg _)]
  refine lintegral_congr fun y => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- The bounds for the two components of the gradient. -/
private theorem exists_integral_le (hc : IsPhaseFunction e c G) (hK : IsCompact K) :
    ∃ C : ℝ≥0, ∀ s ∈ K, ∀ x, IsSmoothField x → (∀ y, ‖(G s x).2 y‖ ≤ C) ∧
      ∀ k, ∫ y, (G s x).1 y k ^ 2 ∂frameVolume e ≤ C * (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e + 1) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  have hb {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : L → Y → V}
      (hv : IsSmoothFunctionFamily v) : ∃ M : ℝ≥0, ∀ s ∈ K, ∀ y, ‖v s y‖ ≤ M := by
    obtain ⟨M, hM⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn
      (ContMDiff.continuous hv).continuousOn
    exact ⟨M.toNNReal, fun s hs y => (hM (s, y) ⟨hs, mem_univ y⟩).trans (Real.le_coe_toNNReal M)⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (frameVolume e).real univ = m := ⟨⟨_, measureReal_nonneg⟩, rfl⟩
  have h0 {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
      (h : ∀ y, f y ≤ a * g y + b) :
      ∫ y, f y ∂frameVolume e ≤ a * ∫ y, g y ∂frameVolume e + b * m := by
    have hi := (integrable_frameVolume he hg).const_mul a
    refine (integral_mono (integrable_frameVolume he hf) (hi.add (integrable_const b))
      h).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add hi (integrable_const b), integral_const_mul, integral_const, hm, smul_eq_mul,
      mul_comm (m : ℝ)]
  have h1 (x : MonopoleFloer.Field Y) : 0 ≤ ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e :=
    integral_nonneg fun y => by positivity
  induction hc with
  | const _ => exact ⟨0, fun s _ x _ => by simp⟩
  | @form ν hν =>
    obtain ⟨M, hM⟩ := hb hν
    refine ⟨16 * M ^ 2 * m, fun s hs x hx => ⟨fun y => by simp; positivity, fun k => ?_⟩⟩
    have h2 : Continuous fun y => (4 * ν s y k) ^ 2 :=
      (continuous_const.mul ((continuous_apply k).comp (hν.contMDiff s).continuous)).pow 2
    have h3 := h0 h2 (continuous_const (y := (0 : ℝ))) (a := 0) (b := 16 * M ^ 2) fun y => by
      have h4 := (norm_le_pi_norm (ν s y) k).trans (hM s hs y)
      rw [Real.norm_eq_abs] at h4
      nlinarith [sq_abs (ν s y k), abs_nonneg (ν s y k), M.2]
    rw [zero_mul, zero_add] at h3
    refine h3.trans ?_
    push_cast
    exact le_mul_of_one_le_right (by positivity) (by linarith [h1 x])
  | @affine A B φ U β hA hB hAB hφ hU hβ =>
    obtain ⟨C₀, h₀⟩ := hφ.exists_abs_le
    obtain ⟨C₁, h₁⟩ := hφ.deriv.exists_abs_le
    obtain ⟨M, hM⟩ := hb hU
    obtain ⟨M', hM'⟩ := hb hβ
    choose C hC using fun k => (hB k).exists_lintegral_sq_le he
    refine ⟨C₀ * M + ∑ k, 16 * C k * (2 * C₁ ^ 2 * (M ^ 2 + M' ^ 2 * m)), fun s hs x hx =>
      ⟨fun y => ?_, fun k => ?_⟩⟩
    · rw [norm_smul]
      push_cast
      refine (mul_le_mul (h₀ _) (hM s hs y) (norm_nonneg _) C₀.2).trans
        (le_add_of_nonneg_right ?_)
      positivity
    · obtain ⟨h, hh⟩ : ∃ h : Y → ℝ, h = fun y => deriv φ (A x.1 y) * (⟪U s y, x.2 y⟫ + β s y) :=
        ⟨_, rfl⟩
      have hhs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ h := hh ▸
        (hφ.deriv.contDiff.contMDiff.comp (hA.contMDiff he hx.1)).mul
          (((hU.inner (isSmoothFunctionFamily_const hx.2)).add hβ).contMDiff s)
      have h2 : ∫ y, B k h y ^ 2 ∂frameVolume e ≤ C k * ∫ y, h y ^ 2 ∂frameVolume e := by
        have h3 := hC k h hhs
        rw [lintegral_enorm_sq he ((hB k).contMDiff he hhs).continuous,
          lintegral_enorm_sq he hhs.continuous, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (C k).coe_nonneg] at h3
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (C k).coe_nonneg
          (integral_nonneg fun y => sq_nonneg _))).1 h3
      have h3 := h0 (hhs.continuous.fun_pow 2) (hx.2.continuous.norm.fun_pow 2)
        (a := 2 * C₁ ^ 2 * M ^ 2) (b := 2 * C₁ ^ 2 * M' ^ 2) fun y => by
          have hsq {a b : ℝ} (hab : |a| ≤ b) : a ^ 2 ≤ b ^ 2 :=
            sq_abs a ▸ pow_le_pow_left₀ (abs_nonneg a) hab 2
          have h3 := hsq (h₁ (A x.1 y))
          have h4 := hsq ((abs_real_inner_le_norm (U s y) (x.2 y)).trans
            (mul_le_mul_of_nonneg_right (hM s hs y) (norm_nonneg _)))
          have h5 := hsq (hM' s hs y)
          calc h y ^ 2 = deriv φ (A x.1 y) ^ 2 * (⟪U s y, x.2 y⟫ + β s y) ^ 2 := by rw [hh, mul_pow]
            _ ≤ C₁ ^ 2 * (2 * ((M * ‖x.2 y‖) ^ 2 + M' ^ 2)) := by
              gcongr
              exact (_root_.add_sq_le (a := ⟪U s y, x.2 y⟫) (b := β s y)).trans (by gcongr)
            _ = _ := by ring
      have h4 : ∫ y, (4 * B k h y) ^ 2 ∂frameVolume e = 16 * ∫ y, B k h y ^ 2 ∂frameVolume e := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => by ring)
      have h5 : (16 * C k * (2 * C₁ ^ 2 * (M ^ 2 + M' ^ 2 * m)) : ℝ) ≤
          (C₀ * M + ∑ k, 16 * C k * (2 * C₁ ^ 2 * (M ^ 2 + M' ^ 2 * m)) : ℝ≥0) := by
        have h6 := (Finset.single_le_sum (f := fun k => 16 * C k * (2 * C₁ ^ 2 * (M ^ 2 +
          M' ^ 2 * m))) (fun _ _ => zero_le) (Finset.mem_univ k)).trans
            (le_add_of_nonneg_left (zero_le (a := C₀ * M)))
        exact_mod_cast h6
      simp only [← hh, h4]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 (by linarith [h1 x]))
      have h6 := h2.trans (mul_le_mul_of_nonneg_left h3 (C k).coe_nonneg)
      have h7 : 0 ≤ (C k : ℝ) * (C₁ ^ 2 * (M' ^ 2 * m)) * ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e :=
        mul_nonneg (by positivity) (h1 x)
      have h8 : 0 ≤ (C k : ℝ) * (C₁ ^ 2 * M ^ 2) := by positivity
      linarith
  | @add _ _ G G' hc hc' ihc ihc' =>
    obtain ⟨C, h⟩ := ihc
    obtain ⟨C', h'⟩ := ihc'
    refine ⟨2 * (C + C'), fun s hs x hx => ⟨fun y => ?_, fun k => ?_⟩⟩
    · refine (norm_add_le _ _).trans
        ((add_le_add ((h s hs x hx).1 y) ((h' s hs x hx).1 y)).trans ?_)
      push_cast
      linarith [C.coe_nonneg, C'.coe_nonneg]
    · have hi {H : L → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {d}
          (hd : IsPhaseFunction e d H) : Integrable (fun y => (H s x).1 y k ^ 2) (frameVolume e) :=
        integrable_frameVolume he
          (((continuous_apply k).comp (hd.isSmoothField he s hx).1.continuous).fun_pow 2)
      have h2 := integral_mono (hi (hc.add hc')) (((hi hc).add (hi hc')).const_mul 2) fun y =>
        _root_.add_sq_le
      rw [integral_const_mul, integral_add' (hi hc) (hi hc')] at h2
      push_cast
      linarith [(h s hs x hx).2 k, (h' s hs x hx).2 k]
  | congr _ h ih =>
    obtain ⟨C, hC⟩ := ih
    exact ⟨C, fun s hs x hx => by rw [(h s x hx).2]; exact hC s hs x hx⟩

/-- **The gradients of phase functions grow at most linearly**, and their spinors are bounded. -/
theorem exists_norm_le (hc : IsPhaseFunction e c G) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ s ∈ K, ∀ x, IsSmoothField x →
      fieldNorm e 0 (G s x) ≤ C * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e) + 1) ∧
        ∀ y, ‖(G s x).2 y‖ ≤ C := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC⟩ := exists_integral_le he hc hK
  have hm : 0 ≤ (frameVolume e).real univ := measureReal_nonneg
  refine ⟨√(C ^ 2 * (frameVolume e).real univ + 3 * C) + C, fun s hs x hx => ⟨?_, fun y =>
    ((hC s hs x hx).1 y).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩⟩
  have hG := hc.isSmoothField he s hx
  have hS : 0 ≤ ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e := integral_nonneg fun y => by positivity
  have h1 : fieldNorm e 0 (G s x) ^ 2 ≤ (C ^ 2 * (frameVolume e).real univ + 3 * C) *
      (∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e + 1) := by
    have h2 := integrable_frameVolume he (hG.2.continuous.norm.fun_pow 2)
    have h3 (k : Fin 3) : Integrable (fun y => (G s x).1 y k ^ 2) (frameVolume e) :=
      integrable_frameVolume he (((continuous_apply k).comp hG.1.continuous).fun_pow 2)
    have h4 : ∫ y, ‖(G s x).2 y‖ ^ 2 ∂frameVolume e ≤ C ^ 2 * (frameVolume e).real univ := by
      refine (integral_mono h2 (integrable_const _) fun y =>
        pow_le_pow_left₀ (norm_nonneg _) ((hC s hs x hx).1 y) 2).trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_comm]
    rw [fieldNorm_zero_sq]
    refine (integral_add h2 (integrable_finsetSum _ fun k _ => h3 k)).trans_le ?_
    rw [integral_finsetSum _ fun k _ => h3 k, Fin.sum_univ_three]
    have h5 (k : Fin 3) := (hC s hs x hx).2 k
    have h6 : 0 ≤ (C : ℝ) ^ 2 * (frameVolume e).real univ * ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e := by
      positivity
    linarith [h5 0, h5 1, h5 2]
  have h2 {S : ℝ} (hS : 0 ≤ S) : √(S + 1) ≤ √S + 1 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt hS, Real.sqrt_nonneg S]⟩
  refine (Real.le_sqrt_of_sq_le h1).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  exact mul_le_mul (le_add_of_nonneg_right C.coe_nonneg) (h2 hS) (Real.sqrt_nonneg _)
    (by positivity)

end FurtherProofs.MonopoleKnot.IsPhaseFunction
