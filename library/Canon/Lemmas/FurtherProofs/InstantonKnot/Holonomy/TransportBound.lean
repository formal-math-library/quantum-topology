/-
The derivatives of transports along smooth families of paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SmoothTransport

/-!
# Bounds of transports

The derivatives of the transport along a smooth family of paths, in the time and in the parameters,
are bounded by powers of a bound of the derivatives of the paths.

## Main result

* `FurtherProofs.InstantonKnot.PathSpace.exists_norm_iteratedFDeriv_transport_le`.
-/

open scoped ContDiff Quaternion NNReal ENNReal unitInterval
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.PathSpace

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {b : ℝ × Y → ℍ[ℝ]}

/-- The derivatives of the paths in the unit time. -/
private theorem norm_iteratedFDeriv_smul_comp_le (hb : ContDiff ℝ ∞ b) {n i : ℕ} (hi : i ≤ n)
    {t : ℝ} {y : Y} {B : ℝ≥0} (hB : 1 ≤ B) (ht : |t| ≤ B) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ l ≤ n, ‖iteratedFDeriv ℝ l b (t * s, y)‖₊ ≤ B) :
    ‖iteratedFDeriv ℝ i (fun z : ℝ × Y => z.1 • b (z.1 * s, z.2)) (t, y)‖₊ ≤ 2 ^ i * B ^ 2 := by
  let L : ℝ × Y →L[ℝ] ℝ × Y := (s • ContinuousLinearMap.fst ℝ ℝ Y).prod (.snd ℝ ℝ Y)
  have hL (z : ℝ × Y) : L z = (z.1 * s, z.2) := Prod.ext (mul_comm s z.1) rfl
  have hL1 : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    refine max_le ((norm_smul_le s v.1).trans ?_) (norm_snd_le v)
    rw [Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (norm_fst_le v)
  have h1 (l : ℕ) : ‖iteratedFDeriv ℝ l (Prod.fst : ℝ × Y → ℝ) (t, y)‖₊ ≤ B := by
    cases l with
    | zero => exact norm_iteratedFDeriv_zero.trans_le ht
    | succ l =>
      refine (norm_iteratedFDeriv_fderiv.symm.trans_le ?_).trans hB
      rw [show fderiv ℝ (Prod.fst : ℝ × Y → ℝ) = fun _ => .fst ℝ ℝ Y from
        funext fun z => fderiv_fst]
      exact ((IsDerivBound.const (n := l) (X := ℝ × Y) (ContinuousLinearMap.fst ℝ ℝ Y)).nnnorm_le
        le_rfl (t, y)).trans (ContinuousLinearMap.norm_fst_le ℝ ℝ Y)
  have h2 (l : ℕ) (hl : l ≤ n) : ‖iteratedFDeriv ℝ l (fun z => b (L z)) (t, y)‖₊ ≤ B := by
    have h3 := L.iteratedFDeriv_comp_right hb (t, y) (i := l) (mod_cast le_top)
    refine (congrArg nnnorm h3).trans_le
      ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
    rw [hL]
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => hL1)).trans (h l hl)
  have h3 := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (f := (Prod.fst : ℝ × Y → ℝ))
    (g := fun z => b (L z)) contDiff_fst (hb.comp L.contDiff) (t, y) (n := i) (mod_cast le_top)
  simp only [hL] at h3 h2
  have h4 : ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ≥0) *
      ‖iteratedFDeriv ℝ l (Prod.fst : ℝ × Y → ℝ) (t, y)‖₊ *
        ‖iteratedFDeriv ℝ (i - l) (fun z : ℝ × Y => b (z.1 * s, z.2)) (t, y)‖₊ ≤
          2 ^ i * B ^ 2 := calc
    _ ≤ ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ≥0) * B ^ 2 := Finset.sum_le_sum fun l _ => by
      rw [mul_assoc, sq]
      exact mul_le_mul_right (mul_le_mul' (h1 l) (h2 _ ((Nat.sub_le i l).trans hi))) _
    _ = 2 ^ i * B ^ 2 := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose i
  refine h3.trans ((le_of_eq ?_).trans (NNReal.coe_le_coe.2 h4))
  push_cast
  rfl

/-- **The derivatives of the transport** along a smooth family of paths. -/
theorem exists_norm_iteratedFDeriv_transport_le (n : ℕ) : ∃ C : ℝ≥0, ∀ b : ℝ × Y → ℍ[ℝ],
    ContDiff ℝ ∞ b → (∀ z, (b z).re = 0) → ∀ (t : ℝ) (y : Y) (B : ℝ≥0), 1 ≤ B → |t| ≤ B →
      (∀ l ≤ n, ∀ s ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ l b (s * t, y)‖₊ ≤ B) →
        ‖iteratedFDeriv ℝ n (fun z : ℝ × Y => PropertyP.transport (fun s => b (s, z.2)) z.1)
          (t, y)‖₊ ≤ C * B ^ (2 * n) := by
  obtain ⟨C, hC⟩ := hasBoundedDerivs_transport n
  refine ⟨n.factorial * (‖(ContinuousMap.evalCLM ℝ (1 : I) : C(I, ℍ[ℝ]) →L[ℝ] ℍ[ℝ])‖₊ * C) * 2 ^ n,
    fun b hb h0 t y B hB ht h => ?_⟩
  have h1 := contDiff_smul_comp_mul hb
  have h2 (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n) : ‖iteratedFDeriv ℝ i (fun z : ℝ × Y =>
      ofFun fun s => z.1 • b (z.1 * s, z.2)) (t, y)‖ₑ ≤ ((2 * B ^ 2 : ℝ≥0) : ℝ≥0∞) ^ i := by
    refine (enorm_iteratedFDeriv_ofFun_le h1 i (t, y)).trans ((setLIntegral_mono measurable_const
      fun s hs => enorm_le_coe.2 (norm_iteratedFDeriv_smul_comp_le hb hi hB ht hs fun l hl => by
        rw [mul_comm]
        exact h l hl s hs)).trans ?_)
    rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one,
      ← ENNReal.coe_pow, ENNReal.coe_le_coe, mul_pow]
    exact mul_le_mul_right (le_self_pow (one_le_pow₀ hB) (Nat.one_le_iff_ne_zero.1 hi1)) _
  have h3 := (hC.clm (ContinuousMap.evalCLM ℝ (1 : I))).enorm_iteratedFDeriv_comp_le
    ((contDiff_ofFun h1).of_le (mod_cast le_top)) h2
  have h4 : (fun z : ℝ × Y => PropertyP.transport (fun s => b (s, z.2)) z.1) = fun z =>
      (ContinuousMap.evalCLM ℝ (1 : I) : C(I, ℍ[ℝ]) →L[ℝ] ℍ[ℝ])
        (transport (ofFun fun s => z.1 • b (z.1 * s, z.2))) :=
    funext (transport_eq_ofFun hb.continuous h0)
  rw [h4]
  refine ENNReal.coe_le_coe.1 (h3.trans_eq ?_)
  push_cast
  ring

end FurtherProofs.InstantonKnot.PathSpace
