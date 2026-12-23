/-
Functions of the time which decay exponentially.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Exponential decay

Extended non-negative functions of the time which are at most a multiple of `exp (-δ s)` at late
times.

## Main definition

* `FurtherProofs.InstantonKnot.ExpDecays`.
-/

open scoped ENNReal NNReal Topology
open Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- At late times the function is at most a multiple of `exp (-δ s)`. -/
def ExpDecays (δ : ℝ) (g : ℝ → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ᶠ s in atTop, g s ≤ C * ENNReal.ofReal (Real.exp (-δ * s))

variable {δ : ℝ} {f g : ℝ → ℝ≥0∞}

/-- A function decays with the exponent zero if it is bounded at late times. -/
theorem expDecays_zero_iff : ExpDecays 0 g ↔ ∃ C : ℝ≥0, ∀ᶠ s in atTop, g s ≤ C := by
  simp [ExpDecays]

namespace ExpDecays

theorem mono (hg : ExpDecays δ g) (h : ∀ᶠ s in atTop, f s ≤ g s) : ExpDecays δ f := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, (h.and hC).mono fun s hs => hs.1.trans hs.2⟩

theorem add (hf : ExpDecays δ f) (hg : ExpDecays δ g) : ExpDecays δ fun s => f s + g s := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, (hC.and hD).mono fun s hs => ?_⟩
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add hs.1 hs.2

theorem const_mul (hg : ExpDecays δ g) (c : ℝ≥0) : ExpDecays δ fun s => c * g s := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨c * C, hC.mono fun s hs => ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul' le_rfl hs

/-- Exponential decay does not depend on a shift of the time. -/
theorem comp_add (hg : ExpDecays δ g) (c : ℝ) : ExpDecays δ fun s => g (s + c) := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨C * (Real.exp (-δ * c)).toNNReal, ((tendsto_atTop_add_const_right _ c
    tendsto_id).eventually hC).mono fun s hs => hs.trans_eq ?_⟩
  rw [id, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.coe_mul, mul_assoc,
    mul_comm (ENNReal.ofReal _)]
  rfl

/-- Exponential decay in terms of norms. -/
theorem exists_norm_le (hg : ExpDecays δ g) {ι V : Type*} [NormedAddCommGroup V] {z : ℝ → ι → V}
    (h : ∀ᶠ s in atTop, ∀ i, ‖z s i‖ₑ ≤ g s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, ∀ i, ‖z s i‖ ≤ C * Real.exp (-δ * s) := by
  obtain ⟨C, hC⟩ := hg
  refine ⟨C, C.coe_nonneg, (h.and hC).mono fun s hs i => ?_⟩
  have h1 := (hs.1 i).trans hs.2
  rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1

end ExpDecays

/-- Multiples of an exponential function tend to zero. -/
theorem tendsto_mul_exp {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    Tendsto (fun s => C * Real.exp (-δ * s)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C

end FurtherProofs.InstantonKnot
