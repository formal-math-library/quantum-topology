/-
The modified Macdonald functions of one box and of a column of two boxes.
-/
import Canon.AlgebraicGeometry.HilbertScheme.FixedPoints
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.SymmetricFunction.ModifiedMacdonald
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The classes of the fixed points of one box and of a column

A diagram with nothing below it in the dominance order has its Schur function as Macdonald
function.

## Main results

* `FurtherTheory.eq_of_isModifiedMacdonald_box`: the modified function of one box is `h₁`.
* `FurtherTheory.eq_of_isModifiedMacdonald_column`: that of a column of two boxes is `h₂ + t e₂`.
* `FurtherTheory.sum_eq_smul_of_card_eq_one`: the classes supported on one box.
-/

noncomputable section

namespace FurtherTheory

open MvPolynomial SymmetricFunction YoungDiagram

variable {K : Type*} [Field K] [CharZero K] {q t : K}

omit [CharZero K] in
/-- The Macdonald function of a diagram that dominates no other one is its Schur function. -/
theorem eq_schur_of_isMacdonaldFunction {μ : YoungDiagram} {P : MvPolynomial ℕ K}
    (hμ : ∀ ν, DominanceLE ν μ → ν = μ) (h : IsMacdonaldFunction q t μ P) : P = schur K μ := by
  obtain ⟨_, -, c, ⟨hc, hcs, -⟩, rfl, -⟩ := h
  have : c = Finsupp.single μ 1 := Finsupp.ext fun ν => by
    rcases eq_or_ne ν μ with rfl | hne
    · simp [hc]
    · rw [Finsupp.single_eq_of_ne hne]
      exact Finsupp.notMem_support_iff.1 fun hν => hne (hμ ν (hcs ν hν))
  rw [this, Finsupp.sum_single_index (by simp), one_smul]

/-- A diagram with one cell is the box. -/
theorem eq_box_of_card_eq_one {ν : YoungDiagram} (h : ν.cells.card = 1) :
    ν = ofRowLens [1] (by decide) := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h
  have h0 : ((0, 0) : ℕ × ℕ) ∈ ν := ν.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2)
    (by simp [← mem_cells, hc])
  rw [← mem_cells, hc, Finset.mem_singleton] at h0
  refine YoungDiagram.ext ?_
  rw [hc, ← h0]
  decide

/-- A diagram below the column of two boxes is that column. -/
theorem eq_column_of_dominanceLE {ν : YoungDiagram}
    (h : DominanceLE ν (ofRowLens [1, 1] (by decide))) : ν = ofRowLens [1, 1] (by decide) := by
  have hr : ν.rowLen 0 ≤ 1 := by simpa [TwoBoxes.column_values.2.1] using h.2 1
  have h2 : ∀ p ∈ ν.cells, p.2 = 0 := fun p hp => by
    have := (mem_iff_lt_rowLen.1 (ν.up_left_mem (Nat.zero_le p.1) le_rfl hp) : p.2 < ν.rowLen 0)
    omega
  have hcard : ν.cells.card = 2 := h.1.trans (by decide)
  have h1 : ∀ p ∈ ν.cells, p.1 ≤ 1 := fun p hp => by
    by_contra hgt
    have hsub : ({(0, 0), (1, 0), (2, 0)} : Finset (ℕ × ℕ)) ⊆ ν.cells := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact ν.up_left_mem (by omega) (Nat.zero_le _) hp
    have := Finset.card_le_card hsub
    simp [hcard] at this
  refine YoungDiagram.ext (Finset.eq_of_subset_of_card_le (fun p hp => ?_) h.1.ge)
  rw [show (ofRowLens [1, 1] (by decide)).cells = {(0, 0), (1, 0)} by decide]
  obtain ⟨i, j⟩ := p
  have := h1 _ hp
  have := h2 _ hp
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

omit [CharZero K] in
/-- The first power sum is `h₁`. -/
theorem powerSum_one_eq_X : powerSum K 1 = X 0 := by
  rw [powerSum]
  simp [complete]

/-- Scaling the power sums multiplies `h₁ = p₁` by the first scalar. -/
theorem powerSumScaling_X_zero (w : ℕ → K) : powerSumScaling w (X 0) = w 1 • X 0 := by
  simp [powerSumScaling, completeOfPowerSum, powerSum_one_eq_X]

/-- The modified Macdonald function of one box is `h₁`. -/
theorem eq_of_isModifiedMacdonald_box {H : MvPolynomial ℕ K}
    (h : IsModifiedMacdonald q t (ofRowLens [1] (by decide)) H) : H = X 0 := by
  obtain ⟨P, hP, rfl⟩ := h
  have h1 : 1 - t⁻¹ ≠ 0 := sub_ne_zero.2 fun e => hP.2.1 0 (by simpa using e.symm)
  have hl : (ofRowLens [1] (by decide)).colLen 0 = 1 ∧ (ofRowLens [1] (by decide)).rowLen 0 = 1 :=
    ⟨SmallDiagrams.colLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens],
      SmallDiagrams.rowLen_eq fun j => by rcases j with _ | j <;> simp [mem_ofRowLens]⟩
  have hc : (ofRowLens [1] (by decide)).cells = {(0, 0)} := by decide
  rw [eq_schur_of_isMacdonaldFunction
    (fun ν hν => eq_box_of_card_eq_one (hν.1.trans (by decide))) hP,
    SmallDiagrams.schur_row_eq_X K (n := 0) hl.1 hl.2, powerSumScaling_X_zero, smul_smul]
  simp [integralFormFactor, hc, hl, mul_inv_cancel₀ h1]

/-- The modified Macdonald function of a column of two boxes is `h₂ + t e₂`. -/
theorem eq_of_isModifiedMacdonald_column {H : MvPolynomial ℕ K} (ht : t ≠ 0)
    (h : IsModifiedMacdonald q t (ofRowLens [1, 1] (by decide)) H) :
    H = X 1 + t • (X 0 * X 0 - X 1) := by
  obtain ⟨P, hP, rfl⟩ := h
  have h1 : t - 1 ≠ 0 := sub_ne_zero.2 fun e => hP.2.1 0 (by simp [e])
  have h2 : t ^ 2 - 1 ≠ 0 := sub_ne_zero.2 fun e => hP.2.1 1 (by rw [inv_pow, e, inv_one])
  obtain ⟨hl, hr0, hr1, -⟩ := TwoBoxes.column_values
  have hc : (ofRowLens [1, 1] (by decide)).cells = {(0, 0), (1, 0)} := by decide
  have hF : t ^ (∑ b ∈ (ofRowLens [1, 1] (by decide)).cells, b.1) *
      integralFormFactor q t⁻¹ (ofRowLens [1, 1] (by decide)) =
        t * ((1 - t⁻¹ ^ 2) * (1 - t⁻¹)) := by
    simp [integralFormFactor, hc, hl, hr0, hr1]
  have p2 : powerSum K 2 = 2 * X 1 - X 0 ^ 2 := by
    rw [powerSum]
    simp [complete, powerSum_one_eq_X]
    ring
  rw [eq_schur_of_isMacdonaldFunction (fun ν => eq_column_of_dominanceLE) hP,
    TwoBoxes.schur_column, hF, map_sub, map_mul, powerSumScaling_X_zero]
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  refine MvPolynomial.funext fun x => ?_
  simp [powerSumScaling, completeOfPowerSum, powerSum_one_eq_X, p2, smul_eq_C_mul,
    Fin.sum_univ_succ, map_rat_smul, Rat.smul_def]
  field_simp
  ring

/-- A class supported on the fixed point of one box is a multiple of `h₁`, and its series is the
same multiple of `1 - a`. -/
theorem sum_eq_smul_of_card_eq_one {c : YoungDiagram →₀ K} {H : YoungDiagram → MvPolynomial ℕ K}
    {a : K} (hc : ∀ μ ∈ c.support, μ.cells.card = 1)
    (hH : ∀ μ ∈ c.support, IsModifiedMacdonald q t μ (H μ))
    (h : Polynomial.C a * (1 - Polynomial.X) = HilbertScheme.exteriorEulerSeries q t c) :
    (c.sum fun μ b => b • H μ) = a • X 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, c = Finsupp.single (ofRowLens [1] (by decide)) b :=
    ⟨_, Finsupp.eq_single_iff.2
      ⟨fun μ hμ => Finset.mem_singleton.2 (eq_box_of_card_eq_one (hc μ hμ)), rfl⟩⟩
  have e := congrArg (Polynomial.coeff · 0) h
  simp [HilbertScheme.exteriorEulerSeries,
    show (ofRowLens [1] (by decide)).cells = {(0, 0)} by decide] at e
  rw [Finsupp.sum_single_index (by simp), e]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul, zero_smul]
  · rw [eq_of_isModifiedMacdonald_box (hH _ (by simp [hb]))]

end FurtherTheory

end
