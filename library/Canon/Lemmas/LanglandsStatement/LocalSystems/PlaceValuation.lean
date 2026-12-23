import Canon.Lemmas.ClassicalLanglands.CurveField.Lattice.Local
import Mathlib.RingTheory.Valuation.Basic

/-!
# The order at a place as an additive valuation

The order of `CurveField.ord` with the value `⊤` at zero, so that the lemmas about additive
valuations apply.
-/

open AlgebraicSet

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The order at a place with values in `WithTop ℤ`. -/
noncomputable def placeOrd (x : Place k K) : AddValuation K (WithTop ℤ) := by
  classical
  exact AddValuation.of (fun f => if f = 0 then ⊤ else (ord x f : WithTop ℤ)) (by simp)
    (by simp [ord_one])
    (fun f g => by
      rcases eq_or_ne f 0 with rfl | hf
      · simp
      rcases eq_or_ne g 0 with rfl | hg
      · simp
      rcases eq_or_ne (f + g) 0 with h | h
      · simp [h]
      rw [if_neg hf, if_neg hg, if_neg h, ← WithTop.coe_min, WithTop.coe_le_coe]
      exact le_ord_add x h)
    (fun f g => by
      rcases eq_or_ne f 0 with rfl | hf
      · simp
      rcases eq_or_ne g 0 with rfl | hg
      · simp
      rw [if_neg hf, if_neg hg, if_neg (mul_ne_zero hf hg), ord_mul x hf hg, WithTop.coe_add])

/-- On nonzero elements it is the order. -/
theorem placeOrd_apply (x : Place k K) {f : K} (hf : f ≠ 0) :
    placeOrd x f = (ord x f : WithTop ℤ) := by
  classical
  simp [placeOrd, AddValuation.of_apply, hf]

/-- A bound on the order is membership in the subspace of that order. -/
theorem le_placeOrd_iff (x : Place k K) (n : ℤ) (f : K) :
    (n : WithTop ℤ) ≤ placeOrd x f ↔ f ∈ ordGE x n := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [placeOrd_apply x hf, WithTop.coe_le_coe, mem_ordGE, or_iff_right hf]

/-- Nonnegative order is regularity. -/
theorem nonneg_placeOrd_iff (x : Place k K) (f : K) : 0 ≤ placeOrd x f ↔ f ∈ x.ring := by
  rw [← WithTop.coe_zero, le_placeOrd_iff, ordGE_zero, mem_regular]

/-- Every integer is the order of some element. -/
theorem exists_placeOrd_eq (x : Place k K) (n : ℤ) : ∃ f : K, placeOrd x f = n := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  exact ⟨π ^ n, by rw [placeOrd_apply x (zpow_ne_zero _ hπ0), ord_zpow, hπ, mul_one]⟩

end CurveField
