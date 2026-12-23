/-
The roots of G(3) and F(4) in the proofs and the official ones.
-/
import Canon.Lemmas.LieSuper.Kac.ExceptionalRoots
import Canon.Published2.ExceptionalRoots
import Mathlib.Tactic.Module

/-!
# The roots of `G(3)` and `F(4)` in the proofs

The proofs write the roots of the exceptional Lie superalgebras `G(3)` and `F(4)` by lists of
integer coefficients.  The vectors with these coefficients are the official roots.  For `G(3)` the
three vectors `x`, `-y` and `y - x` are any three vectors with sum zero.

## Main statements

* `Published2.Links.ExceptionalRoots.gThreeEven_eq`, `gThreeOdd_eq` and `gThreeSimple_eq`: the even,
  the odd and the simple roots of `G(3)`.
* `Published2.Links.ExceptionalRoots.fFourEven_eq`, `fFourOdd_eq` and `fFourSimple_eq`: the even,
  the odd and the simple roots of `F(4)`.
-/

namespace Published2.Links.ExceptionalRoots

open LieSuperalgebraB.ExceptionalRoots

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- An additive map respects signs. -/
theorem map_units_smul (f : M →+ N) (s : ℤˣ) (x : M) : f (s • x) = s • f x := by
  rw [Units.smul_def, Units.smul_def, map_zsmul]

/-! ### The Lie superalgebra `G(3)` -/

section GThree

variable (d x y : M)

/-- The three short roots in the coordinates of the proofs. -/
private def frameG : Fin 3 → ℤ × ℤ × ℤ := ![(0, 1, 0), (0, 0, -1), (0, -1, 1)]

private theorem triple_frameG (i : Fin 3) : triple d x y (frameG i) = ![x, -y, y - x] i := by
  fin_cases i <;> simp [frameG, triple_apply]
  abel

private theorem triple_one : triple d x y (1, 0, 0) = d := by simp [triple_apply]

/-- **The even roots of `G(3)`**: the vectors with the coefficients of the proofs are the official
even roots. -/
theorem gThreeEven_eq : Published2.ExceptionalRoots.gThreeEven ![x, -y, y - x] d =
    triple d x y '' {c | c ∈ gThreeEven} := by
  ext v
  constructor
  · rintro ((⟨i, j, h, rfl⟩ | ⟨i, s, rfl⟩) | ⟨s, rfl⟩)
    · refine ⟨frameG i - frameG j, ?_, by rw [map_sub, triple_frameG, triple_frameG]⟩
      revert i j
      decide
    · refine ⟨s • frameG i, ?_, by rw [map_units_smul, triple_frameG]⟩
      revert i s
      decide
    · refine ⟨s • (2 • (1, 0, 0)), ?_, by rw [map_units_smul, map_nsmul, triple_one]⟩
      revert s
      decide
  · rintro ⟨c, hc, rfl⟩
    have key : ∀ c ∈ gThreeEven, (∃ i j, i ≠ j ∧ c = frameG i - frameG j) ∨
        (∃ i, ∃ s : ℤˣ, c = s • frameG i) ∨ ∃ s : ℤˣ, c = s • (2 • (1, 0, 0)) := by decide
    rcases key c hc with ⟨i, j, h, rfl⟩ | ⟨i, s, rfl⟩ | ⟨s, rfl⟩
    · exact .inl (.inl ⟨i, j, h, by rw [map_sub, triple_frameG, triple_frameG]⟩)
    · exact .inl (.inr ⟨i, s, by rw [map_units_smul, triple_frameG]⟩)
    · exact .inr ⟨s, by rw [map_units_smul, map_nsmul, triple_one]⟩

/-- **The odd roots of `G(3)`**: the vectors with the coefficients of the proofs are the official
odd roots. -/
theorem gThreeOdd_eq : Published2.ExceptionalRoots.gThreeOdd ![x, -y, y - x] d =
    triple d x y '' {c | c ∈ gThreeOdd} := by
  ext v
  constructor
  · rintro (⟨s, rfl⟩ | ⟨i, s, t, rfl⟩)
    · refine ⟨s • (1, 0, 0), ?_, by rw [map_units_smul, triple_one]⟩
      revert s
      decide
    · refine ⟨s • frameG i + t • (1, 0, 0), ?_, by
        rw [map_add, map_units_smul, map_units_smul, triple_frameG, triple_one]⟩
      revert i s t
      decide
  · rintro ⟨c, hc, rfl⟩
    have key : ∀ c ∈ gThreeOdd, (∃ s : ℤˣ, c = s • (1, 0, 0)) ∨
        ∃ i, ∃ s t : ℤˣ, c = s • frameG i + t • (1, 0, 0) := by decide
    rcases key c hc with ⟨s, rfl⟩ | ⟨i, s, t, rfl⟩
    · exact .inl ⟨s, by rw [map_units_smul, triple_one]⟩
    · exact .inr ⟨i, s, t, by
        rw [map_add, map_units_smul, map_units_smul, triple_frameG, triple_one]⟩

/-- **The simple roots of `G(3)`**: the vectors with the coefficients of the proofs are the official
distinguished simple roots. -/
theorem gThreeSimple_eq (i : Fin 3) :
    Published2.ExceptionalRoots.gThreeSimple ![x, -y, y - x] d i =
      triple d x y (gThreeSimple i) := by
  fin_cases i <;> simp [Published2.ExceptionalRoots.gThreeSimple, gThreeSimple, triple_apply]
  module

end GThree

/-! ### The Lie superalgebra `F(4)` -/

section FFour

variable [Module ℚ M] (e : Fin 3 → M) (d : M)

/-- The vectors of the frame in the coordinates of the proofs. -/
private def frameF : Fin 3 → ℤ × ℤ × ℤ × ℤ := ![(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

/-- The combination of the proofs, with the first of the simple roots. -/
private noncomputable def combination : ℤ × ℤ × ℤ × ℤ →+ M :=
  quadruple ((1 / 2 : ℚ) • (∑ i, e i + d)) (e 0) (e 1) (e 2)

private theorem combination_frameF (i : Fin 3) : combination e d (frameF i) = e i := by
  fin_cases i <;> simp [combination, frameF, quadruple_apply]

private theorem combination_two : combination e d (2, -1, -1, -1) = d := by
  simp only [combination, quadruple_apply, Fin.sum_univ_three]
  module

/-- **The even roots of `F(4)`**: the vectors with the coefficients of the proofs are the official
even roots. -/
theorem fFourEven_eq : Published2.ExceptionalRoots.fFourEven e d =
    quadruple ((1 / 2 : ℚ) • (∑ i, e i + d)) (e 0) (e 1) (e 2) '' {c | c ∈ fFourEven} := by
  change _ = combination e d '' _
  ext v
  constructor
  · rintro ((⟨i, j, h, s, t, rfl⟩ | ⟨i, s, rfl⟩) | ⟨s, rfl⟩)
    · refine ⟨s • frameF i + t • frameF j, ?_, by
        rw [map_add, map_units_smul, map_units_smul, combination_frameF, combination_frameF]⟩
      revert i j s t
      decide
    · refine ⟨s • frameF i, ?_, by rw [map_units_smul, combination_frameF]⟩
      revert i s
      decide
    · refine ⟨s • (2, -1, -1, -1), ?_, by rw [map_units_smul, combination_two]⟩
      revert s
      decide
  · rintro ⟨c, hc, rfl⟩
    have key : ∀ c ∈ fFourEven, (∃ i j, i ≠ j ∧ ∃ s t : ℤˣ, c = s • frameF i + t • frameF j) ∨
        (∃ i, ∃ s : ℤˣ, c = s • frameF i) ∨ ∃ s : ℤˣ, c = s • (2, -1, -1, -1) := by decide
    rcases key c hc with ⟨i, j, h, s, t, rfl⟩ | ⟨i, s, rfl⟩ | ⟨s, rfl⟩
    · exact .inl (.inl ⟨i, j, h, s, t, by
        rw [map_add, map_units_smul, map_units_smul, combination_frameF, combination_frameF]⟩)
    · exact .inl (.inr ⟨i, s, by rw [map_units_smul, combination_frameF]⟩)
    · exact .inr ⟨s, by rw [map_units_smul, combination_two]⟩

private theorem half_smul_eq {s : Fin 3 → ℤˣ} {t : ℤˣ} {c : ℤ × ℤ × ℤ × ℤ}
    (h : ∑ i, s i • frameF i + t • (2, -1, -1, -1) = 2 • c) :
    (1 / 2 : ℚ) • (∑ i, s i • e i + t • d) = combination e d c := by
  have := congrArg (combination e d) h
  simp only [map_add, map_sum, map_units_smul, combination_frameF, combination_two,
    map_nsmul] at this
  rw [this]
  module

/-- **The odd roots of `F(4)`**: the vectors with the coefficients of the proofs are the official
odd roots. -/
theorem fFourOdd_eq : Published2.ExceptionalRoots.fFourOdd e d =
    quadruple ((1 / 2 : ℚ) • (∑ i, e i + d)) (e 0) (e 1) (e 2) '' {c | c ∈ fFourOdd} := by
  change _ = combination e d '' _
  ext v
  constructor
  · rintro ⟨s, t, rfl⟩
    obtain ⟨c, hc, h⟩ : ∃ c ∈ fFourOdd, ∑ i, s i • frameF i + t • (2, -1, -1, -1) = 2 • c := by
      revert s t
      decide
    exact ⟨c, hc, (half_smul_eq e d h).symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨s, t, h⟩ : ∃ (s : Fin 3 → ℤˣ) (t : ℤˣ),
        ∑ i, s i • frameF i + t • (2, -1, -1, -1) = 2 • c := by
      change c ∈ fFourOdd at hc
      revert c
      decide
    exact ⟨s, t, (half_smul_eq e d h).symm⟩

/-- **The simple roots of `F(4)`**: the vectors with the coefficients of the proofs are the official
distinguished simple roots. -/
theorem fFourSimple_eq (i : Fin 4) : Published2.ExceptionalRoots.fFourSimple e d i =
    quadruple ((1 / 2 : ℚ) • (∑ i, e i + d)) (e 0) (e 1) (e 2) (fFourSimple i) := by
  fin_cases i <;>
    simp [Published2.ExceptionalRoots.fFourSimple, fFourSimple, quadruple_apply, sub_eq_add_neg]

end FFour

end Published2.Links.ExceptionalRoots
