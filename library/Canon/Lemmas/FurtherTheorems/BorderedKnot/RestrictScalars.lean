/-
Homotopy equivalences of bigraded complexes over F[v] restrict to F[v ^ 2].
-/
import Canon.Lemmas.BorderedKnot.TerminalLaws
import Canon.Lemmas.StatementNotions.BorderedKnot.HomotopyEquivalence
import Mathlib.Tactic.LinearCombination

/-!
# Restriction of homotopy equivalences to the square of the variable

The variable `v` has Alexander degree one half.  Between complexes over `F[v]` whose bases have
integral Alexander gradings a graded map has only even powers of `v`, so it is the extension of a
map over `F[v ^ 2]`.  Hence homotopy equivalences over `F[v]` restrict to `F[v ^ 2]`.

## Main results

* `FurtherTheorems.BorderedKnot.homotopyEquivalent_restrictToSquare`.
-/

namespace FurtherTheorems.BorderedKnot

open _root_.BorderedKnot BigradedVComplex Polynomial

attribute [local instance] Classical.propDecidable

variable {C C' : BigradedVComplex (1 / 2)}

/-- The entries of a graded matrix between bases with integral Alexander gradings have only even
powers of `v`. -/
theorem even_of_isGradedMatrix (hC : ∀ g, ∃ z : ℤ, C.alexander g = z)
    (hC' : ∀ g, ∃ z : ℤ, C'.alexander g = z) {e : ℤ} {P : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (hP : IsGradedMatrix C C' e P) (g : C.Gen) (h : C'.Gen) (n : ℕ)
    (hn : (P g h).coeff n ≠ 0) : Even n := by
  obtain ⟨a, ha⟩ := hC g
  obtain ⟨b, hb⟩ := hC' h
  have hA := (hP g h n hn).2
  rw [ha, hb] at hA
  have e : ((n : ℤ) : ℚ) = ((2 * (a - b) : ℤ) : ℚ) := by
    push_cast
    linear_combination 2 * hA
  exact (Int.even_coe_nat _).1 (Int.cast_injective e ▸ even_two_mul _)

/-- A graded matrix between bases with integral Alexander gradings comes from a graded matrix over
`F[v ^ 2]`. -/
theorem exists_isGradedMatrix_restrictToSquare (hC : ∀ g, ∃ z : ℤ, C.alexander g = z)
    (hC' : ∀ g, ∃ z : ℤ, C'.alexander g = z) {e : ℤ} {P : Matrix C.Gen C'.Gen (ZMod 2)[X]}
    (hP : IsGradedMatrix C C' e P) :
    ∃ Q : Matrix C.Gen C'.Gen (ZMod 2)[X],
      IsGradedMatrix C.restrictToSquare C'.restrictToSquare e Q ∧
        Q.map (expand (ZMod 2) 2).toRingHom = P := by
  refine ⟨P.map (contract 2), fun g h n hn => ?_, Matrix.ext fun g h =>
    expand_contract_of_even (even_of_isGradedMatrix hC hC' hP g h)⟩
  rw [Matrix.map_apply, coeff_contract two_ne_zero] at hn
  obtain ⟨hM, hA⟩ := hP g h _ hn
  refine ⟨hM, ?_⟩
  push_cast at hA
  linear_combination hA

/-- **Restriction of scalars from `F[v]` to `F[v ^ 2]`** keeps homotopy equivalences, for complexes
over `F[v]` whose bases have integral Alexander gradings. -/
theorem homotopyEquivalent_restrictToSquare (hC : ∀ g, ∃ z : ℤ, C.alexander g = z)
    (hC' : ∀ g, ∃ z : ℤ, C'.alexander g = z)
    (he : ∀ g h, expand (ZMod 2) 2 (C.restrictToSquare.coefficient g h) = C.coefficient g h)
    (he' : ∀ g h, expand (ZMod 2) 2 (C'.restrictToSquare.coefficient g h) = C'.coefficient g h)
    (h : HomotopyEquivalent C C') :
    HomotopyEquivalent C.restrictToSquare C'.restrictToSquare := by
  obtain ⟨_, _, _, _, ⟨hP, hQ⟩, ⟨hA, hB⟩, ⟨dP, dQ⟩, dA, dB⟩ := h
  obtain ⟨P, gP, rfl⟩ := exists_isGradedMatrix_restrictToSquare hC hC' dP
  obtain ⟨Q, gQ, rfl⟩ := exists_isGradedMatrix_restrictToSquare hC' hC dQ
  obtain ⟨A, gA, rfl⟩ := exists_isGradedMatrix_restrictToSquare hC hC dA
  obtain ⟨B, gB, rfl⟩ := exists_isGradedMatrix_restrictToSquare hC' hC' dB
  set φ : (ZMod 2)[X] →+* (ZMod 2)[X] := (expand (ZMod 2) 2).toRingHom
  have hφ : ∀ {α β : Type} {M N : Matrix α β (ZMod 2)[X]}, M.map φ = N.map φ → M = N :=
    fun h => Matrix.map_injective (f := φ) (expand_injective two_pos) h
  have h1 : C.matrix = C.restrictToSquare.matrix.map φ := (Matrix.ext he).symm
  have h2 : C'.matrix = C'.restrictToSquare.matrix.map φ := (Matrix.ext he').symm
  have hone : ∀ E : BigradedVComplex (1 / 2),
      (1 : Matrix E.Gen E.Gen (ZMod 2)[X]) = (1 : Matrix E.Gen E.Gen (ZMod 2)[X]).map φ :=
    fun E => (Matrix.map_one φ (map_zero φ) (map_one φ)).symm
  rw [h1, h2, ← Matrix.map_mul, ← Matrix.map_mul] at hP
  rw [h1, h2, ← Matrix.map_mul, ← Matrix.map_mul] at hQ
  rw [h1, hone, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_add φ (map_add φ), ← Matrix.map_add φ (map_add φ)] at hA
  rw [h2, hone, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_add φ (map_add φ), ← Matrix.map_add φ (map_add φ)] at hB
  exact ⟨P, Q, A, B, ⟨hφ hP, hφ hQ⟩, ⟨hφ hA, hφ hB⟩, ⟨gP, gQ⟩, gA, gB⟩

end FurtherTheorems.BorderedKnot
