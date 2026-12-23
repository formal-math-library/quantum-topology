/-
Commutators in a filtered monoid and the bracket of its graded Lie ring.
-/
import Canon.GroupTheory.Congruence.Filtration
import Mathlib.Tactic.Group

/-!
# Commutators in a filtered monoid

In a monoid with a congruence filtration `T` two elements `x ∈ C_i` and `y ∈ C_j` have a commutator
`c ∈ C_{i+j}` modulo `A_{i+j+1}`.  It gives the bracket of their classes in the graded Lie ring, and
its powers are the commutators of the powers of `x` with `y`.

## Main results

* `FurtherTheory.HomologyCylinders.exists_commutator`: the commutator.
* `FurtherTheory.HomologyCylinders.lie_of_of`: the bracket of two classes.
* `FurtherTheory.HomologyCylinders.pow_commutator_iff`: the commutators with the powers.
-/

noncomputable section

namespace FurtherTheory.HomologyCylinders

open CongruenceFiltration
open scoped commutatorElement

variable {M : Type*} [Monoid M] {T : CongruenceFiltration M} {i j : ℕ+} {x y c : M}

/-- Elements of `C_i` and `C_j` have a commutator in `C_{i+j}`, modulo `A_{i+j+1}`. -/
theorem exists_commutator (hx : T.rel i x 1) (hy : T.rel j y 1) :
    ∃ c, T.rel (i + j : ℕ+) c 1 ∧ T.rel ((i + j : ℕ+) + 1) (c * (y * x)) (x * y) := by
  obtain ⟨c, hc, hc1⟩ := Aux.Deep.commutatorElement (⟨x, rfl, hx⟩ : Aux.Deep T (i + j) i _)
    (⟨y, rfl, hy⟩ : Aux.Deep T (i + j) j _)
  refine ⟨c, hc1, Aux.unitsMk_eq_iff.1 ?_⟩
  rw [map_mul, map_mul, map_mul, hc, commutatorElement_def]
  group

/-- In the graded Lie ring the classes of `x ∈ C_i` and `y ∈ C_j` have the class of their
commutator as bracket. -/
theorem lie_of_of (hx : T.rel i x 1) (hy : T.rel j y 1) (hc : T.rel (i + j : ℕ+) c 1)
    (h : T.rel ((i + j : ℕ+) + 1) (c * (y * x)) (x * y)) :
    (⁅DirectSum.of (fun n => Additive (T.gradedPiece n)) i (.ofMul ⟨T.unitsMk i x, x, rfl, hx⟩),
      DirectSum.of (fun n => Additive (T.gradedPiece n)) j (.ofMul ⟨T.unitsMk j y, y, rfl, hy⟩)⁆ :
        T.AssociatedGraded) =
      DirectSum.of (fun n => Additive (T.gradedPiece n)) (i + j)
        (.ofMul ⟨T.unitsMk (i + j) c, c, rfl, hc⟩) := by
  refine (Aux.bracketHom_of_of _ _).trans ?_
  congr 2
  apply Subtype.ext
  rw [Aux.coe_gradedBracket _ _ (x := x) (y := y) rfl hx rfl]
  have h' := Aux.unitsMk_eq_iff.2 h
  rw [map_mul, map_mul, map_mul] at h'
  change ⁅T.unitsMk (i + j) x, T.unitsMk (i + j) y⁆ = T.unitsMk (i + j) c
  rw [commutatorElement_def, ← h']
  group

/-- A commutator that commutes with `x` has the commutators of the powers of `x` as powers. -/
theorem pow_mul_eq_of_commute {G : Type*} [Group G] {c x y : G} (hc : c * (y * x) = x * y)
    (hcx : Commute c x) (n : ℕ) : x ^ n * y = c ^ n * (y * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, ← (hcx.pow_left n).eq, mul_assoc, ← mul_assoc x y,
      ← hc, pow_succ]
    simp only [mul_assoc]

/-- The power `x ^ n` commutes with `y` modulo `A_{i+j+1}` exactly when the power `c ^ n` of the
commutator is trivial. -/
theorem pow_commutator_iff (hx : T.rel i x 1) (hc : T.rel (i + j : ℕ+) c 1)
    (h : T.rel ((i + j : ℕ+) + 1) (c * (y * x)) (x * y)) (n : ℕ) :
    T.rel ((i + j : ℕ+) + 1) (x ^ n * y) (y * x ^ n) ↔ T.rel ((i + j : ℕ+) + 1) (c ^ n) 1 := by
  have h' := Aux.unitsMk_eq_iff.2 h
  rw [map_mul, map_mul, map_mul] at h'
  have hcx : Commute (T.unitsMk (i + j) c) (T.unitsMk (i + j) x) :=
    Aux.Deep.mul_comm (⟨c, rfl, hc⟩ : Aux.Deep T (i + j) (i + j) _)
      (⟨x, rfl, hx⟩ : Aux.Deep T (i + j) i _) (by have := i.pos; omega)
  rw [← Aux.unitsMk_eq_iff, ← Aux.unitsMk_eq_iff]
  simp only [map_mul, map_pow, map_one, pow_mul_eq_of_commute h' hcx n]
  exact mul_eq_right

end FurtherTheory.HomologyCylinders

end
