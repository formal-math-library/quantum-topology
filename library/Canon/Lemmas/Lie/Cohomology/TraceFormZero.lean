/-
Representations of a perfect Lie algebra whose trace form vanishes.
-/
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Representations with vanishing trace form

Let `V` be a finite-dimensional representation of a Lie algebra `L` over a field of characteristic
zero whose trace form vanishes.  By Cartan's criterion `V` is nilpotent as a module over the
derived algebra `⁅L, L⁆`.  If `L` is perfect, that is `⁅L, L⁆ = L`, then `V` is a nilpotent
`L`-module, so either `L` acts trivially on `V`, or the invariants of `V` form a Lie submodule that
is neither `⊥` nor `⊤`.

## Main results

* `LieModule.isNilpotent_of_traceForm_eq_zero`: a finite-dimensional representation of a perfect
  Lie algebra with vanishing trace form is nilpotent.
* `LieModule.isTrivial_or_exists_lieSubmodule_of_traceForm_eq_zero`: such a representation is
  trivial or has a Lie submodule other than `⊥` and `⊤`.
-/

namespace LieModule

variable (K L V : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [Module.Finite K V]

/-- A finite-dimensional representation of a perfect Lie algebra over a field of characteristic
zero whose trace form vanishes is a nilpotent Lie module. -/
theorem isNilpotent_of_traceForm_eq_zero
    (hL : LieAlgebra.derivedSeries K L 1 = ⊤) (h : traceForm K L V = 0) :
    LieModule.IsNilpotent L V := by
  have h1 : LieModule.IsNilpotent (LieAlgebra.derivedSeries K L 1) V :=
    isNilpotent_derivedSeries_of_traceForm_eq_zero h
  rw [isNilpotent_iff_forall' (R := K)] at h1 ⊢
  intro x
  have hx : x ∈ LieAlgebra.derivedSeries K L 1 := by
    rw [hL]
    exact LieSubmodule.mem_top x
  exact h1 ⟨x, hx⟩

/-- A finite-dimensional representation `V` of a perfect Lie algebra `L` over a field of
characteristic zero whose trace form vanishes is trivial, or it has a Lie submodule other than `⊥`
and `⊤`: the submodule of the vectors annihilated by `L`. -/
theorem isTrivial_or_exists_lieSubmodule_of_traceForm_eq_zero
    (hL : LieAlgebra.derivedSeries K L 1 = ⊤) (h : traceForm K L V = 0) :
    LieModule.IsTrivial L V ∨ ∃ W : LieSubmodule K L V, W ≠ ⊥ ∧ W ≠ ⊤ := by
  have hnil : LieModule.IsNilpotent L V := isNilpotent_of_traceForm_eq_zero K L V hL h
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Or.inl ⟨fun x m => Subsingleton.elim _ _⟩
  · by_cases htop : maxTrivSubmodule K L V = ⊤
    · exact Or.inl ((isTrivial_iff_max_triv_eq_top K L V).2 htop)
    · refine Or.inr ⟨maxTrivSubmodule K L V, ?_, htop⟩
      have hnt : Nontrivial (maxTrivSubmodule K L V) := nontrivial_max_triv_of_isNilpotent K L V
      exact (LieSubmodule.nontrivial_iff_ne_bot K L V).1 hnt

end LieModule
