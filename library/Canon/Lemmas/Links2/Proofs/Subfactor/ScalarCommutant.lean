import Canon.Lemmas.SmallIndexSubfactors.Composite.TensorTowerData
import Canon.Subfactor.Extremal

/-!
# Scalar relative commutants in a tower and irreducible inclusions

In a tower of von Neumann algebras with a trace vector, level `i` has scalar relative commutant in
level `j` when only the scalars of level `j` commute with level `i`.  For `i ≤ j` this says that the
inclusion of the two levels is irreducible.

## Main results

* `Published2.Links.Subfactor.hasScalarCommutant_iff_isIrreducible`: the two notions agree for the
  inclusions `L i ≤ L j` with `i ≤ j`.
* `Published2.Links.Subfactor.isIrreducible_iff`: for all `i` and `j`, irreducibility is the
  inclusion of the levels together with the condition on the relative commutant.
-/

open SmallIndexSubfactors VonNeumannAlgebra

namespace Published2.Links.Subfactor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : VectorTower E)

/-- Two levels of a tower form an irreducible inclusion exactly if the first is contained in the
second and has scalar relative commutant there. -/
theorem isIrreducible_iff (i j : ℕ) :
    _root_.Subfactor.IsIrreducible (A.level i) (A.level j) ↔
      A.level i ≤ A.level j ∧ A.HasScalarCommutant i j :=
  and_congr_right fun _ => forall₂_congr fun _ _ => imp_congr_left
    (mem_commutant_iff.trans (forall₂_congr fun _ _ => eq_comm))

/-- For `i ≤ j`, level `i` of a tower has scalar relative commutant in level `j` exactly if the
inclusion of the levels is irreducible. -/
theorem hasScalarCommutant_iff_isIrreducible {i j : ℕ} (hij : i ≤ j) :
    A.HasScalarCommutant i j ↔ _root_.Subfactor.IsIrreducible (A.level i) (A.level j) :=
  ((isIrreducible_iff A i j).trans (and_iff_right (A.algebraic.mono_le hij))).symm

end Published2.Links.Subfactor
