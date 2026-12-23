/-
The algebra map out of the quantum coordinate ring of SL(2) given by the relations of a cup.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.CoordinateSL2
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.SquareAlgebra
import Canon.Published2.OqSL2.CupLift

/-!
# The algebra map given by the relations of the cup matrix

Four elements of an algebra that satisfy the cup identities on rows and on columns define an algebra
map out of the quantum coordinate ring of SL(2).  The proofs index the elements by pairs of signs,
and their identities are those of the official cup matrix, with `+` for the index `0` and `-` for
the index `1`.  The two algebra maps agree.

## Main results

* `Published2.Links.CoordinateSL2.isCupInvariant_iff`: the cup identities agree.
* `Published2.Links.CoordinateSL2.liftCup_equivOqSL2`: the algebra maps agree.
-/

open Canon.QuantumTrace Matrix

namespace Published2.Links.CoordinateSL2

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (r : Rˣ) (g : ℤˣ → ℤˣ → A)

/-- **The cup identities** of the proofs on rows and on columns are the official relations of the
cup matrix. -/
theorem isCupInvariant_iff :
    OqSL2.IsCupInvariant r !![g 1 1, g 1 (-1); g (-1) 1, g (-1) (-1)] ↔
      (∀ p q, ∑ a, ∑ b, cupWeight r a b • (g p a * g q b) = cupWeight r p q • (1 : A)) ∧
        ∀ p q, ∑ a, ∑ b, cupWeight r a b • (g a p * g b q) = cupWeight r p q • (1 : A) := by
  have hu : ∀ P : ℤˣ → Prop, (∀ p, P p) ↔ P 1 ∧ P (-1) := fun P =>
    ⟨fun h => ⟨h _, h _⟩, fun h p => (Int.units_eq_one_or p).elim (· ▸ h.1) (· ▸ h.2)⟩
  rw [OqSL2.IsCupInvariant, and_comm]
  simp only [← Matrix.ext_iff, Fin.forall_fin_two, hu, mul_apply, Fin.sum_univ_two, add_mul,
    map_apply, transpose_apply, Algebra.algebraMap_eq_smul_one]
  simp [OqSL2.cupMatrix, cupWeight, eq_comm, add_comm]

/-- **The algebra map of the cup relations** in the proofs is the official `OqSL2.liftCup`, for all
elements that satisfy the relations. -/
theorem liftCup_equivOqSL2 {hr hl} (x : Canon.CoordinateSL2 (r ^ 4)) :
    OqSL2.liftCup r _ ((isCupInvariant_iff r g).2 ⟨hr, hl⟩) (equivOqSL2 _ x) =
      cupLift r g hr hl x := by
  suffices h : (OqSL2.liftCup r _ ((isCupInvariant_iff r g).2 ⟨hr, hl⟩)).comp
      (equivOqSL2 (r ^ 4)).toAlgHom = cupLift r g hr hl from DFunLike.congr_fun h x
  refine Canon.CoordinateSL2.algHom_ext fun x => ?_
  rcases x.eq_or with rfl | rfl | rfl | rfl <;>
    simp [OqSL2.liftCup, cupLift, Canon.CoordinateSL2.values]

end Published2.Links.CoordinateSL2
