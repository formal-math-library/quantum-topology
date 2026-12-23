import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.LanglandsTheory.GraphUnion.Cofinal
import Canon.Lemmas.LanglandsTheory.Tori.ModelSections.DiscPuncture
import Canon.Lemmas.LanglandsStatement.UnpuncturedDisc

/-!
# The ideal of the graphs of a run is not zero

On a smooth projective curve the ideal of the graphs is invertible among the functions off them.
So around a non-empty set of labels over a non-zero algebra it is not zero, and a stage of a run is
asked to contain some power of it.

## Main results

* `LanglandsTheory.graphsUnionIdeal_ne_bot`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- **Functions other than zero vanish on the graphs of a run.** -/
theorem graphsUnionIdeal_ne_bot (A : ChainPoint.{u, w} X (hopfGroup k H)) [Nontrivial A.algebra]
    {L : Set (FactorisationOperation.Label A.operation)} (hL : L.Nonempty) :
    A.graphsUnionIdeal L ≠ ⊥ := fun e => by
  let D := A.discOn L
  have he : D.punctured = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi
  have hp : D.points.Nonempty :=
    hL.elim fun i hi => ⟨A.points i, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩⟩
  have := UnpuncturedDisc.nontrivial_functions (D := D) he hp
  obtain ⟨m, t, q, ht, -, h1⟩ := exists_inverse_discKer D
  have hz : ∀ j, (toPuncturedAt D.tuple (LanglandsSpectral.punctureAll D).puncturedLabels).hom (t j) = 0 := fun j => by
    have h0 : (toPuncturedAt D.tuple D.puncturedLabels).hom (t j) = 0 :=
      Ideal.mem_bot.1 ((le_of_eq e) (Ideal.mem_map_of_mem _ (GraphUnion.discKer_zero_le_iInf _ (ht j))))
    rw [← pierce_toPuncturedAt, h0, map_zero]
  replace h1 := (Finset.sum_eq_zero fun j _ => by rw [hz, zero_mul]).symm.trans h1
  exact one_ne_zero (pierce_injective D ((map_one _).trans (h1.symm.trans (map_zero _).symm)))

end LanglandsTheory

end
