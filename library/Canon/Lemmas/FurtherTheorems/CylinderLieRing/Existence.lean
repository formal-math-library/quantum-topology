/-
The graded Lie ring of homology cylinders exists.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.GradedBracket
import Canon.Lemmas.FurtherTheorems.CylinderLieRing.Classes
import Canon.FurtherTheorems.CylinderLieRing

/-!
# The graded Lie ring of homology cylinders exists

The relations of a filtered monoid have a graded Lie ring, that of the classes.

## Main results

* `FurtherTheorems.isGradedLieRing_pieceClass`: the graded Lie ring of a filtered monoid.
* `FurtherTheorems.isCylinderLieRing_gradedClass`: that of the homology cylinders.
-/

namespace FurtherTheorems

open FiniteTypeFoundations.CylinderLie FurtherTheory.HomologyCylinders

/-- The relations of a filtration have a graded Lie ring. -/
theorem isGradedLieRing_pieceClass {M : Type*} [Monoid M] {T : CongruenceFiltration M}
    {r : ℕ → M → M → Prop} (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y) :
    IsGradedLieRing r fun k x => pieceClass T k x.1 ((h k x 1).2 x.2) := by
  refine ⟨fun k x y z => (pieceClass_add_eq_iff T k _ _ _).trans (h (k + 1) _ _),
    ⟨_, fun k => (coe_range_of T k).trans ?_, isInternal_range_of _⟩, fun i j x y => ?_⟩
  · exact ((Equiv.subtypeEquivRight fun x => h k x 1).symm.surjective.range_comp
      fun x : {x // T.rel k x 1} => pieceClass T k x.1 x.2).symm
  · obtain ⟨c, hc, e⟩ := exists_commutator ((h i x 1).2 x.2) ((h j y 1).2 y.2)
    exact ⟨⟨c, (h (i + j) c 1).1 hc⟩, (h (i + j + 1) _ _).1 e,
      lie_of_of ((h i x 1).2 x.2) ((h j y 1).2 y.2) hc e⟩

/-- The graded Lie ring of the Y-filtration is one. -/
theorem isCylinderLieRing_gradedClass {g : ℕ} {T : CongruenceFiltration (Cylinder g)}
    (hT : IsYFiltration T) :
    IsCylinderLieRing fun k (x : yTerm g k) => gradedClass hT k x x.2 :=
  isGradedLieRing_pieceClass fun k x y => hT.2 k x y

end FurtherTheorems
