/-
Final objects of coherent nerves.
-/
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.FurtherTheory.InfinityCat.TerminalContractible
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp

/-!
# Final objects of coherent nerves

An object of a simplicial category with Kan complexes as mapping objects is strongly final in the
coherent nerve when all mapping objects to it are weakly contractible.

## Main results

* `CoherentNerve.isStronglyFinal_vertexOf`
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet MonoidalCategory InfinityCat
open CartesianMonoidalCategory FurtherTheory.AnimatedEquivalence

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)]

/-- An object with weakly contractible mapping objects to it is strongly final. -/
theorem isStronglyFinal_vertexOf (x : C)
    (h : ∀ y : C, HigherCat.IsWeakEquivalence (toUnit (sHom y x))) :
    IsStronglyFinal (vertexOf x) := by
  rw [isStronglyFinal_iff_isHomTerminal, FurtherTheory.isHomTerminal_iff_isWeakEquivalence]
  intro w
  obtain ⟨y, rfl⟩ := exists_eq_vertexOf w
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    ((isWeakEquivalence_mappingUnit y x).of_comp_left ?_)
  have h₁ := (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    ((SSet.Ulift.isWeakEquivalence_map_iff.{u} _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (h y)))
  have : IsIso (toUnit (SSet.uliftFunctor.{u, v}.obj (𝟙_ SSet.{v}))) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2
      ⟨fun _ _ _ => Subsingleton.elim (α := ULift PUnit) _ _, fun _ => ⟨⟨PUnit.unit⟩, rfl⟩⟩
  refine (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp
    (h₁.comp (HigherCat.isWeakEquivalence_of_isIso (toUnit _)))

end CoherentNerve
