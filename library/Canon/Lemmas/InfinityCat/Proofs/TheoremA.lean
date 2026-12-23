import Canon.Bridge.Proofs.InfinityCat.KanExtensions.NerveCofinal
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.PointSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftNerve
import Mathlib.CategoryTheory.Category.ULift

/-!
# Functors with contractible categories of structured arrows

Quillen's Theorem A: a functor is cofinal if its categories of structured arrows have weakly
contractible nerves.  To see that they have, one looks for adjoint functors to categories whose nerves
are known to be contractible.

## Main results

* `InfinityCat.isCofinal_nerveMap_of_isContractible`
* `InfinityCat.isContractible_nerve_of_adjunction`
-/

universe v u

open CategoryTheory SSet Simplicial Limits CartesianMonoidalCategory

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat

/-- **Quillen's Theorem A.**  A functor whose categories of structured arrows have weakly
contractible nerves has a cofinal nerve. -/
theorem isCofinal_nerveMap_of_isContractible {I J : Type (max u v)} [Category.{v} I]
    [Category.{v} J] (F : I ⥤ J) (h : ∀ d : J, (nerve (StructuredArrow d F)).IsContractible) :
    InfinityCat.IsCofinal (nerveMap F) := by
  have := KanExtensions.isCofinal_comp_nerveMap_of_isContractible_structuredArrow.{v, u}
    (Iso.refl F) (𝟙 _) fun d => by
    have := (baseChange.isPullback
      (nerveMap (StructuredArrow.proj d F)) (𝟙 _)).isIso_fst_of_isIso
    exact KanExtensions.isContractible_of_isWeakEquivalence_toPt
      ((baseChange.isWeakEquivalence_toPt_iff_of_map
        ((baseChange.complex (nerveMap (StructuredArrow.proj d F)) (𝟙 _)).ι ≫ snd _ _)
        (Canon.IsWeakEquivalence.of_isIso _)).2 (isWeakEquivalence_toPt_of_isContractible (h d)))
  rw [Category.id_comp] at this
  exact (Export.isCofinal_iff_o _).2 this

/-- A category has a weakly contractible nerve if a functor from it to such a category has a left
adjoint. -/
theorem isContractible_nerve_of_adjunction {J : Type} [SmallCategory J] {C : Type u}
    [Category.{0} C] {L : J ⥤ C} {R : C ⥤ J} (adj : L ⊣ R)
    (h : Canon.IsContractibleSSet (nerve J)) : (nerve C).IsContractible := by
  let i : nerve (ULift.{u} J) ⟶ SSet.uliftFunctor.{u, 0}.obj (nerve J) :=
    { app := fun _ => ↾fun x => ULift.up (x ⋙ ULift.downFunctor) }
  have : IsIso i := ⟨{ app := fun _ => ↾fun x => x.down ⋙ ULift.upFunctor }, rfl, rfl⟩
  have h₀ := h.comp (.of_isIso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom)
  rw [terminalIsTerminal.hom_ext (_ ≫ _) (terminal.from (nerve J))] at h₀
  have h₁ := (HigherCat.Bridge.isWeakEquivalence_iff _).2
    (HigherCat.isWeakEquivalence_nerveMap_of_rightAdjoint
      ((ULift.equivalence.{0, 0, u} (C := J)).symm.toAdjunction.comp adj))
  have h₂ := (h₁.comp (.of_isIso i)).comp ((Canon.isWeakEquivalence_terminalFrom_uliftNerve h₀).comp
    (.of_isIso (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀).hom))
  rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (toPt_o _)] at h₂
  exact KanExtensions.isContractible_of_isWeakEquivalence_toPt h₂

end InfinityCat
