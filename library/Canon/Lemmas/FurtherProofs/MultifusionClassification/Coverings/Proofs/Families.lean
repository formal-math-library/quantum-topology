/-
Families of contexts of the Witt class over a numbered covering.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Fibre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Lifts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.ContextEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.Fibration
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.Numbered
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.Factorisation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.HoPullback

/-!
# Families of contexts with numbered objects

The nerve of the category of contexts of the Witt class is equivalent to the space of coverings with
lifts.

## Main results

* `areEquivalent_numberedFamilies`: families of contexts with objects numbered by a covering are the
  maps to the Witt space with a lift to the covering.
-/

universe u

open CategoryTheory HigherCat HigherFusion HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace FurtherProofs.MultifusionClassification

/-- **Families of contexts.** Let a category `V` be equivalent to the contexts, and let equivariant
functors to `V` be up to homotopy the maps of superspaces. The equivariant functors to `V` with
objects numbered by a covering are the maps to the Witt space with a lift to the covering. -/
theorem areEquivalent_numberedFamilies {k : Type u} [Field k] {Q V : Type (u + 1)}
    [Category.{max 1 u} Q] [Category.{max 1 u} V] {τ : IdInvolution Q} {θ : IdInvolution V}
    (hτ : ∀ ⦃x y : Q⦄ (f : x ⟶ y), f ≫ τ.app y ≠ f)
    (hV : ∀ {Y : Superspace.{u + 1}} [SSet.KanComplex Y.X] (e : θ.superspace ⟶ Y),
      IsEquivariantWeakEquivalence e → IsWeakEquivalence (familyValue (τ := τ) e))
    (s : Q ⥤ Numbers) (hs : ∀ q, s.map (τ.app q) = 𝟙 (s.obj q))
    (c : V ⥤ Context k) (hc : ∀ X, c.map (θ.app X) = Context.parityAction.app (c.obj X))
    (hc' : IsWeakEquivalence (nerveMap c)) (hA : FiniteSets.GluesUpToHomotopy (contextNerve k))
    {B W : Superspace.{u + 1}} [SSet.KanComplex B.X] [SSet.KanComplex W.X]
    (v : wittVertices k ⟶ B) (w : witt k ⟶ W) (Br : B ⟶ W) (hv : IsEquivariantWeakEquivalence v)
    (hw : IsEquivariantWeakEquivalence w) (h : v ≫ Br = wittClass k ≫ w) :
    AreEquivalent
      (nerve (CostructuredArrow (ObjectProperty.ι _ ⋙
        (Functor.whiskeringRight Q V Numbers).obj (c ⋙ Context.numbers) :
          EquivariantFunctor τ θ ⥤ (Q ⥤ Numbers)) s))
      (hoPullback (Superspace.mapSpacePost (coveringInvolution τ s hs).superspace Br)
        (Superspace.mapSpacePre (coveringMap τ s hs) W)) := by
  obtain ⟨B', i, q, rfl, hi, hq⟩ := exists_fibration_factorisation Br
  have : SSet.KanComplex B'.X := CobordismProgram.kanComplex_of_fibration q.hom
  have := kanComplex_numbersSpace.{u + 1}
  have := fibration_sheets q
  have : SSet.KanComplex (coveringSpace q).X :=
    CobordismProgram.kanComplex_of_fibration (coveringSpace.sheets q).hom
  have h' : (v ≫ i) ≫ q = wittClass k ≫ w := by rw [Category.assoc, h]
  have hc'' : IsEquivariantWeakEquivalence
      (IdInvolution.superspaceMap c hc : θ.superspace ⟶ Context.parityAction.superspace) := hc'
  refine ((areEquivalent_nerve_costructuredArrow hτ s hs (c ⋙ Context.numbers)
    (coveringSpace.sheets q) (IdInvolution.superspaceMap c hc ≫ Context.toCoveringSpace _ w h')
    (fun _ _ => rfl) (hV _ (hc''.comp (isWeakEquivalence_toCoveringSpace h' (hv.comp hi) hw hA)))
    (isPullback_fibreMap τ s hs q)).trans (areEquivalent_strictLifts τ s hs q hτ)).trans ?_
  exact (areEquivalent_hoPullback (g := i ≫ q) (g' := q) (w := 𝟙 W) hi
    (isWeakEquivalence_id W.X) (by rw [Category.comp_id]; rfl) _).symm

end FurtherProofs.MultifusionClassification
