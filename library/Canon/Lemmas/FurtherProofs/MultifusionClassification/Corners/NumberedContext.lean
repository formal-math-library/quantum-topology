/-
Contexts of simple summands with the sets of these summands, and morphisms that renumber them.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BimoduleContexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Relabel
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.SplitMultifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NonzeroContexts

/-!
# Contexts of numbered simple summands

A weak equivalence of multifusion 2-categories that permutes the simple summands of the units gives
a morphism of the contexts of these summands.

## Main definitions

* `FurtherProofs.MultifusionClassification.SplitMultifusion.numbered`: the context of the simple
  summands of the unit, with their set.
* `FurtherProofs.MultifusionClassification.SplitMultifusion.numberedMap`: the morphism of contexts
  given by a weak equivalence that moves the simple summands.

## Main results

* `FurtherProofs.MultifusionClassification.SplitMultifusion.numberedMap_comp`: composites.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- A morphism that is locally an equivalence is locally an equivalence on the corners. -/
theorem Framed.isEquivalence_relabel {k : Type w} [Field k] {ι ι' : Type} {E : Type u₁}
    [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
    {X : Framed.{w, u} k ι E} {Y : Framed.{w, u} k ι' E} {f : ι → ι'}
    (Φ : X ⟶ (reindex f).obj Y) (i j : ι) (x y : (corners.obj X).toGrayCat.hom i j)
    (h : ((Φ.1.functor.fn 0 0).map x.1 y.1).IsEquivalence) :
    (((relabel Φ).functor.fn i j).map x y).IsEquivalence :=
  isEquivalence_corners_map Φ i j x y h

namespace SplitMultifusion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {l m n : ℕ}
  {X : SplitMultifusion k l} {Y : SplitMultifusion k m} {Z : SplitMultifusion k n}

/-- The context of the simple summands of the unit, with the set of these summands. -/
def numbered (X : SplitMultifusion k l) : NumberedBimodules k := ⟨⟨l⟩, context.obj X⟩

/-- A weak equivalence that moves the simple summands gives a morphism of contexts. -/
noncomputable def numberedMap (σ : Fin (l + 1) ≃ Fin (m + 1))
    (Φ : X.toFramed ⟶ (Framed.reindex σ).obj Y.toFramed)
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.1.functor) : X.numbered ⟶ Y.numbered :=
  ⟨σ, ⟨Framed.relabel Φ,
    ((BimoduleContext.reindex σ).obj (context.obj Y)).isInvertible.isWeakEquivalence _
      (fun i j x y => Framed.isEquivalence_relabel Φ i j x y (hΦ.isEquivalence _ _ _ _))
      X.isSplit.isInvertible.exists_not_isZero⟩⟩

/-- Identities give identities. -/
theorem numberedMap_id (X : SplitMultifusion k l) :
    numberedMap (Equiv.refl _) (𝟙 X.toFramed) (LinearGrayCat.Functor.isWeakEquivalence_id _) =
      𝟙 X.numbered :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (Framed.corners.map_id _)))

/-- Composites give composites. -/
theorem numberedMap_comp {σ : Fin (l + 1) ≃ Fin (m + 1)} {τ : Fin (m + 1) ≃ Fin (n + 1)}
    (Φ : X.toFramed ⟶ (Framed.reindex σ).obj Y.toFramed)
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.1.functor)
    (Ψ : Y.toFramed ⟶ (Framed.reindex τ).obj Z.toFramed)
    (hΨ : LinearGrayCat.Functor.IsWeakEquivalence Ψ.1.functor) :
    numberedMap (σ.trans τ) (Y := Z) (Φ ≫ (Framed.reindex σ).map Ψ) (hΦ.comp hΨ) =
      numberedMap σ Φ hΦ ≫ numberedMap τ Ψ hΨ :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (Framed.relabel_comp Φ Ψ)))

/-- A morphism of contexts depends only on the weak equivalence and the map of numbers. -/
theorem numberedMap_congr {σ σ' : Fin (l + 1) ≃ Fin (m + 1)} (hσ : σ = σ')
    {Φ : X.toFramed ⟶ (Framed.reindex σ).obj Y.toFramed}
    {Φ' : X.toFramed ⟶ (Framed.reindex σ').obj Y.toFramed} (h : Φ.1 = Φ'.1)
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.1.functor)
    (hΦ' : LinearGrayCat.Functor.IsWeakEquivalence Φ'.1.functor) :
    numberedMap σ Φ hΦ = numberedMap σ' Φ' hΦ' := by
  subst hσ
  obtain rfl := Subtype.ext h
  rfl

/-- Squares of morphisms of contexts commute if the squares of numbers and of morphisms do. -/
theorem numberedMap_comm {m' : ℕ} {Y' : SplitMultifusion k m'} {σ : Fin (l + 1) ≃ Fin (m + 1)}
    {τ : Fin (m + 1) ≃ Fin (n + 1)} {σ' : Fin (l + 1) ≃ Fin (m' + 1)}
    {τ' : Fin (m' + 1) ≃ Fin (n + 1)} {Φ : X.toFramed ⟶ (Framed.reindex σ).obj Y.toFramed}
    {Ψ : Y.toFramed ⟶ (Framed.reindex τ).obj Z.toFramed}
    {Φ' : X.toFramed ⟶ (Framed.reindex σ').obj Y'.toFramed}
    {Ψ' : Y'.toFramed ⟶ (Framed.reindex τ').obj Z.toFramed}
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ.1.functor)
    (hΨ : LinearGrayCat.Functor.IsWeakEquivalence Ψ.1.functor)
    (hΦ' : LinearGrayCat.Functor.IsWeakEquivalence Φ'.1.functor)
    (hΨ' : LinearGrayCat.Functor.IsWeakEquivalence Ψ'.1.functor)
    (h : σ.trans τ = σ'.trans τ') (h' : Φ.1 ≫ Ψ.1 = Φ'.1 ≫ Ψ'.1) :
    numberedMap σ Φ hΦ ≫ numberedMap τ Ψ hΨ = numberedMap σ' Φ' hΦ' ≫ numberedMap τ' Ψ' hΨ' :=
  (numberedMap_comp Φ hΦ Ψ hΨ).symm.trans
    ((numberedMap_congr h h' _ _).trans (numberedMap_comp Φ' hΦ' Ψ' hΨ'))

end SplitMultifusion

end FurtherProofs.MultifusionClassification
