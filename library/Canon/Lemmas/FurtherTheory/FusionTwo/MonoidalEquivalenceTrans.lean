import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA2
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Bicategory.LiftPseudofunctor
import Canon.Lemmas.Bicategory.Whitehead

/-!
# Monoidal equivalence is transitive

The composite of two monoidal equivalences of linear monoidal 2-categories is one.

## Main results

* `FurtherTheory.areMonoidallyEquivalent_trans`: transitivity.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory HigherFusion

namespace FurtherTheory

variable {k : Type w} [Field k]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [∀ a b : B', Preadditive (a ⟶ b)]
  [∀ a b : B', Linear k (a ⟶ b)]
  {B'' : Type u₃} [Bicategory.{w₃, v₃} B''] [∀ a b : B'', Preadditive (a ⟶ b)]
  [∀ a b : B'', Linear k (a ⟶ b)]

/-- The composite of two equivalences of linear 2-categories is one. -/
theorem isLinearBiequivalence_comp {F : B ⥤ᵖ B'} {G : B' ⥤ᵖ B''}
    (hF : IsLinearBiequivalence k F) (hG : IsLinearBiequivalence k G) :
    IsLinearBiequivalence k (F.comp G) := by
  obtain ⟨hFo, hFm⟩ := hF.isEquivalence.isBiequivalence
  obtain ⟨hGo, hGm⟩ := hG.isEquivalence.isBiequivalence
  refine ⟨⟨fun a b => ?_, fun a b => ?_⟩,
    Pseudofunctor.IsBiequivalence.isEquivalence _ ⟨fun c => ?_, fun a b => ?_⟩⟩
  · have := hF.isLinear.additive a b
    have := hG.isLinear.additive (F.obj a) (F.obj b)
    exact inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).Additive
  · have := hF.isLinear.linear a b
    have := hG.isLinear.linear (F.obj a) (F.obj b)
    exact inferInstanceAs
      (Functor.Linear k (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)))
  · obtain ⟨b, ⟨e⟩⟩ := hGo c
    obtain ⟨a, ⟨e'⟩⟩ := hFo b
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := (isEquivalence_map G ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩).comp
      (⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩ : Bicategory.IsEquivalence e.hom)
    exact ⟨a, ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩⟩
  · have := hFm a b
    have := hGm (F.obj a) (F.obj b)
    exact inferInstanceAs (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence

/-- **Monoidal equivalence of linear monoidal 2-categories is transitive.** -/
theorem areMonoidallyEquivalent_trans {MB : MonoidalBicategory B} {MB' : MonoidalBicategory B'}
    {MB'' : MonoidalBicategory B''} (h : AreMonoidallyEquivalent k MB MB')
    (h' : AreMonoidallyEquivalent k MB' MB'') : AreMonoidallyEquivalent k MB MB'' := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨K, hK⟩ := h'
  exact ⟨MonoidalHomomorphism.ofData
      (SymBicatComp.compMonoidal H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData)
      (MonoidalHomomorphismData.compMonoidal_hta1 _ _ H.hta1 K.hta1)
      (MonoidalHomomorphismData.compMonoidal_hta2 _ _ H.hta2 K.hta2),
    isLinearBiequivalence_comp hH hK⟩

end FurtherTheory
