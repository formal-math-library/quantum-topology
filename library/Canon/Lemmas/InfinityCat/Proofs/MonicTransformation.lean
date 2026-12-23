/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.InfinityCat.Sifted.CorepresentedProducts
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.Proofs.MonicFunctor
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# Monic functors from monic arrows

An arrow of an infinity-category is monic when composition with it is an equivalence onto path
components.  Let a functor have a transformation from a fully faithful one whose components are
monic and universal arrows.  Then it is an equivalence onto path components on mapping spaces, and
it is monic on the objects between whose values the isomorphisms lift.

## Main definition

* `InfinityCat.IsMonicArrow e`

## Main results

* `InfinityCat.isMonic_of_comp`
* `InfinityCat.isComponentEquivalence_mapSpaceMap_of_transformation`
* `InfinityCat.exists_edge_of_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open Supplements (IsComponentEquivalence)

namespace InfinityCat

open MapEdge (component)

variable {A C P S : SSet.{u}} [Quasicategory S]

/-- An arrow is *monic* if composition with it is an equivalence of mapping spaces onto path
components. -/
def IsMonicArrow {c d : S _⦋0⦌} (e : Edge c d) : Prop :=
  ∀ b : S _⦋0⦌, ∃ κ : SSet.mapSpace S b c ⟶ SSet.mapSpace S b d,
    (∀ (K : SSet.{u}) (g : K ⟶ SSet.mapSpace S b c),
      MapSpace.cls (g ≫ κ) = MapSpace.cls g ≫ constCls K e) ∧ IsComponentEquivalence κ

/-- Homotopic maps are equivalences onto path components together. -/
theorem isComponentEquivalence_of_cls_eq {X : SSet.{u}} {a b : S _⦋0⦌}
    {f g : X ⟶ SSet.mapSpace S a b} (h : MapSpace.cls f = MapSpace.cls g)
    (hg : IsComponentEquivalence g) : IsComponentEquivalence f := by
  obtain ⟨H⟩ := (MapSpace.nonempty_homotopy_iff f g).2 h
  exact Supplements.isComponentEquivalence_iff_toMetComponents.2
    (HigherCat.isWeakEquivalence_toMetComponents_of_mk_eq
      (HigherCat.HomotopyClass.mk_eq_of_homotopy H)
      (Supplements.isComponentEquivalence_iff_toMetComponents.1 hg))

omit [Quasicategory S] in
/-- An equivalence of spaces is an equivalence onto path components. -/
theorem isComponentEquivalence_of_isHomotopyEquivalence {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : InfinityFoundations.IsHomotopyEquivalence f) : IsComponentEquivalence f :=
  Supplements.isComponentEquivalence_iff_toMetComponents.2
    (IsHomotopyEquivalence.isWeakEquivalence h).toMetComponents

variable [Quasicategory C] [Quasicategory P]

/-- A functor `G` is monic on a full subcategory if its composite with a fully faithful functor is
an equivalence onto path components on the mapping spaces there and the isomorphisms between the
values of the composite lift. -/
theorem isMonic_of_comp [Quasicategory A] {i : A ⟶ C} (hi : IsFullyFaithful i) {G : C ⟶ P}
    {φ : P ⟶ S} (hφ : IsFullyFaithful φ)
    (h : ∀ x y, IsComponentEquivalence (mapSpaceMap (G ≫ φ) (i.app _ x) (i.app _ y)))
    (h' : ∀ {x y} (e : Edge ((G ≫ φ).app _ (i.app _ x)) ((G ≫ φ).app _ (i.app _ y))),
      IsInvertibleEdge e → ∃ f : Edge (i.app _ x) (i.app _ y),
        edgeClass (f.map (G ≫ φ)) = edgeClass e) : IsMonic (i ≫ G) where
  isComponentEquivalence x y := by
    refine cast (congrArg IsComponentEquivalence (mapSpaceMap_comp i G x y).symm)
      ((Supplements.IsComponentEquivalence.comp_iff ?_).2
        (isComponentEquivalence_of_isHomotopyEquivalence (isFullyFaithful_iff.1 hi x y)))
    refine (Supplements.IsComponentEquivalence.comp_iff
      (isComponentEquivalence_of_isHomotopyEquivalence (isFullyFaithful_iff.1 hφ _ _))).1 ?_
    exact cast (congrArg IsComponentEquivalence (mapSpaceMap_comp G φ _ _)) (h x y)
  exists_edge {x y} e he := by
    obtain ⟨f, hf⟩ := h' (e.map φ) (he.map φ)
    have := full_mapHomotopyCategory_of_isFullyFaithful hi.toQuasicategory
    have := faithful_mapHomotopyCategory_of_isFullyFaithful hφ.toQuasicategory
    obtain ⟨f', hf'⟩ : ∃ f' : HomotopyCategory.mk (V := (truncation 2).obj A) x ⟶
        HomotopyCategory.mk y, (mapHomotopyCategory ((truncation 2).map i)).map f' = edgeClass f :=
      Functor.map_surjective _ _
    obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq f'
    refine ⟨g, (mapHomotopyCategory ((truncation 2).map φ)).map_injective (Eq.trans ?_ hf)⟩
    exact congrArg (mapHomotopyCategory ((truncation 2).map (G ≫ φ))).map hf'

variable {R : C ⟶ S} {G : C ⟶ P} {I : P ⟶ S} (hR : IsFullyFaithful R) (α : C ⊗ Δ[1] ⟶ S)
  (α₀ : ι₀ ≫ α = R) (α₁ : ι₁ ≫ α = G ≫ I) {x y : C _⦋0⦌}
  (h₁ : IsUniversalArrow I (d := G.app _ x) (component α α₀ α₁ x))

include hR h₁

omit [Quasicategory P] in
/-- **A functor with a transformation from a fully faithful one** is an equivalence onto path
components on mapping spaces, if the components of the transformation are universal and monic
arrows. -/
theorem isComponentEquivalence_mapSpaceMap_of_transformation
    (h₂ : IsMonicArrow (component α α₀ α₁ y)) : IsComponentEquivalence (mapSpaceMap G x y) := by
  obtain ⟨φ, hφ, hφe⟩ := h₁ (G.app _ y)
  obtain ⟨κ, hκ, hκc⟩ := h₂ (R.app _ x)
  have key : MapSpace.cls (mapSpaceMap G x y ≫ φ) = MapSpace.cls (mapSpaceMap R x y ≫ κ) := by
    have hm : IsComparisonMap (G ≫ I) (component α α₀ α₁ x) y (mapSpaceMap G x y ≫ φ) := by
      obtain ⟨σ, h₂, h₀, h₁⟩ := hφ
      refine ⟨(mapSpaceMap G x y ▷ Δ[2]) ≫ σ, ?_, ?_, ?_⟩
      · rw [whisker_exchange_assoc, h₂, whiskerRight_snd_assoc]
        rfl
      · rw [whisker_exchange_assoc, h₀, ← Category.assoc, whiskerRight_mapSpaceMap_comp_eval,
          Category.assoc]
      · rw [whisker_exchange_assoc, h₁, ← Category.assoc, ← comp_whiskerRight]
        rfl
    refine ((isComparisonMap_iff _).1 hm).symm.trans ?_
    refine (constCls_component_comp_imageCls α α₀ α₁ (𝟙 (SSet.mapSpace C x y))).trans
      (Eq.trans (congrArg (· ≫ _) (MapEdge.cls_congr ?_)) (hκ _ _).symm)
    refine (congrArg (· ≫ R) (MapSpace.family_id)).trans ?_
    exact (whiskerRight_mapSpaceMap_comp_eval R x y).symm
  refine (Supplements.IsComponentEquivalence.comp_iff
    (isComponentEquivalence_of_isHomotopyEquivalence hφe)).1
      (isComponentEquivalence_of_cls_eq key ?_)
  exact (Supplements.IsComponentEquivalence.comp_iff hκc).2
    (isComponentEquivalence_of_isHomotopyEquivalence (isFullyFaithful_iff.1 hR x y))

/-- An arrow between values that comes from an arrow between the values of the fully faithful
functor comes from the source. -/
theorem exists_edge_of_transformation {e : Edge (G.app _ x) (G.app _ y)}
    {f : Edge (R.app _ x) (R.app _ y)} (h : edgeClass (component α α₀ α₁ x) ≫ edgeClass (e.map I) =
      edgeClass f ≫ edgeClass (component α α₀ α₁ y)) :
    ∃ g : Edge x y, edgeClass (g.map G) = edgeClass e := by
  have := full_mapHomotopyCategory_of_isFullyFaithful hR.toQuasicategory
  obtain ⟨f', hf'⟩ : ∃ f' : HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
      HomotopyCategory.mk y, (mapHomotopyCategory ((truncation 2).map R)).map f' = edgeClass f :=
    Functor.map_surjective _ _
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq f'
  refine ⟨g, (h₁.bijective_homMk (G.app _ y)).1 ?_⟩
  exact (homMk_component_square α α₀ α₁ g).trans ((congrArg (· ≫ _) hf').trans h.symm)

end InfinityCat
