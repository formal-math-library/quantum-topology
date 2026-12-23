/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Operations
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.Multilinear.Substitution

/-!
# Equivalences with a product of members

A map into the product of a family of infinity-categories is an equivalence if some of the members
together may be replaced by one infinity-category.  Further members may be added one at a time or
two at a time.

## Main results

* `InfinityCat.isEquivalence_piSSetLift_sum`
* `InfinityCat.isEquivalence_lift_empty`, `InfinityCat.isEquivalence_lift_singleton`,
  `InfinityCat.isEquivalence_lift_univ`: a product with a family with no, one or two members.
* `InfinityCat.isEquivalence_lift_of_isos`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

/-- A map into a product is an equivalence if it is one onto the product of some factors with an
infinity-category that is a product of the others. -/
theorem isEquivalence_piSSetLift_sum {ι κ : Type} {A W : SSet.{u}} {P : ι ⊕ κ → SSet.{u}}
    [∀ z, Quasicategory (P z)] (G : ∀ z, A ⟶ P z) (v : A ⟶ W) {f : ∀ i, W ⟶ P (.inl i)}
    (hf : IsEquivalence (piSSetLift f))
    (h : ∀ i, AreNaturallyEquivalent (G (.inl i)) (v ≫ f i))
    (hv : IsEquivalence (lift v (piSSetLift fun k => G (.inr k)))) :
    IsEquivalence (piSSetLift G) := by
  have : IsIso (piSSetSplit P Sum.inl Sum.inr) :=
    isIso_piSSetSplit (Sum.elim_inl_inr ▸ Function.bijective_id)
  have := hf.2.1
  refine IsEquivalence.of_comp_right (isEquivalence_of_isIso (piSSetSplit P Sum.inl Sum.inr))
    ((hv.comp (hf.whiskerRight (piSSet fun k => P (.inr k)))).of_areNaturallyEquivalent ?_)
  rw [lift_whiskerRight, piSSetSplit, comp_lift]
  exact (AreNaturallyEquivalent.piSSet_lift h).symm.lift_left _

/-- The product of isomorphisms is one. -/
theorem isIso_piSSetLift_comp {ι : Type} {P Q : ι → SSet.{u}} (e : ∀ i, P i ≅ Q i) :
    IsIso (piSSetLift fun i => piSSetProj (X := P) i ≫ (e i).hom) := by
  refine ⟨piSSetLift fun i => piSSetProj i ≫ (e i).inv, piSSet_hom_ext fun i => ?_,
    piSSet_hom_ext fun i => ?_⟩
  · calc _ = (piSSetProj (X := P) i ≫ (e i).hom) ≫ (e i).inv := rfl
      _ = _ := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · calc _ = (piSSetProj (X := Q) i ≫ (e i).inv) ≫ (e i).hom := rfl
      _ = _ := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- An isomorphism may be moved to the other side of a natural equivalence. -/
theorem areNaturallyEquivalent_comp_hom {A W X Y : SSet.{u}} (e : Y ≅ X) {y : X ⟶ Y}
    (hy : e.inv = y) {g : A ⟶ X} {h : A ⟶ W} {k : W ⟶ Y}
    (H : AreNaturallyEquivalent (g ≫ y) (h ≫ k)) : AreNaturallyEquivalent g (h ≫ k ≫ e.hom) := by
  subst hy
  simpa using H.comp_right e.hom

/-- A pair of maps is an equivalence if it is one after isomorphisms, up to an equivalence of the
second components. -/
theorem isEquivalence_lift_of_isos {A A' B B' P : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory P] (κ : A ≅ A') (κ₀ : B ≅ B') {t : A ⟶ P} {t' : A' ⟶ P} (ht : κ.hom ≫ t' = t)
    {f : A ⟶ B} {H : A' ⟶ B'} (hf : AreNaturallyEquivalent f (κ.hom ≫ H ≫ κ₀.inv))
    (h : IsEquivalence (lift t f)) : IsEquivalence (lift t' H) := by
  have : Quasicategory A' := quasicategory_of_iso κ
  have : Quasicategory B' := quasicategory_of_iso κ₀
  have : Quasicategory (P ⊗ B') := quasicategory_tensorObj _ _
  have : Quasicategory (P ⊗ B) := quasicategory_tensorObj _ _
  refine IsEquivalence.of_comp_left (isEquivalence_of_isIso κ.hom)
    (IsEquivalence.of_comp_right (isEquivalence_of_isIso (P ◁ κ₀.inv))
      (h.of_areNaturallyEquivalent ?_))
  rw [comp_lift, lift_whiskerLeft, ht, Category.assoc]
  exact hf.lift _

/-- A map into a product is an equivalence if it is one after an isomorphism of a factor. -/
theorem isEquivalence_lift_of_comp {A B B' P : SSet.{u}} [Quasicategory P] [Quasicategory B]
    {t : A ⟶ P} {g : A ⟶ B} (e : B ⟶ B') [IsIso e] (h : IsEquivalence (lift t (g ≫ e))) :
    IsEquivalence (lift t g) := by
  have := quasicategory_tensorObj P B
  refine IsEquivalence.of_comp_right (isEquivalence_of_isIso (P ◁ e)) ?_
  rwa [lift_whiskerLeft]

variable {A P : SSet.{u}} [Quasicategory P] {t : A ⟶ P}

/-- Without further members a map into a product is the map to the first factor. -/
theorem isEquivalence_lift_empty (ht : IsEquivalence t) {ι : Type}
    {X : {b // b ∈ (∅ : Set ι)} → SSet.{u}} (g : ∀ b, A ⟶ X b) :
    IsEquivalence (lift t (piSSetLift g)) := by
  have : IsIso (fst P (piSSet X)) :=
    ⟨lift (𝟙 P) (piSSetLift fun b => b.2.elim), CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (piSSet_hom_ext fun b => b.2.elim), lift_fst _ _⟩
  have : Quasicategory (P ⊗ piSSet X) := quasicategory_of_iso (asIso (fst P (piSSet X))).symm
  refine IsEquivalence.of_comp_right (isEquivalence_of_isIso (fst P (piSSet X))) ?_
  rwa [lift_fst]

/-- A map into the product with a family with one member. -/
theorem isEquivalence_lift_singleton {ι : Type} {a : ι} {X : {b // b ∈ ({a} : Set ι)} → SSet.{u}}
    [∀ b, Quasicategory (X b)] {g : ∀ b, A ⟶ X b} (h : IsEquivalence (lift t (g ⟨a, rfl⟩))) :
    IsEquivalence (lift t (piSSetLift g)) := by
  have : IsIso (piSSetProj (X := X) ⟨a, rfl⟩) :=
    ⟨piSSetLift fun b => match b with
      | ⟨_, rfl⟩ => 𝟙 _,
    piSSet_hom_ext fun b => match b with
      | ⟨_, rfl⟩ => rfl, rfl⟩
  refine isEquivalence_lift_of_comp (piSSetProj ⟨a, rfl⟩) ?_
  rwa [piSSetLift_proj]

/-- A map into the product with a family with two members. -/
theorem isEquivalence_lift_univ {X : {b : Fin 2 // b ∈ Set.univ} → SSet.{u}}
    [∀ b, Quasicategory (X b)] {g : ∀ b, A ⟶ X b}
    (h : IsEquivalence (lift t (lift (g ⟨0, trivial⟩) (g ⟨1, trivial⟩)))) :
    IsEquivalence (lift t (piSSetLift g)) := by
  have : IsIso (lift (piSSetProj (X := X) ⟨0, trivial⟩) (piSSetProj ⟨1, trivial⟩)) :=
    ⟨piSSetLift fun b => match b with
      | ⟨0, _⟩ => fst _ _
      | ⟨1, _⟩ => snd _ _,
    piSSet_hom_ext fun b => match b with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl, rfl⟩
  refine isEquivalence_lift_of_comp
    (lift (piSSetProj (X := X) ⟨0, trivial⟩) (piSSetProj ⟨1, trivial⟩)) ?_
  rwa [comp_lift, piSSetLift_proj, piSSetLift_proj]

end InfinityCat
