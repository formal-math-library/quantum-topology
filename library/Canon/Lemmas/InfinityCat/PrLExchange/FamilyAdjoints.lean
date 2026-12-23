/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Products
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.InfinityCat.CartesianProduct.Proofs.Segal
import Canon.Lemmas.InfinityCat.PiAdjunction
import Canon.Lemmas.InfinityCat.PrLExchange.FoldUniversal

/-!
# Right adjoints between families of presentable infinity-categories

Let a functor between two families of presentable infinity-categories be given by its components,
and let these have right adjoints that keep small colimits.  Then the functor has a right adjoint,
and functors that preserve colimits in each variable still do so after it.

## Main results

* `InfinityCat.exists_adjunction_piSSet`
* `InfinityCat.PrLTensor.exists_rightAdjoint`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)

noncomputable section

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

attribute [local instance] InfinityCat.Adjunction.quasicategory_obj in
/-- Adjunctions can be moved along equivalences. -/
theorem exists_adjunction_of_equivalences {X X' Y Y' : SSet.QCat.{u}} {E : X ⟶ Y}
    (hE : IsEquivalence E.hom) {E' : X' ⟶ Y'} (hE' : IsEquivalence E'.hom) {F : Y ⟶ Y'} {G : Y' ⟶ Y}
    (adj : Bicategory.Adjunction F G) (hG : SSet.PreservesSmallColimits.{w} G.hom) :
    ∃ (D : X ⟶ X') (B : X' ⟶ X), Nonempty (Bicategory.Adjunction D B) ∧
      SSet.PreservesSmallColimits.{w} B.hom ∧
      AreNaturallyEquivalent (D.hom ≫ E'.hom) (E.hom ≫ F.hom) := by
  obtain ⟨-, -, I', -, h₂'⟩ := id hE'
  let D : X ⟶ X' := ObjectProperty.homMk (E.hom ≫ F.hom ≫ I')
  have hD : AreNaturallyEquivalent (D.hom ≫ E'.hom) (E.hom ≫ F.hom) := by
    have := h₂'.comp_left (E.hom ≫ F.hom)
    rw [Category.comp_id] at this
    simpa [D] using this
  obtain ⟨B, hB, hB'⟩ := exists_rightAdjoint_square D
    ((Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj⟩).some hE hE' hD
  exact ⟨D, B, (Adjunction.nonempty_iff_bicategory _ _).1 hB,
    preservesSmallColimits_of_comp_isEquivalence hE
      ((preservesSmallColimits_iff_of_areNaturallyEquivalent hB').2
        (PresentableObj.preservesSmallColimits_comp hE'.preservesSmallColimits hG)), hD⟩

section Pi

variable {K : Type} {X X' : K → SSet.QCat.{u}}

/-- The product of a family of infinity-categories. -/
abbrev piSSetQCat (X : K → SSet.QCat.{u}) : SSet.QCat.{u} :=
  ⟨piSSet fun k => (X k).obj, have := fun k => (X k).property; inferInstance⟩

/-- The functor of products with given components. -/
abbrev piSSetMap (G : ∀ k, X k ⟶ X' k) : piSSetQCat X ⟶ piSSetQCat X' :=
  ObjectProperty.homMk (piSSetLift fun k => piSSetProj k ≫ (G k).hom)

/-- **A functor between products has a right adjoint if its components do.** -/
theorem exists_adjunction_piSSet {D : piSSetQCat X ⟶ piSSetQCat X'} {F : ∀ k, X k ⟶ X' k}
    (hD : ∀ k, AreNaturallyEquivalent (D.hom ≫ piSSetProj k) (piSSetProj k ≫ (F k).hom))
    {G : ∀ k, X' k ⟶ X k} (adj : ∀ k, Bicategory.Adjunction (F k) (G k)) :
    Nonempty (Bicategory.Adjunction D (piSSetMap G)) := by
  have hX k := (X k).property
  have hX' k := (X' k).property
  have iso (Z : K → SSet.QCat.{u}) :
      IsIso (Pi.lift fun k => piSSetProj (X := fun k => (Z k).obj) k) :=
    isIso_pi_lift_of_bijective _ _ (fun d x y h => funext h) fun d z => ⟨z, fun k => rfl⟩
  let Θ (Z : K → SSet.QCat.{u}) : piSSetQCat Z ⟶ piQCat Z :=
    ObjectProperty.homMk (Pi.lift fun k => piSSetProj k)
  have hΘ Z : IsEquivalence (Θ Z).hom :=
    have : IsIso (Θ Z).hom := iso Z
    have := (piSSetQCat Z).property
    isEquivalence_of_isIso _
  obtain ⟨a⟩ := Adjunction.nonempty_pi fun k =>
    ((Adjunction.nonempty_iff_bicategory _ _).2 ⟨adj k⟩).some
  have h : AreNaturallyEquivalent (D.hom ≫ (Θ X').hom) ((Θ X).hom ≫ (piMap F).hom) := by
    have e₁ : D.hom ≫ (Θ X').hom = Pi.lift fun k => D.hom ≫ piSSetProj k :=
      Pi.hom_ext _ _ fun k => by simp [Θ]
    have e₂ : (Θ X).hom ≫ (piMap F).hom = Pi.lift fun k => piSSetProj k ≫ (F k).hom :=
      Pi.hom_ext _ _ fun k => by simp [Θ, piMap]
    rw [e₁, e₂]
    exact .pi_lift hD
  obtain ⟨T, ⟨b⟩, hT⟩ := exists_rightAdjoint_square D a (hΘ X) (hΘ X') h
  have e : (Θ X').hom ≫ (piMap G).hom = (piSSetMap G).hom ≫ (Θ X).hom :=
    Pi.hom_ext _ _ fun k => by simp [Θ, piMap, piSSetLift_proj]
  rw [e] at hT
  have : IsIso (Θ X).hom := iso X
  have h' := hT.comp_right (inv (Θ X).hom)
  rw [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.comp_id] at h'
  obtain ⟨i⟩ := nonempty_iso_of_areNaturallyEquivalent h'
  obtain ⟨b⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨b⟩
  exact b.nonempty_of_isoRight i

variable [DecidableEq K]

/-- Functors that keep small colimits may be applied to each variable. -/
theorem PreservesColimitsSeparately.comp_piSSetMap {E : SSet.{u}}
    {H : piSSet (fun k => (X k).obj) ⟶ E} (hH : PreservesColimitsSeparately.{w} H)
    {G : ∀ k, X' k ⟶ X k} (hG : ∀ k, SSet.PreservesSmallColimits.{w} (G k).hom) :
    PreservesColimitsSeparately.{w} ((piSSetMap G).hom ≫ H) := fun i v => by
  have e : piSSetInsert i v ≫ (piSSetMap G).hom =
      (G i).hom ≫ piSSetInsert i fun k hk => (G k).hom.app _ (v k hk) := by
    refine piSSet_hom_ext fun k => ?_
    have h₀ : (piSSetMap G).hom ≫ piSSetProj k = piSSetProj k ≫ (G k).hom := rfl
    rw [Category.assoc, Category.assoc, h₀, ← Category.assoc]
    by_cases hk : k = i
    · subst hk
      rw [piSSetInsert_proj_self, piSSetInsert_proj_self, Category.id_comp, Category.comp_id]
    · rw [piSSetInsert_proj_of_ne i v hk, piSSetInsert_proj_of_ne i _ hk, const_comp, comp_const]
  rw [← Category.assoc, e, Category.assoc]
  exact PresentableObj.preservesSmallColimits_comp (hG i) (hH i _)

/-- **A functor between families has a right adjoint** if its components do: it keeps functors that
preserve colimits in each variable. -/
theorem exists_rightAdjoint_piSSet {Y Y' : K → SSet.QCat.{u}} {E : ∀ k, X k ⟶ Y k}
    (hE : ∀ k, IsEquivalence (E k).hom) {E' : ∀ k, X' k ⟶ Y' k}
    (hE' : ∀ k, IsEquivalence (E' k).hom) {d : piSSetQCat X ⟶ piSSetQCat X'}
    {ρ : ∀ k, piSSetQCat X ⟶ Y k}
    (hρ : ∀ k, AreNaturallyEquivalent (ρ k).hom (piSSetProj k ≫ (E k).hom))
    {ρ' : ∀ k, piSSetQCat X' ⟶ Y' k}
    (hρ' : ∀ k, AreNaturallyEquivalent (ρ' k).hom (piSSetProj k ≫ (E' k).hom))
    {F : ∀ k, Y k ⟶ Y' k}
    (h : ∀ k, AreNaturallyEquivalent (d.hom ≫ (ρ' k).hom) ((ρ k).hom ≫ (F k).hom))
    {G : ∀ k, Y' k ⟶ Y k} (adj : ∀ k, Bicategory.Adjunction (F k) (G k))
    (hG : ∀ k, SSet.PreservesSmallColimits.{w} (G k).hom) :
    ∃ T : piSSetQCat X' ⟶ piSSetQCat X, Nonempty (Bicategory.Adjunction d T) ∧
      ∀ {Z : SSet.QCat.{u}} {H : piSSetQCat X ⟶ Z},
        PreservesColimitsSeparately.{w} (X := fun k => (X k).obj) H.hom →
          PreservesColimitsSeparately.{w} (X := fun k => (X' k).obj) (T ≫ H).hom := by
  have hY' k := (Y' k).property
  choose D B hB hBp hD using fun k => exists_adjunction_of_equivalences (hE k) (hE' k)
    (adj k) (hG k)
  obtain ⟨T⟩ := exists_adjunction_piSSet (D := d) (F := D) (fun k => by
    refine .of_comp_isEquivalence (hE' k) ?_
    have a₁ := ((hρ' k).comp_left d.hom).symm.trans ((h k).trans ((hρ k).comp_right (F k).hom))
    have a₂ := ((hD k).comp_left (piSSetProj (X := fun k => (X k).obj) k)).symm
    simp only [Category.assoc] at a₁ a₂ ⊢
    exact a₁.trans a₂) fun k => (hB k).some
  exact ⟨piSSetMap B, ⟨T⟩, fun hH => hH.comp_piSSetMap hBp⟩

end Pi

namespace PrLTensor

variable {x x' : PrLTensor.{w, w + 1} _⦋0⦌} {n : ℕ}

/-- **A functor between families has a right adjoint** if its components have ones that keep small
colimits, and the right adjoint keeps them in each variable. -/
theorem exists_rightAdjoint (hx : proj.app _ x = NFin.pt n) (hx' : proj.app _ x' = NFin.pt n)
    {d : CatInfty.obj (toCatInfty.app _ x) ⟶ CatInfty.obj (toCatInfty.app _ x')}
    {y y' : Fin n → PrLTensor.{w, w + 1} _⦋0⦌} {r : ∀ j, Edge x (y j)} {r' : ∀ j, Edge x' (y' j)}
    (hr : ∀ j, proj.app _ (r j).edge = (NFin.rho n j).edge ∧ IsCoCartesianEdge proj (r j).edge)
    (hr' : ∀ j, proj.app _ (r' j).edge = (NFin.rho n j).edge ∧ IsCoCartesianEdge proj (r' j).edge)
    {F : ∀ j, CatInfty.obj (toCatInfty.app _ (y j)) ⟶ CatInfty.obj (toCatInfty.app _ (y' j))}
    (h : ∀ j, AreNaturallyEquivalent (d.hom ≫ (CatInfty.functor ((r' j).map toCatInfty)).hom)
      ((CatInfty.functor ((r j).map toCatInfty)).hom ≫ (F j).hom))
    {G : ∀ j, CatInfty.obj (toCatInfty.app _ (y' j)) ⟶ CatInfty.obj (toCatInfty.app _ (y j))}
    (adj : ∀ j, Bicategory.Adjunction (F j) (G j))
    (hG : ∀ j, SSet.PreservesSmallColimits.{w} (G j).hom) :
    ∃ T : CatInfty.obj (toCatInfty.app _ x') ⟶ CatInfty.obj (toCatInfty.app _ x),
      Nonempty (Bicategory.Adjunction d T) ∧ ∀ {E : SSet.QCat.{w + 1}}
        {H : CatInfty.obj (toCatInfty.app _ x) ⟶ E}, IsMulti x E H → IsMulti x' E (T ≫ H) := by
  obtain ⟨⟨k, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf x
  obtain ⟨⟨k', C'⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf x'
  obtain rfl : k = n := congrArg (fun v : NFin.{w + 2} _⦋0⦌ => (nerveEquiv v).card) hx
  obtain rfl : k' = k := congrArg (fun v : NFin.{w + 2} _⦋0⦌ => (nerveEquiv v).card) hx'
  choose E hE hF using fun j => exists_isEquivalence_of_rho (r j) (hr j).2 j (hr j).1 j rfl
  choose E' hE' hF' using fun j => exists_isEquivalence_of_rho (r' j) (hr' j).2 j (hr' j).1 j rfl
  exact exists_rightAdjoint_piSSet (X := fun j => ⟨(C j).carrier, inferInstance⟩)
    (X' := fun j => ⟨(C' j).carrier, inferInstance⟩) (E := fun j => ObjectProperty.homMk (E j)) hE
    (E' := fun j => ObjectProperty.homMk (E' j)) hE' hF hF' h adj hG

end PrLTensor

end InfinityCat

end
