/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.WeightedGCobordism.Proofs.Relations
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian

/-!
# The theory with gluing anomaly of a symmetric monoidal functor

A symmetric strong monoidal functor from extended `G`-surfaces and weighted `G`-cobordisms to
modules satisfies the axioms of a homotopy quantum field theory with gluing anomaly.

## Main definitions

* `HQFT.WeightedGCob.toExtendedHQFT F`: the theory of the functor `F`.
-/

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Published2
  DefectTQFT

universe v w w'

noncomputable section

namespace HQFT.WeightedGCob

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x} {k : Type w'} [CommRing k]

/-- A weight can be chosen so that a composite has the weight zero. -/
theorem exists_weight_comp_eq_zero {M N L : WeightedGCob E} (f : M ⟶ N) (g : N.bare ⟶ L.bare) :
    ∃ n : ℤ, Hom.weight (f ≫ (⟨g, n⟩ : N ⟶ L)) = 0 := by
  let d := ExtendedSurface.gluingDefect (Hom.toSurface f) (Hom.toSurface (⟨g, 0⟩ : Hom N L))
  refine ⟨d - Hom.weight f, ?_⟩
  change Hom.weight f + (d - Hom.weight f) - d = 0
  ring

/-- Every extended X-surface has a dual. -/
theorem exists_snake (M : ExtendedXSurface X x) :
    ∃ (B : WeightedGCob E) (c : 𝟙_ (WeightedGCob E) ⟶ B ⊗ of M)
      (e : of M ⊗ B ⟶ 𝟙_ (WeightedGCob E)),
      of M ◁ c ≫ (α_ _ B _).inv ≫ e ▷ of M = (ρ_ _).hom ≫ (λ_ _).inv := by
  obtain ⟨B, c, e, h⟩ := GCob.exists_snake (E := E) M.toXManifold
  obtain ⟨L, hL⟩ := ExtendedSurface.exists_isLagrangianB (HomotopyXManifold.surface B)
  let A : WeightedGCob E := ⟨B, L, hL⟩
  let u : 𝟙_ (WeightedGCob E) ⟶ A ⊗ of M := ⟨c, 0⟩
  let g : ((of M ⊗ A) ⊗ of M).bare ⟶ (𝟙_ (WeightedGCob E) ⊗ of M).bare := GCob.union e (𝟙 _)
  obtain ⟨n, hn⟩ := exists_weight_comp_eq_zero (of M ◁ u ≫ (α_ (of M) A (of M)).inv) g
  let v : of M ⊗ A ⟶ 𝟙_ (WeightedGCob E) := ⟨e, n⟩
  have hv : v ▷ of M = ⟨g, n⟩ := Hom.ext rfl (add_zero n)
  refine ⟨A, u, v, ?_⟩
  have hr : IsStrict ((ρ_ (of M : WeightedGCob E)).hom ≫ (λ_ (of M)).inv) :=
    (respects_sumEmpty _).isStrict.comp (respects_emptySum _).symm.isStrict
  rw [hv, ← Category.assoc]
  exact Hom.ext ((Category.assoc _ _ _).trans h) (hn.trans hr.weight_eq_zero.symm)

/-- **The theory with gluing anomaly of a symmetric monoidal functor** on weighted
`G`-cobordisms. -/
def toExtendedHQFT (F : WeightedGCob E ⥤ ModuleCat.{w'} k) [F.Braided] : ExtendedHQFT X x k where
  space M := F.obj (of M)
  act f := (F.mapIso (ofIso f)).toLinearEquiv
  τ W := (F.map (ofCobordism W)).hom
  finite M := by
    obtain ⟨B, c, e, h⟩ := exists_snake (E := E) M
    exact (ModuleCat.finite_projective_of_snake _ _ (F.map_snake h)).1
  act_comp f g h e := LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom
    ((congrArg F.map (ofIso_trans e)).trans (F.map_comp _ _)))
  act_isotopic f g h := LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom
    (congrArg F.map (ofIso_eq_of_isotopic h)))
  tensorIso D := (Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (join D)).symm.toLinearEquiv
  tensorIso_natural D D' f g h hi hj := by
    refine congrArg ModuleCat.Hom.hom (?_ : F.map (ofIso h).hom ≫ F.map (join D').inv ≫
      δ F _ _ = (F.map (join D).inv ≫ δ F _ _) ≫ (F.map (ofIso f).hom ⊗ₘ F.map (ofIso g).hom))
    have e : (ofIso h).hom ≫ (join D').inv =
        (join (E := E) D).inv ≫ ((ofIso f).hom ⊗ₘ (ofIso g).hom) := by
      rw [Iso.comp_inv_eq, Category.assoc, join_natural D D' f g h hi hj, Iso.inv_hom_id_assoc]
    rw [Category.assoc, δ_natural, ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp,
      e]
  tensorIso_swap D D' hi hj := by
    refine congrArg ModuleCat.Hom.hom (?_ : F.map (join D').inv ≫ δ F _ _ =
      (F.map (join D).inv ≫ δ F _ _) ≫ (β_ _ _).hom)
    have e : (join D').inv = (join (E := E) D).inv ≫ (β_ _ _).hom := by
      rw [Iso.eq_inv_comp, ← join_swap D D' hi hj, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e, F.map_comp, F.map_braiding]
    simp
  tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ := by
    refine congrArg ModuleCat.Hom.hom (?_ : ((F.map (join D₂).inv ≫ δ F _ _) ≫
      (F.map (join D₁).inv ≫ δ F _ _) ▷ _) ≫ (α_ _ _ _).hom =
        (F.map (join E₂).inv ≫ δ F _ _) ≫ _ ◁ (F.map (join E₁).inv ≫ δ F _ _))
    have j := join_join (E := E) D₁ D₂ E₁ E₂ h₁ h₂ h₃
    have e : (join D₂).inv ≫ (join D₁).inv ▷ _ ≫ (α_ _ _ _).hom =
        (join (E := E) E₂).inv ≫ _ ◁ (join E₁).inv := by
      rw [← cancel_epi (join D₂).hom, ← cancel_epi ((join D₁).hom ▷ _), Iso.hom_inv_id_assoc,
        hom_inv_whiskerRight_assoc, reassoc_of% j, Iso.hom_inv_id_assoc, whiskerLeft_hom_inv,
        Category.comp_id]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      δ_natural_left_assoc, δ_natural_right_assoc, Functor.OplaxMonoidal.associativity]
    simp only [← F.map_comp_assoc, e]
  unitIso M hM := (Functor.Monoidal.εIso F ≪≫ F.mapIso (unitIso M hM)).symm.toLinearEquiv
  tensorIso_unit_right D hN e he := by
    refine congrArg ModuleCat.Hom.hom (?_ : ((F.map (join D).inv ≫ δ F _ _) ≫
      _ ◁ (F.map (unitIso _ hN).inv ≫ η F)) ≫ (ρ_ _).hom = F.map (ofIso e).inv)
    have j : (join D).inv ≫ _ ◁ (unitIso _ hN).inv ≫ (ρ_ _).hom = (ofIso (E := E) e).inv := by
      rw [← cancel_epi (join D).hom, ← cancel_epi (_ ◁ (unitIso _ hN).hom), Iso.hom_inv_id_assoc,
        whiskerLeft_hom_inv_assoc, ← Category.assoc, Iso.eq_comp_inv]
      exact (join_unit_right D hN e he).symm
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, δ_natural_right_assoc]
    rw [← j]
    simp
  tensorIso_unit_left D hM e he := by
    refine congrArg ModuleCat.Hom.hom (?_ : ((F.map (join D).inv ≫ δ F _ _) ≫
      (F.map (unitIso _ hM).inv ≫ η F) ▷ _) ≫ (λ_ _).hom = F.map (ofIso e).inv)
    have j : (join D).inv ≫ (unitIso _ hM).inv ▷ _ ≫ (λ_ _).hom = (ofIso (E := E) e).inv := by
      rw [← cancel_epi (join D).hom, ← cancel_epi ((unitIso _ hM).hom ▷ _), Iso.hom_inv_id_assoc,
        hom_inv_whiskerRight_assoc, ← Category.assoc, Iso.eq_comp_inv]
      exact (join_unit_left D hM e he).symm
    simp only [comp_whiskerRight, Category.assoc, δ_natural_left_assoc]
    rw [← j]
    simp
  τ_natural D := congrArg ModuleCat.Hom.hom ((F.map_comp _ _).symm.trans
    ((congrArg F.map (ofIso_comp_ofCobordism D)).trans (F.map_comp _ _)))
  τ_disjointUnion D D₀ D₁ h₀ h₁ hw := by
    refine congrArg ModuleCat.Hom.hom (?_ : F.map (ofCobordism _) ≫ F.map (join D₁).inv ≫
      δ F _ _ = (F.map (join D₀).inv ≫ δ F _ _) ≫ (F.map (ofCobordism _) ⊗ₘ F.map (ofCobordism _)))
    have e : ofCobordism _ ≫ (join D₁).inv =
        (join (E := E) D₀).inv ≫ (ofCobordism _ ⊗ₘ ofCobordism _) := by
      rw [Iso.comp_inv_eq, Category.assoc, tensor_ofCobordism D D₀ D₁ h₀ h₁ hw,
        Iso.inv_hom_id_assoc]
    rw [Category.assoc, δ_natural, ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp,
      e]
  τ_gluing f D e₀ e₁ h₀ h₁ h := by
    refine congrArg ModuleCat.Hom.hom (?_ : F.map (ofIso e₀).hom ≫ F.map (ofCobordism _) =
      ((F.map (ofCobordism _) ≫ F.map (ofIso f).hom) ≫ F.map (ofCobordism _)) ≫
        F.map (ofIso e₁).hom)
    simp only [← F.map_comp, Category.assoc, ofIso_comp_gluing h₀ h₁ h]
  τ_cylinder C e₀ e₁ h₀ h₁ hw := congrArg ModuleCat.Hom.hom ((F.map_comp _ _).symm.trans
    (congrArg F.map (ofIso_comp_cylinder C h₀ h₁ hw)))
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ := congrArg ModuleCat.Hom.hom ((F.map_comp _ _).symm.trans
    ((congrArg F.map (ofIso_comp_homotopy hg he₀ he₁)).trans (F.map_comp _ _)))

end HQFT.WeightedGCob

end
