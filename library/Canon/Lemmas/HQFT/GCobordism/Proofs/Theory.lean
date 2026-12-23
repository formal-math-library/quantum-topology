/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.GCobordism.Proofs.Duality
import Canon.Lemmas.HQFT.GCobordism.Proofs.SurfaceIsotopy

/-!
# The homotopy quantum field theory of a symmetric monoidal functor

A symmetric strong monoidal functor from `Cob^G` to modules satisfies Turaev's axioms of a homotopy
quantum field theory.

## Main definitions

* `HQFT.GCob.toHQFT F`: the theory of the functor `F`.
-/

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v w w'

noncomputable section

namespace HQFT.GCob

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x} {k : Type w'} [CommRing k]

/-- X-homeomorphisms that are isotopic have the same mapping cylinder. -/
theorem cyl_eq_of_isotopic {M N : XManifold.{0} X x 2} {f g : M.XHomeomorph N} (h : f.Isotopic g) :
    (cyl f.toHomotopy : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy) = cyl g.toHomotopy := by
  obtain ⟨C, rfl, rfl⟩ := h.exists_cylinder
  have h1 : ofXCobordism N.cylinderCobordism = 𝟙 (of N.toHomotopy : GCob E) :=
    hom_cylinder (M := N) fun _ => rfl
  exact (Category.comp_id _).symm.trans ((congrArg _ h1.symm).trans (cyl_comp_cylinder C))

/-- **The homotopy quantum field theory of a symmetric monoidal functor** on `G`-cobordisms. -/
def toHQFT (F : GCob E ⥤ ModuleCat.{w'} k) [F.Braided] : HQFT.{0} X x 2 k where
  space M := F.obj (of M.toHomotopy)
  act f := (F.mapIso (isoMk f.toHomotopy)).toLinearEquiv
  τ W := (F.map (ofXCobordism W)).hom
  projective M := (finite_projective_obj F M).2
  finite M := (finite_projective_obj F M).1
  act_comp f g h e := LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom
    ((congrArg F.map ((congrArg cyl (HomotopyXManifold.XHomeomorph.ext_apply e)).trans
      (cyl_comp_cyl _ _).symm)).trans (F.map_comp _ _)))
  act_isotopic f g h := LinearEquiv.toLinearMap_injective (congrArg ModuleCat.Hom.hom
    (congrArg F.map (cyl_eq_of_isotopic h)))
  tensorIso D := (Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (join D)).symm.toLinearEquiv
  tensorIso_natural D D' f g h hi hj := by
    refine congrArg ModuleCat.Hom.hom (?_ : F.map (cyl h.toHomotopy) ≫ F.map (join D').inv ≫
      δ F _ _ = (F.map (join D).inv ≫ δ F _ _) ≫
        (F.map (cyl f.toHomotopy) ⊗ₘ F.map (cyl g.toHomotopy)))
    have e : cyl h.toHomotopy ≫ (join D').inv =
        (join (E := E) D).inv ≫ (cyl f.toHomotopy ⊗ₘ cyl g.toHomotopy) := by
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
      _ ◁ (F.map (unitIso _ hN).inv ≫ η F)) ≫ (ρ_ _).hom = F.map (isoMk e.toHomotopy).inv)
    have j : (join D).inv ≫ _ ◁ (unitIso _ hN).inv ≫ (ρ_ _).hom =
        (isoMk (E := E) e.toHomotopy).inv := by
      rw [← cancel_epi (join D).hom, ← cancel_epi (_ ◁ (unitIso _ hN).hom), Iso.hom_inv_id_assoc,
        whiskerLeft_hom_inv_assoc, ← Category.assoc, Iso.eq_comp_inv]
      exact (join_unit_right D hN e he).symm
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, δ_natural_right_assoc]
    rw [← j]
    simp
  tensorIso_unit_left D hM e he := by
    refine congrArg ModuleCat.Hom.hom (?_ : ((F.map (join D).inv ≫ δ F _ _) ≫
      (F.map (unitIso _ hM).inv ≫ η F) ▷ _) ≫ (λ_ _).hom = F.map (isoMk e.toHomotopy).inv)
    have j : (join D).inv ≫ (unitIso _ hM).inv ▷ _ ≫ (λ_ _).hom =
        (isoMk (E := E) e.toHomotopy).inv := by
      rw [← cancel_epi (join D).hom, ← cancel_epi ((unitIso _ hM).hom ▷ _), Iso.hom_inv_id_assoc,
        hom_inv_whiskerRight_assoc, ← Category.assoc, Iso.eq_comp_inv]
      exact (join_unit_left D hM e he).symm
    simp only [comp_whiskerRight, Category.assoc, δ_natural_left_assoc]
    rw [← j]
    simp
  τ_natural D := congrArg ModuleCat.Hom.hom ((F.map_comp _ _).symm.trans
    ((congrArg F.map (cyl_comp_ofXCobordism D)).trans (F.map_comp _ _)))
  τ_disjointUnion D := by
    refine congrArg ModuleCat.Hom.hom (?_ : F.map (ofXCobordism _) ≫ F.map (join D.base₁).inv ≫
      δ F _ _ = (F.map (join D.base₀).inv ≫ δ F _ _) ≫
        (F.map (ofXCobordism _) ⊗ₘ F.map (ofXCobordism _)))
    have e : ofXCobordism _ ≫ (join D.base₁).inv =
        (join (E := E) D.base₀).inv ≫ (ofXCobordism _ ⊗ₘ ofXCobordism _) := by
      rw [Iso.comp_inv_eq, Category.assoc, tensor_ofXCobordism D, Iso.inv_hom_id_assoc]
    rw [Category.assoc, δ_natural, ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp,
      e]
  τ_gluing f D := by
    refine congrArg ModuleCat.Hom.hom (?_ : F.map (cyl D.base₀.toHomotopy) ≫
      F.map (ofXCobordism _) = ((F.map (ofXCobordism _) ≫ F.map (cyl f.toHomotopy)) ≫
        F.map (ofXCobordism _)) ≫ F.map (cyl D.base₁.toHomotopy))
    simp only [← F.map_comp, Category.assoc, cyl_comp_gluing f D]
  τ_cylinder C := congrArg ModuleCat.Hom.hom ((F.map_comp _ _).symm.trans
    (congrArg F.map (cyl_comp_cylinder C)))
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ := congrArg ModuleCat.Hom.hom ((F.map_comp _ _).symm.trans
    ((congrArg F.map (cyl_comp_homotopy hg he₀ he₁)).trans (F.map_comp _ _)))

end HQFT.GCob

end
