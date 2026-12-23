/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedMap
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.CutArc
import Canon.Lemmas.TensorCat.EquivariantObject
import Canon.Lemmas.TensorCat.Equivariantization

/-!
# An arc of any colour in the torus

In the torus two coupons are joined by an arc. It can be coloured by an equivariant object `V` of
degree `1`, and the coupons by equivariant morphisms `v : 𝟙 ⟶ V` and `w : V ⟶ 𝟙`.

## Main definitions

* `FurtherTheory.GraphHQFT.strandGraph`: this coloured graph.

## Main results

* `FurtherTheory.GraphHQFT.signedIso_comp_mate`: duals of morphisms over an element of the group.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The isomorphisms of the duals commute with duals of morphisms. -/
theorem signedIso_comp_mate (F : C ⥤ C) [F.Monoidal] {X Y X' Y' : C} {f : X ≅ F.obj Y}
    {f' : X' ≅ F.obj Y'} {m : X' ⟶ X} {n : Y' ⟶ Y} (h : m ≫ f.hom = f'.hom ≫ F.map n) :
    (signedIso F f (rfl : false = false)).hom ≫ F.map (mate n) =
      mate m ≫ (signedIso F f' (rfl : false = false)).hom := by
  let _ := Functor.Monoidal.mapExactPairing F Y' (Y'ᘁ : C)
  let _ := exactPairingCongrLeft (Y := F.obj (Y'ᘁ : C)) f'
  have key {g : (Xᘁ : C) ⟶ F.obj (Yᘁ : C)} {g' : (X'ᘁ : C) ⟶ F.obj (Y'ᘁ : C)}
      (hg : (g ⊗ₘ f.hom) ≫ μ F (Yᘁ : C) Y ≫ F.map (ε_ Y (Yᘁ : C)) ≫ η F = ε_ X (Xᘁ : C))
      (hg' : (g' ⊗ₘ f'.hom) ≫ μ F (Y'ᘁ : C) Y' ≫ F.map (ε_ Y' (Y'ᘁ : C)) ≫ η F =
        ε_ X' (X'ᘁ : C)) :
      (g ≫ F.map (nᘁ : (Yᘁ : C) ⟶ (Y'ᘁ : C))) ▷ X' ≫ F.obj (Y'ᘁ : C) ◁ f'.hom ≫
          μ F (Y'ᘁ : C) Y' ≫ F.map (ε_ Y' (Y'ᘁ : C)) ≫ η F =
        ((mᘁ : (Xᘁ : C) ⟶ (X'ᘁ : C)) ≫ g') ▷ X' ≫ F.obj (Y'ᘁ : C) ◁ f'.hom ≫
          μ F (Y'ᘁ : C) Y' ≫ F.map (ε_ Y' (Y'ᘁ : C)) ≫ η F := by
    rw [MonoidalCategory.tensorHom_def, Category.assoc] at hg'
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, hg', rightAdjointMate_comp_evaluation,
      ← hg, ← whisker_exchange_assoc, μ_natural_left_assoc, ← F.map_comp_assoc,
      rightAdjointMate_comp_evaluation, F.map_comp_assoc, ← μ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← h, MonoidalCategory.whiskerLeft_comp_assoc,
      MonoidalCategory.tensorHom_def, Category.assoc, whisker_exchange_assoc]
  apply RibbonCategory.whiskerRight_evaluation_injective (Y := X') (Y' := F.obj (Y'ᘁ : C))
  exact key (signedIso_false F f rfl) (signedIso_false F f' rfl)

section Equivariant

open Equivariant

variable {G : Type w'} [Group G] {T : GroupAction G C} {V : Equivariant T}
  (v : 𝟙_ (Equivariant T) ⟶ V) (w : V ⟶ 𝟙_ (Equivariant T)) (g : G)

omit [RightRigidCategory C] in
theorem Equivariant.comp_u_inv : v.1 ≫ (V.u g).inv = ε (T.F g) ≫ (T.F g).map v.1 := by
  rw [Iso.comp_inv_eq, Category.assoc, v.2 g, tensorUnit_u_hom]
  simp

omit [RightRigidCategory C] in
theorem Equivariant.comp_ε : w.1 ≫ ε (T.F g) = (V.u g).inv ≫ (T.F g).map w.1 := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← w.2 g, Category.assoc, tensorUnit_u_hom]
  simp

/-- The morphisms `v` and `w` and their duals are equivariant. -/
theorem toUnit_comp_signedIso : ∀ e : Bool, toUnit v.1 w.1 e ≫
    (signedIso (T.F g) (X := 𝟙_ C) (Y := 𝟙_ C) (Functor.Monoidal.εIso _) (rfl : e = e)).hom =
      (signedIso (T.F g) (V.u g).symm (rfl : e = e)).hom ≫ (T.F g).map (toUnit v.1 w.1 e)
  | true => Equivariant.comp_ε w g
  | false => (signedIso_comp_mate _ (Equivariant.comp_u_inv v g)).symm

end Equivariant

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  [Preadditive C] [Linear k C] {S : BraidedGCrossed k G C}

omit [RightRigidCategory C] [Preadditive C] [Linear k C] in
theorem Equivariant.u_one {T : GroupAction G C} (V : Equivariant T) :
    V.u 1 = T.unitIso.app V.obj :=
  Iso.ext (EquivariantObject.u_one ((EquivariantObject.equivalenceEquivariant T).functor.obj V))

open TorusPlexus Equivariant

variable (φ : FundamentalGroup.Concat X x ≃* G) {f : C(TorusCobordism.Torus, X)}
  (hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x)

/-- Two coupons in the torus joined by an arc: the arc has the colour `V`, an equivariant object of
degree `1`, and the coupons have the colours `v` and `w`. -/
def strandGraph {V : Equivariant S.action} (hV : S.grading.component 1 V.obj)
    (v : 𝟙_ (Equivariant S.action) ⟶ V) (w : V ⟶ 𝟙_ (Equivariant S.action)) :
    ColouredXGraph S φ where
  toXGraph := gGraph f hf
  colouring :=
    { colour := fun _ => V.obj
      colour_mem := fun γ =>
        (GGraph.degree_eq_one φ (presentation f hf).map f (fun _ => rfl) γ) ▸ hV
      iso := fun _ _ _ _ a _ => (V.u a).symm
      iso_refl := fun _ _ _ => congrArg Iso.symm (Equivariant.u_one V)
      iso_trans := fun _ _ _ _ _ a b _ _ _ _ _ _ => Iso.ext <| by
        have h := V.comm a b
        simp only [Iso.symm_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
        rw [Iso.eq_inv_comp, Iso.comp_inv_eq, Category.assoc, ← h, ← Functor.map_comp_assoc,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
      hom := fun {_ c} _ => ends v.1 w.1 c
      hom_natural := fun {_ _ c} _ _ _ _ g _ => by
        match c with
        | (0 : Fin 2) =>
          change (v.1 ≫ (ρ_ V.obj).inv) ≫ ((V.u g).inv ⊗ₘ ε (S.action.F g)) ≫
            μ (S.action.F g) V.obj (𝟙_ C) =
              ε (S.action.F g) ≫ (S.action.F g).map (v.1 ≫ (ρ_ V.obj).inv)
          rw [Functor.map_comp, ← Category.assoc (ε _), ← comp_u_inv v g,
            ← right_unitality_inv]
          simp [MonoidalCategory.tensorHom_def]
        | (1 : Fin 2) =>
          change ((ρ_ V.obj).hom ≫ w.1) ≫ ε (S.action.F g) =
            (((V.u g).inv ⊗ₘ ε (S.action.F g)) ≫ μ (S.action.F g) V.obj (𝟙_ C)) ≫
              (S.action.F g).map ((ρ_ V.obj).hom ≫ w.1)
          rw [Functor.map_comp, Category.assoc, comp_ε w g]
          simp [MonoidalCategory.tensorHom_def] }

end FurtherTheory.GraphHQFT
