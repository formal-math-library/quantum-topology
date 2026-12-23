/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso
import Canon.Lemmas.StringNet.LoopUnit

/-!
# Graphs coloured by the unit object

A `G`-graph whose map extends over the graph can be coloured by the unit object.

## Main definitions

* `FurtherTheory.GraphHQFT.tensorUnit`, `FurtherTheory.GraphHQFT.signedUnit`: tensor products and
  duals of the unit object are isomorphic to it.
* `FurtherTheory.GraphHQFT.unitGraph`: the graph with the colour of the unit object on its arcs and
  scalars on its coupons.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Unit

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D]

/-- A tensor product of objects isomorphic to the unit object. -/
def tensorUnit : ∀ {n : ℕ} {A : Fin n → D}, (∀ l, A l ≅ 𝟙_ D) → (tensorObj A ≅ 𝟙_ D)
  | 0, _, _ => .refl _
  | _ + 1, _, u => (u 0 ⊗ᵢ tensorUnit fun l => u l.succ) ≪≫ λ_ (𝟙_ D)

/-- The unit object with a sign is isomorphic to the unit object. -/
def signedUnit [RightRigidCategory D] : ∀ b : Bool, signed b (𝟙_ D) ≅ 𝟙_ D
  | true => .refl _
  | false => StringNet.unitDualIso D

end Unit

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (F : C ⥤ C)
  [F.Monoidal]

omit [RightRigidCategory C] in
theorem tensorHom_ε_comp_μ : (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ C) (𝟙_ C) =
    (λ_ (𝟙_ C)).hom ≫ ε F ≫ F.map (λ_ (𝟙_ C)).inv := by
  rw [← left_unitality_inv, MonoidalCategory.tensorHom_def', Category.assoc,
    leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]

/-- The canonical isomorphism of the unit object, and of its dual, with their images. -/
theorem signedIso_unit : ∀ b : Bool,
    (signedIso F (X := 𝟙_ C) (Y := 𝟙_ C) (Functor.Monoidal.εIso F) (rfl : b = b)).hom =
      (signedUnit b).hom ≫ ε F ≫ F.map (signedUnit b).inv
  | true => by
    change ε F = 𝟙 _ ≫ ε F ≫ F.map (𝟙 _)
    simp
  | false => by
    refine signedIso_eq _ _ _ _ ?_
    let u : StringNet.unitDual C ≅ 𝟙_ C := StringNet.unitDualIso C
    have h : u.hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = ε_ (𝟙_ C) (StringNet.unitDual C) :=
      StringNet.unitDualIso_hom_whiskerRight_comp
    calc
      _ = (u.hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ε F ⊗ₘ ε F) ≫ (F.map u.inv ⊗ₘ F.map (𝟙 (𝟙_ C))) ≫
          μ F (StringNet.unitDual C) (𝟙_ C) ≫ F.map (ε_ (𝟙_ C) (StringNet.unitDual C)) ≫ η F := by
        simp only [tensorHom_comp_tensorHom_assoc, F.map_id, Category.comp_id, Category.id_comp]
        rfl
      _ = u.hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
        rw [← h, μ_natural_assoc, reassoc_of% tensorHom_ε_comp_μ]
        have h' : (λ_ (𝟙_ C)).inv ≫ (u.inv ⊗ₘ 𝟙 (𝟙_ C)) ≫ u.hom ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _ := by
          rw [tensorHom_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
            Category.id_comp, ← unitors_equal, Iso.inv_hom_id]
        rw [← F.map_comp_assoc, ← F.map_comp_assoc, Category.assoc, h', F.map_id, Category.id_comp,
          Functor.Monoidal.ε_η, Category.comp_id, tensorHom_id]
      _ = _ := by
        rw [unitors_equal]
        exact h

/-- The canonical isomorphism of a product of unit objects and their duals with its image. -/
theorem tensorIso_unit : ∀ {n : ℕ} (e : Fin n → Bool),
    (tensorIso F (X := fun i => signed (e i) (𝟙_ C)) (Y := fun i => signed (e i) (𝟙_ C)) rfl
      fun _ => signedIso F (Functor.Monoidal.εIso F) rfl).hom =
        (tensorUnit fun i => signedUnit (e i)).hom ≫ ε F ≫
          F.map (tensorUnit fun i => signedUnit (e i)).inv
  | 0, _ => by
    change ε F = 𝟙 _ ≫ ε F ≫ F.map (𝟙 _)
    simp
  | n + 1, e => by
    have h := tensorIso_unit fun i => e i.succ
    refine (congrArg₂ (fun f g => (f ⊗ₘ g) ≫ μ F _ _) (signedIso_unit F (e 0)) h).trans ?_
    change _ = (((signedUnit (e 0)).hom ⊗ₘ (tensorUnit fun i => signedUnit (e i.succ)).hom) ≫
      (λ_ (𝟙_ C)).hom) ≫ ε F ≫ F.map ((λ_ (𝟙_ C)).inv ≫
        ((signedUnit (e 0)).inv ⊗ₘ (tensorUnit fun i => signedUnit (e i.succ)).inv))
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      μ_natural, reassoc_of% tensorHom_ε_comp_μ, F.map_comp, Category.assoc]

end Functor

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C)

theorem smul_comp_unit (g : G) {A B : C} (t : A ≅ 𝟙_ C) (t' : B ≅ 𝟙_ C) (a : k) :
    (a • (t.hom ≫ t'.inv)) ≫ t'.hom ≫ ε (S.action.F g) ≫ (S.action.F g).map t'.inv =
      (t.hom ≫ ε (S.action.F g) ≫ (S.action.F g).map t.inv) ≫
        (S.action.F g).map (a • (t.hom ≫ t'.inv)) := by
  rw [S.map_smul, Functor.map_comp]
  simp

variable [RightRigidCategory C] (φ : FundamentalGroup.Concat X x ≃* G)

/-- A `G`-graph whose arcs have the degree `1`, with the colour of the unit object on its arcs and
scalars on its coupons. -/
def unitGraph (P : GGraph X x)
    (hP : ∀ {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)), GGraph.degree φ γ = 1)
    (a : Fin P.graph.coupons → k) : ColouredXGraph S φ where
  toXGraph := P
  colouring :=
    { colour := fun _ => 𝟙_ C
      colour_mem := fun γ => hP γ ▸ S.grading.unit_mem
      iso := fun _ _ _ _ a _ => Functor.Monoidal.εIso (S.action.F a)
      iso_refl := fun _ _ _ => Iso.ext <| ((Iso.eq_comp_inv (S.action.unitIso.app (𝟙_ C))).2
        (NatTrans.IsMonoidal.unit (τ := S.action.unitIso.hom))).trans (Category.id_comp _)
      iso_trans := fun _ _ _ _ _ a b _ _ _ _ _ _ => Iso.ext <| by
        have h := NatTrans.IsMonoidal.unit (τ := (S.action.γ a b).hom)
        rw [Functor.LaxMonoidal.comp_ε, Category.assoc] at h
        exact h.symm
      hom := fun {_ c} _ => a c •
        ((tensorUnit fun i => signedUnit (((P.graph.legs c false).get i).2 != false)).hom ≫
          (tensorUnit fun i => signedUnit (((P.graph.legs c true).get i).2 != true)).inv)
      hom_natural := fun {_ _ c} _ _ _ _ g _ => by
        have h (top : Bool) := tensorIso_unit (S.action.F g) fun i =>
          ((P.graph.legs c top).get i).2 != top
        exact (congrArg (_ ≫ ·) (h true)).trans
          ((smul_comp_unit S g _ _ _).trans (congrArg (· ≫ _) (h false)).symm) }

end FurtherTheory.GraphHQFT
end
