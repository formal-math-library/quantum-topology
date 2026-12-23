/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Gray.DualOperations

/-!
# Operations compared with those of a linear Gray category with duals

The operations of a linear Gray category with duals are compared with given ones cell by cell: the
cells correspond, and the operations on them agree along this correspondence.  Proofs about given
operations transport the laws of the Gray category with duals along a comparison.

## Main definitions

* `FurtherNotions.GrayDuals.Comparison`: a linear Gray category with duals and a correspondence of its
  cells with those of given operations.

## Main results

* `FurtherNotions.GrayDuals.nonempty_comparison`: operations that form a linear Gray category with duals
  have a comparison.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT

namespace FurtherNotions.GrayDuals

/-- A linear Gray category with duals whose cells correspond to those of the operations `O`, such
that the operations agree along this correspondence. -/
structure Comparison {k : Type uk} [Field k] (O : GrayDualOperations.{w, v, u, u₀} k False) extends
    GrayOperations.Realisation O.toGrayOperations where
  /-- The duals of the Gray category. -/
  duals : G.Duals
  map_sharp : ∀ {a b : O.Obj} (f : O.Hom₁ a b), e₁ (O.sharp f) = duals.sharp (e₁ f)
  map_dagger : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g),
    e₂ (O.dagger X) = (duals.pivotal _ _).dual (e₂ X)
  map_ev : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g),
    HEq (e₃ (O.ev X)) ((duals.pivotal _ _).adj (e₂ X)).counit
  map_coev : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g),
    HEq (e₃ (O.coev X)) ((duals.pivotal _ _).adj (e₂ X)).unit
  map_fold : ∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (e₂ (O.fold f)) (duals.fold (e₁ f))
  map_zorro : ∀ {a b : O.Obj} (f : O.Hom₁ a b),
    HEq (e₂ (O.zorro f)) (G.zorro duals.pivotal duals.sharp duals.fold duals.sharp_sharp (e₁ f))
  map_straight : ∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (e₂ (O.straight f)) (𝟙 (e₁ f))
  map_triangulator : ∀ {a b : O.Obj} (f : O.Hom₁ a b),
    HEq (e₃ (O.triangulator f)) (duals.triangulator (e₁ f)).hom

variable {k : Type uk} [Field k]

/-- The straight 2-morphism of a 1-morphism is its identity, with other ends. -/
theorem straight_heq (G : GrayCategory.{w, v, u, u₀}) {a b : G.Obj} (f : G.Hom a b) :
    HEq (eqToHom ((obj_id G f).trans (id_obj G f).symm)) (𝟙 f) :=
  (eqToHom_heq_id_dom _ _ _).trans (congr_arg_heq (fun x : G.Hom a b => 𝟙 x) (obj_id G f))

/-- A linear Gray category with duals is compared with its own operations. -/
def self (T : GrayDualOperations.Realisation.{w, v, u, u₀} k) : Comparison T.operations where
  G := T.G
  preadditive := T.preadditive
  linear := T.linear
  e₀ := Equiv.refl _
  e₁ := Equiv.refl _
  e₂ := Equiv.refl _
  e₃ := LinearEquiv.refl _ _
  map_id₁ _ := rfl
  map_comp₁ _ _ := rfl
  map_id₂ _ := rfl
  map_comp₂ _ _ := rfl
  map_box₂ _ _ := HEq.rfl
  map_id₃ _ := rfl
  map_comp₃ _ _ := rfl
  map_hcomp₃ _ _ := HEq.rfl
  map_box₃ _ _ := HEq.rfl
  map_tensorator _ _ := (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  duals := T.duals
  map_sharp _ := rfl
  map_dagger _ := rfl
  map_ev _ := HEq.rfl
  map_coev _ := HEq.rfl
  map_fold _ := HEq.rfl
  map_zorro _ := HEq.rfl
  map_straight f := straight_heq T.G f
  map_triangulator _ := HEq.rfl

/-- Operations that form a linear Gray category with duals are compared with those of one. -/
theorem nonempty_comparison {O : GrayDualOperations.{w, v, u, u₀} k False}
    (h : O.IsLinearGrayCategoryWithDuals) : Nonempty (Comparison O) := by
  obtain ⟨T, rfl⟩ := h
  exact ⟨self T⟩

end FurtherNotions.GrayDuals
