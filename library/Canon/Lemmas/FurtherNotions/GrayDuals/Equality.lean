/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Gray.DualOperations

/-!
# Equality of operations with duals

Two systems of operations with the same cells, identities, composites of 1- and 2-morphisms and
duals are equal as soon as their other operations agree on all cells.

## Main results

* `FurtherNotions.GrayDuals.eq_of_cells`: the criterion.
-/

universe w v u u₀ uk

open DefectTQFT

namespace FurtherNotions.GrayDuals

variable {k : Type uk} [Field k] (O : GrayDualOperations.{w, v, u, u₀} k False)

/-- Operations are equal to `O` if they have the same cells, identities, composites of 1- and
2-morphisms and duals and if all other operations agree on cells. -/
theorem eq_of_cells
    {box₂ : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c},
      O.Hom₂ f f' → O.Hom₂ g g' → O.Hom₂ (O.comp₁ f g) (O.comp₁ f' g')}
    (hbox₂ : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
      (Y : O.Hom₂ g g'), box₂ X Y = O.box₂ X Y)
    {comp₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y W : O.Hom₂ f g},
      O.Hom₃ X Y →ₗ[k] O.Hom₃ Y W →ₗ[k] O.Hom₃ X W}
    (hcomp₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y W : O.Hom₂ f g} (φ : O.Hom₃ X Y)
      (ψ : O.Hom₃ Y W), comp₃ φ ψ = O.comp₃ φ ψ)
    {beside₃ : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} {X X' : O.Hom₂ f g} {Y Y' : O.Hom₂ g h},
      O.Hom₃ X X' →ₗ[k] O.Hom₃ Y Y' →ₗ[k] O.Hom₃ (O.comp₂ X Y) (O.comp₂ X' Y')}
    (hbeside₃ : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} {X X' : O.Hom₂ f g} {Y Y' : O.Hom₂ g h}
      (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y'), beside₃ φ ψ = O.hcomp₃ φ ψ)
    {box₃ : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' : O.Hom₂ f f'}
      {Y Y' : O.Hom₂ g g'}, O.Hom₃ X X' →ₗ[k] O.Hom₃ Y Y' →ₗ[k] O.Hom₃ (box₂ X Y) (box₂ X' Y')}
    (hbox₃ : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' : O.Hom₂ f f'}
      {Y Y' : O.Hom₂ g g'} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y'), HEq (box₃ φ ψ) (O.box₃ φ ψ))
    {tensorator : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
      (Y : O.Hom₂ g g'), O.Hom₃ (O.comp₂ (box₂ X (O.id₂ g)) (box₂ (O.id₂ f') Y))
        (O.comp₂ (box₂ (O.id₂ f) Y) (box₂ X (O.id₂ g')))}
    (htensorator : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
      (Y : O.Hom₂ g g'), HEq (tensorator X Y) (O.tensorator X Y))
    {zorro straight : ∀ {a b : O.Obj} (f : O.Hom₁ a b),
      O.Hom₂ (O.comp₁ f (O.id₁ b)) (O.comp₁ (O.id₁ a) f)}
    (hzorro : ∀ {a b : O.Obj} (f : O.Hom₁ a b), zorro f = O.zorro f)
    (hstraight : ∀ {a b : O.Obj} (f : O.Hom₁ a b), straight f = O.straight f)
    {triangulator : ∀ {a b : O.Obj} (f : O.Hom₁ a b), O.Hom₃ (zorro f) (straight f)}
    (htriangulator : ∀ {a b : O.Obj} (f : O.Hom₁ a b), HEq (triangulator f) (O.triangulator f))
    {exists_equiv zorro_eq straight_eq exists_duals} :
    ({ O with
        box₂, comp₃, hcomp₃ := beside₃, box₃, tensorator, exists_equiv, zorro, straight,
        triangulator, zorro_eq, straight_eq, exists_duals } :
      GrayDualOperations.{w, v, u, u₀} k False) = O := by
  obtain rfl : @box₂ = @O.box₂ := by
    funext a b c f f' g g' X Y
    exact hbox₂ X Y
  obtain rfl : @comp₃ = @O.comp₃ := by
    funext a b f g X Y W
    exact LinearMap.ext₂ hcomp₃
  obtain rfl : @beside₃ = @O.hcomp₃ := by
    funext a b f g h X X' Y Y'
    exact LinearMap.ext₂ hbeside₃
  obtain rfl : @box₃ = @O.box₃ := by
    funext a b c f f' g g' X X' Y Y'
    exact LinearMap.ext₂ fun φ ψ => eq_of_heq (hbox₃ φ ψ)
  obtain rfl : @tensorator = @O.tensorator := by
    funext a b c f f' g g' X Y
    exact eq_of_heq (htensorator X Y)
  obtain rfl : @zorro = @O.zorro := by
    funext a b f
    exact hzorro f
  obtain rfl : @straight = @O.straight := by
    funext a b f
    exact hstraight f
  obtain rfl : @triangulator = @O.triangulator := by
    funext a b f
    exact eq_of_heq (htriangulator f)
  rfl

end FurtherNotions.GrayDuals
