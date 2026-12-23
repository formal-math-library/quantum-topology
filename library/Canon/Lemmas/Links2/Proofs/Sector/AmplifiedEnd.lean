/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.Basic
import Canon.Published2.Sector.Product

/-!
# Sectors and amplified endomorphisms

Two structures hold a finite set of indices and a homomorphism from an algebra to the matrices
over it: the sectors `Subfactor.Sect` and the amplified endomorphisms `Published2.AmplifiedEnd`.
A sector also carries a test of equality for its indices, which is a choice without effect.

## Main results

* `Published2.Links.Sector.equiv`: sectors are amplified endomorphisms.
* `Published2.Links.Sector.homSubmodule_eq`: the two modules of intertwiners are equal.
* `Published2.Links.Sector.homEquiv`: the morphisms of sectors are the intertwiners.
* `Published2.Links.Sector.equiv_tensorObj`, `Published2.Links.Sector.equiv_tensorUnit`: the
  products and the units agree.
-/

universe w u

open CategoryTheory

namespace Published2.Links.Sector

variable {k : Type w} [CommRing k] {N : Type u} [Ring N] [Algebra k N]

/-- The amplified endomorphism with the indices and the homomorphism of a sector. -/
abbrev toAmplifiedEnd (X : Subfactor.Sect k N) : AmplifiedEnd k N where
  index := X.J
  toHom := X.toFun

variable (k N) in
/-- **Sectors are amplified endomorphisms**: for every algebra, a sector `Subfactor.Sect` is the
same as an amplified endomorphism `Published2.AmplifiedEnd`, with the same indices and the same
homomorphism. -/
@[simps apply]
noncomputable def equiv : Subfactor.Sect k N ≃ AmplifiedEnd k N where
  toFun := toAmplifiedEnd
  invFun ρ :=
    { J := ρ.index
      decEq := Classical.decEq ρ.index
      toFun := ρ.toHom }
  left_inv X := by
    obtain @⟨J, _, d, _⟩ := X
    obtain rfl : Classical.decEq J = d := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

/-- For every two sectors, the module `Subfactor.Sect.homSubmodule` is the module of intertwiners
`Published2.AmplifiedEnd.intertwiners` of the two amplified endomorphisms. -/
theorem homSubmodule_eq (X Y : Subfactor.Sect k N) :
    X.homSubmodule Y = (toAmplifiedEnd X).intertwiners (toAmplifiedEnd Y) :=
  rfl

/-- For every two sectors, the module of morphisms `Subfactor.Sect.Hom` is the module of
intertwiners `Published2.AmplifiedEnd.intertwiners` of the two amplified endomorphisms: a morphism
is sent to its matrix. -/
def homEquiv (X Y : Subfactor.Sect k N) :
    (X ⟶ Y) ≃ₗ[k] (toAmplifiedEnd X).intertwiners (toAmplifiedEnd Y) where
  __ := Subfactor.Sect.homEquiv X Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The intertwiner of a morphism of sectors is its matrix. -/
@[simp]
theorem coe_homEquiv {X Y : Subfactor.Sect k N} (f : X ⟶ Y) :
    (homEquiv X Y f : Matrix Y.J X.J N) = f.mat :=
  rfl

/-- For every two sectors, the tensor product `Subfactor.Sect.tensorObj` is the product
`Published2.AmplifiedEnd.comp` of the two amplified endomorphisms, in the same order. -/
theorem equiv_tensorObj (X Y : Subfactor.Sect k N) :
    equiv k N (X.tensorObj Y) = (equiv k N X).comp (equiv k N Y) :=
  rfl

/-- The unit sector `Subfactor.Sect.tensorUnit` is the identity `Published2.AmplifiedEnd.id`. -/
theorem equiv_tensorUnit : equiv k N Subfactor.Sect.tensorUnit = AmplifiedEnd.id k N :=
  rfl

end Published2.Links.Sector
