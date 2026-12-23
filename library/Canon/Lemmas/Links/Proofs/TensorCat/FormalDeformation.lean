import Canon.Other.Proofs.Category.Fusion.Deformation
import Canon.TensorCat.Deformation

/-!
# Formal deformations of monoidal categories

The formal power series with morphisms of a preadditive category `C` as coefficients are the
morphisms of two categories on the objects of `C`, `Canon.FormalSeriesCat C` and
`TensorCat.FormalExt C`.  The two have the same composition, so their isomorphisms are the same
(`isoEquiv`).  Hence the formal deformations of a monoidal category that are written in the one
are those that are written in the other, with the same trivial deformation and the same
equivalences.

## Main definitions

* `Published.Links.FormalDeformation.equiv`: the bijection of the two kinds of formal deformations.

## Main results

* `Published.Links.FormalDeformation.assoc_equiv_hom`, `leftUnitor_equiv_hom`,
  `rightUnitor_equiv_hom`: it keeps the constraints.
* `Published.Links.FormalDeformation.equiv_trivial`: the trivial deformations correspond.
* `Published.Links.FormalDeformation.isEquivalent_equiv_iff`: equivalent deformations correspond.
-/

open CategoryTheory MonoidalCategory

namespace Published.Links.FormalDeformation

universe v u

section Series

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The isomorphisms of `X` with `Y` in the category of series `Canon.FormalSeriesCat C` are those
in the category of series `TensorCat.FormalExt C`. -/
def isoEquiv (X Y : C) : (Canon.FormalSeriesCat.of X ≅ Canon.FormalSeriesCat.of Y) ≃
    (TensorCat.FormalExt.of X ≅ TensorCat.FormalExt.of Y) where
  toFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  invFun e := ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection `isoEquiv` keeps the coefficients of a series. -/
theorem isoEquiv_hom {X Y : C} (e : Canon.FormalSeriesCat.of X ≅ Canon.FormalSeriesCat.of Y)
    (n : ℕ) : (isoEquiv X Y e).hom n = Canon.FormalSeriesCat.coeff e.hom n := rfl

/-- The bijections `isoEquiv` carry composites to composites. -/
theorem isoEquiv_trans {X Y Z : C} (e : Canon.FormalSeriesCat.of X ≅ Canon.FormalSeriesCat.of Y)
    (f : Canon.FormalSeriesCat.of Y ≅ Canon.FormalSeriesCat.of Z) :
    isoEquiv X Z (e ≪≫ f) = isoEquiv X Y e ≪≫ isoEquiv Y Z f := rfl

end Series

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- **The formal deformations agree**: the formal deformations `Canon.FormalDeformation` of a
preadditive monoidal category are its formal deformations `TensorCat.FormalDeformation`, with the
same associativity and unit constraints. -/
def equiv : Canon.FormalDeformation C ≃ TensorCat.FormalDeformation C where
  toFun D :=
    { assoc X Y Z := isoEquiv _ _ (D.associator X Y Z)
      assoc_zero := D.associator_coeff_zero
      assoc_naturality := D.associator_naturality
      leftUnitor X := isoEquiv _ _ (D.leftUnitor X)
      leftUnitor_zero := D.leftUnitor_coeff_zero
      leftUnitor_naturality := D.leftUnitor_naturality
      rightUnitor X := isoEquiv _ _ (D.rightUnitor X)
      rightUnitor_zero := D.rightUnitor_coeff_zero
      rightUnitor_naturality := D.rightUnitor_naturality
      pentagon := D.pentagon
      triangle := D.triangle }
  invFun D :=
    { associator X Y Z := (isoEquiv _ _).symm (D.assoc X Y Z)
      leftUnitor X := (isoEquiv _ _).symm (D.leftUnitor X)
      rightUnitor X := (isoEquiv _ _).symm (D.rightUnitor X)
      associator_coeff_zero := D.assoc_zero
      leftUnitor_coeff_zero := D.leftUnitor_zero
      rightUnitor_coeff_zero := D.rightUnitor_zero
      associator_naturality := D.assoc_naturality
      leftUnitor_naturality := D.leftUnitor_naturality
      rightUnitor_naturality := D.rightUnitor_naturality
      pentagon := D.pentagon
      triangle := D.triangle }
  left_inv _ := rfl
  right_inv _ := rfl

variable (D D' : Canon.FormalDeformation C)

/-- The bijection `equiv` keeps the associativity constraint, coefficient by coefficient. -/
theorem assoc_equiv_hom (X Y Z : C) (n : ℕ) :
    ((equiv D).assoc X Y Z).hom n = Canon.FormalSeriesCat.coeff (D.associator X Y Z).hom n := rfl

/-- The bijection `equiv` keeps the left unit constraint, coefficient by coefficient. -/
theorem leftUnitor_equiv_hom (X : C) (n : ℕ) :
    ((equiv D).leftUnitor X).hom n = Canon.FormalSeriesCat.coeff (D.leftUnitor X).hom n := rfl

/-- The bijection `equiv` keeps the right unit constraint, coefficient by coefficient. -/
theorem rightUnitor_equiv_hom (X : C) (n : ℕ) :
    ((equiv D).rightUnitor X).hom n = Canon.FormalSeriesCat.coeff (D.rightUnitor X).hom n := rfl

/-- **The trivial deformations agree**: the bijection `equiv` carries
`Canon.FormalDeformation.trivial` to `TensorCat.FormalDeformation.trivial`. -/
theorem equiv_trivial :
    equiv (Canon.FormalDeformation.trivial C) = TensorCat.FormalDeformation.trivial C := rfl

/-- **Equivalent deformations agree**: two formal deformations are equivalent in the sense of
`Canon.FormalDeformation.IsEquivalent` exactly when the corresponding ones are equivalent in the
sense of `TensorCat.FormalDeformation.IsEquivalent`. -/
theorem isEquivalent_equiv_iff :
    TensorCat.FormalDeformation.IsEquivalent (equiv D) (equiv D') ↔
      Canon.FormalDeformation.IsEquivalent D D' := by
  constructor
  · rintro ⟨μ, ε, hμ, hε, hn, ha, hl, hr⟩
    exact ⟨⟨fun X Y => (isoEquiv _ _).symm (μ X Y), (isoEquiv _ _).symm ε, hμ, hε, hn, ha, hl, hr⟩⟩
  · rintro ⟨E⟩
    exact ⟨fun X Y => isoEquiv _ _ (E.μ X Y), isoEquiv _ _ E.ε, E.μ_coeff_zero, E.ε_coeff_zero,
      E.μ_naturality, E.associativity, E.left_unitality, E.right_unitality⟩

end Published.Links.FormalDeformation
