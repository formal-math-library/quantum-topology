import Canon.Lemmas.Links3.HigherCat.GammaExamples
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal structures of an identity functor

The one-object category whose endomorphisms are the integers is monoidal, with the addition of
endomorphisms as tensor product.  Its identity functor has a monoidal structure for every integer
`k`, whose isomorphisms of tensor products are `k`.

## Main definitions

* `Published3.IntLoop`: the category.
* `Published3.IntLoop.twist k`: the monoidal structures.
-/

namespace Published3

open CategoryTheory HigherCat SegalDiagram MonoidalCategory

/-- The one-object category of the integers, with the addition as tensor product. -/
abbrev IntLoop : Type := gammaLevel (loopGamma ℤ) 1

noncomputable instance : MonoidalCategory IntLoop :=
  monoidalCategory (segalDiagram_loopGamma ℤ)

namespace IntLoop

/-- The integer of a morphism. -/
def val {x y : IntLoop} (f : x ⟶ y) : ℤ := (show Fin 1 → ℤ from f) 0

/-- A morphism is determined by its integer. -/
theorem val_injective {x y : IntLoop} {f g : x ⟶ y} (h : val f = val g) : f = g :=
  funext (α := Fin 1) (β := fun _ => ℤ) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h

/-- The integer of a composite is the sum of the integers. -/
theorem val_comp {x y z : IntLoop} (f : x ⟶ y) (g : y ⟶ z) : val (f ≫ g) = val g + val f := rfl

/-- The integer of an identity is zero. -/
theorem val_id (x : IntLoop) : val (𝟙 x) = 0 := rfl

/-- The integer of a tensor product is the sum of the integers. -/
theorem val_tensorHom {x y x' y' : IntLoop} (f : x ⟶ y) (g : x' ⟶ y') :
    val (f ⊗ₘ g) = val f + val g :=
  congrFun (tensorFunctor_map_loopGamma (M := ℤ) (x := (x, x')) (y := (y, y')) f g) 0

/-- The tensor product with an identity on the right does not change the integer. -/
theorem val_whiskerRight {x y : IntLoop} (f : x ⟶ y) (z : IntLoop) : val (f ▷ z) = val f := by
  rw [← tensorHom_id, val_tensorHom, val_id, add_zero]

/-- The tensor product with an identity on the left does not change the integer. -/
theorem val_whiskerLeft {x y : IntLoop} (z : IntLoop) (f : x ⟶ y) : val (z ◁ f) = val f := by
  rw [← id_tensorHom, val_tensorHom, val_id, zero_add]

/-- The isomorphism given by an integer. -/
def intIso (m : ℤ) (x y : IntLoop) : x ≅ y where
  hom := show Fin 1 → ℤ from fun _ => m
  inv := show Fin 1 → ℤ from fun _ => -m
  hom_inv_id := val_injective (neg_add_cancel m)
  inv_hom_id := val_injective (add_neg_cancel m)

/-- The integer of the isomorphism given by an integer. -/
theorem val_intIso (m : ℤ) (x y : IntLoop) : val (intIso m x y).hom = m := rfl

/-- The monoidal structure of the identity functor of the one-object category of the integers whose
isomorphisms of tensor products are the integer `k`. -/
@[reducible] noncomputable def twist (k : ℤ) : (𝟭 IntLoop).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := intIso (-k) _ _
      μIso := fun x y => intIso k _ _
      μIso_hom_natural_left := fun f z => val_injective (by
        simp [val_comp, val_whiskerRight, val_intIso, add_comm])
      μIso_hom_natural_right := fun z f => val_injective (by
        simp [val_comp, val_whiskerLeft, val_intIso, add_comm])
      associativity := fun x y z => val_injective (by
        simp [val_comp, val_whiskerLeft, val_whiskerRight, val_intIso]
        omega)
      left_unitality := fun x => val_injective (by
        simp [val_comp, val_whiskerRight, val_intIso])
      right_unitality := fun x => val_injective (by
        simp [val_comp, val_whiskerLeft, val_intIso]) }

end IntLoop

end Published3
