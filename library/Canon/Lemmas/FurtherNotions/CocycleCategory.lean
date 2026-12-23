/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.Ring

/-!
# The categorical group of a 3-cocycle

The objects are the elements of a group `G`, the tensor product is the multiplication, and every
object has the automorphism group `M`.  The unitors are identities and the associator is a
normalised 3-cocycle, so it need not be an identity although the tensor product of objects is
associative.
-/

namespace FurtherNotions

open CategoryTheory groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

/-- The elements of a group as the objects of the categorical group of a 3-cocycle. -/
structure CocycleCategory {ω : G → G → G → M} (hω : IsNormalizedMulCocycle₃ ω) where
  /-- The element. -/
  of : G

namespace CocycleCategory

variable {ω : G → G → G → M} {hω : IsNormalizedMulCocycle₃ ω}

/-- The morphisms between equal elements are labelled by `M`. -/
@[ext]
structure Hom (a b : CocycleCategory hω) where
  /-- The label. -/
  label : M
  /-- The elements are equal. -/
  eq : a.of = b.of

@[simps]
instance : Category (CocycleCategory hω) where
  Hom := Hom
  id _ := ⟨1, rfl⟩
  comp f g := ⟨f.label * g.label, f.eq.trans g.eq⟩
  id_comp _ := Hom.ext (one_mul _)
  comp_id _ := Hom.ext (mul_one _)
  assoc _ _ _ := Hom.ext (mul_assoc _ _ _)

/-- The isomorphism of equal elements with a given label. -/
@[simps]
def isoMk {a b : CocycleCategory hω} (x : M) (h : a.of = b.of) : a ≅ b where
  hom := ⟨x, h⟩
  inv := ⟨x⁻¹, h.symm⟩
  hom_inv_id := Hom.ext (mul_inv_cancel x)
  inv_hom_id := Hom.ext (inv_mul_cancel x)

instance : MonoidalCategory (CocycleCategory hω) where
  tensorObj a b := ⟨a.of * b.of⟩
  tensorHom f g := ⟨f.label * g.label, congrArg₂ (· * ·) f.eq g.eq⟩
  whiskerLeft a _ _ f := ⟨f.label, congrArg (a.of * ·) f.eq⟩
  whiskerRight f a := ⟨f.label, congrArg (· * a.of) f.eq⟩
  tensorUnit := ⟨1⟩
  associator a b c := isoMk (ω a.of b.of c.of) (mul_assoc _ _ _)
  leftUnitor a := isoMk 1 (one_mul a.of)
  rightUnitor a := isoMk 1 (mul_one a.of)
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := Hom.ext (mul_one 1)
  tensorHom_comp_tensorHom _ _ _ _ := Hom.ext (mul_mul_mul_comm _ _ _ _)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f g h := Hom.ext (by simp [f.eq, g.eq, h.eq, mul_comm, mul_left_comm])
  leftUnitor_naturality _ := Hom.ext (by simp)
  rightUnitor_naturality _ := Hom.ext (by simp)
  pentagon a b c d := Hom.ext
    ((mul_assoc _ _ _).symm.trans (hω.1 a.of b.of c.of d.of).symm)
  triangle a b := Hom.ext (by simp [hω.2])

end CocycleCategory

/-- The product of three elements of a commutative ring is a 3-cocycle of its additive group. -/
theorem isNormalizedMulCocycle₃_product (R : Type*) [CommRing R] :
    IsNormalizedMulCocycle₃ fun a b c : Multiplicative R =>
      Multiplicative.ofAdd (a.toAdd * b.toAdd * c.toAdd) :=
  ⟨fun _ _ _ _ => congrArg Multiplicative.ofAdd (by simp only [toAdd_mul, toAdd_ofAdd]; ring),
    fun _ _ => congrArg Multiplicative.ofAdd (by simp)⟩

end FurtherNotions
