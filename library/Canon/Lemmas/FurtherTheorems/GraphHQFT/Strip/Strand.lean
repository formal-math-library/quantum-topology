/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheorems.GraphHQFT.StateSum

/-!
# Strands between the two sides of a strip

A strand runs along a strip from the middle of an arc to a coupon.  On either side of it are two
triangles, and they have a common diagonal.  The vector of the strand is put together from the
vectors of both sides, which depend on the diagonals, and from the way of the strand behind the face
in front of the strip.

## Main definitions

* `FurtherTheory.GraphHQFT.strand`: the vector of a strand.
* `FurtherTheory.GraphHQFT.sideVec`, `sideCovec`: the vectors of its left and of its right side.
* `FurtherTheory.GraphHQFT.halfStrand`: the vector for the objects and states on both sides.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

universe w v u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Strand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B L R L' R' U V : C}

/-- **A strand between its two sides**, `l` and `r`.  It passes behind `A` by `κ`. -/
def strand (l : L' ⟶ A ⊗ L ⊗ B) (y : L ⟶ V ⊗ R) (κ : A ⊗ V ⟶ U ⊗ A) (r : A ⊗ R ⊗ B ⟶ R') :
    L' ⟶ U ⊗ R' :=
  l ≫ A ◁ y ▷ B ≫ A ◁ (α_ V R B).hom ≫ (α_ A V (R ⊗ B)).inv ≫ κ ▷ (R ⊗ B) ≫
    (α_ U A (R ⊗ B)).hom ≫ U ◁ r

end Strand

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- **The vector of the left side of a strand.**  The object `L'` is on the side of the triangles
next to the coupon, `L` on the one next to the middle of the arc, `A` and `B` are in front of the
strip and behind it, and `d` is on the diagonal, which rises or falls.  The triangle next to the
coupon is in the state `s true` and the other one in the state `s false`. -/
def sideVec (rises : Bool) (L' d A L B : C) (s : Bool → ℕ) : L' ⟶ A ⊗ L ⊗ B :=
  match rises with
  | true => vec k L' (A ⊗ d) (s true) ≫ A ◁ vec k d (L ⊗ B) (s false)
  | false => vec k L' (d ⊗ B) (s true) ≫ vec k d (A ⊗ L) (s false) ▷ B ≫ (α_ A L B).hom

/-- **The dual vector of the right side of a strand**, in the same notation. -/
def sideCovec (rises : Bool) (R' d A R B : C) (s : Bool → ℕ) : A ⊗ R ⊗ B ⟶ R' :=
  match rises with
  | true => A ◁ covec k d (R ⊗ B) (s false) ≫ covec k R' (A ⊗ d) (s true)
  | false => (α_ A R B).inv ≫ covec k d (A ⊗ R) (s false) ▷ B ≫ covec k R' (d ⊗ B) (s true)

section Pass

variable {k} {A B L R L' R' U V : C} (y : L ⟶ V ⊗ R) (κ : A ⊗ V ⟶ U ⊗ A) (d d' : C)
  (s : Bool → Bool → ℕ)

/-- If both diagonals rise, a strand passes a face behind it and then one in front of it. -/
theorem strand_true : strand (sideVec k true L' d A L B fun near => s near true) y κ
    (sideCovec k true R' d' A R B fun near => s near false) =
      passFront k (passBack k B y d d' (s false)) L' R' (s true) κ := by
  simp only [strand, sideVec, sideCovec, passFront, passBack, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]

/-- If both diagonals fall, a strand passes a face in front of it and then one behind it. -/
theorem strand_false : strand (sideVec k false L' d A L B fun near => s near true) y κ
    (sideCovec k false R' d' A R B fun near => s near false) =
      passBack k B (passFront k y d d' (s false) κ) L' R' (s true) := by
  simp only [strand, sideVec, sideCovec, passFront, passBack, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 2
  simp

end Pass

/-- **The vector of a strand** where the diagonal on the left rises if `ρ true` and the one on the
right if `ρ false`.  The objects `ob near o i` are on the edges of the triangles opposite the vertex
`i`, seen from the side `o`, and the triangles are in the states `s near o`.  In its middle the arc
has the vectors `y`, and it passes behind a face by `κ`. -/
def halfStrand {U V : C} (y : ∀ L R : C, L ⟶ V ⊗ R) (κ : ∀ A : C, A ⊗ V ⟶ U ⊗ A)
    (ρ : Bool → Bool) (ob : Bool → Bool → Fin 3 → C) (s : Bool → Bool → ℕ) :
    ob true true 1 ⟶ U ⊗ ob true false 1 :=
  let A := ob (ρ true) true 0
  let B := ob (!ρ true) true 2
  strand (sideVec k (ρ true) (ob true true 1) (ob false true 1) A (ob false true (bif ρ true then 0
    else 2)) B fun near => s near true) (y _ _) (κ A) (sideCovec k (ρ false) (ob true false 1)
      (ob false false 1) A (ob false false (bif ρ false then 0 else 2)) B fun near => s near false)

end FurtherTheory.GraphHQFT

end
