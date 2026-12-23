/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Labels

/-!
# Labels of the halves of a triangle

A triangle with labels on its sides is cut from its first corner or its last one to the middle of
the opposite side.

## Main definitions

* `FurtherTheorems.GraphHQFT.cutSide`: the number of the side that is cut.
* `FurtherTheorems.GraphHQFT.Region.halfLabel`: the labels on the sides of a half.
* `FurtherTheorems.GraphHQFT.Region.halfWeight`: the weight of the tetrahedron between a triangle and
  its halves.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum

universe w w' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The number of the side that is cut. -/
def cutSide (front : Bool) : Fin 3 :=
  bif front then 0 else 2

namespace Region

/-- The labels on the sides of a half of a triangle with the labels `L`: the halves of the side that
is cut have the labels `u`, and the cut has the label `z`. -/
def halfLabel {A : Type*} (front : Bool) (L : Fin 3 → A) (u : Bool → A) (z : A) :
    ∀ _upper : Bool, Fin 3 → A
  | false => bif front then ![u false, z, L 2] else ![z, L 1, u false]
  | true => bif front then ![u true, L 1, z] else ![L 0, z, u true]

/-- **The weight of the tetrahedron between a triangle and its halves**, for the state `s` of the
triangle, the states `r` of the halves and the state `t` of the side that is cut. -/
def halfWeight {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
    (R : Reps k γ) (front pos : Bool) (L : Fin 3 → R.Label) (u : Bool → R.Label) (z : R.Label)
    (s t : ℕ) (r : Bool → ℕ) : k :=
  bif front then
    (if pos then R.gp else R.gn) (L 2) z (u false) (u true) (L 0) (L 1) t (r true) s (r false)
  else (if pos then R.gp else R.gn) (u false) (L 2) (u true) (L 0) z (L 1) (r true) s (r false) t

end Region

end FurtherTheorems.GraphHQFT

end
