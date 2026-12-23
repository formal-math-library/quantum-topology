/-
The coupons of the lift of a vertex of a tetrahedron.
-/
import Canon.Lemmas.Pivotal.Braided
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.MonoidalComp

/-!
# The local model of the lift of a vertex at a tetrahedron

Lifting a vertex `v` of an ordered tetrahedron creates one strand at each edge at `v` and one
coupon over each triangle at `v`. Bent, such a coupon is a junction: the strands of the two edges
stand on the left of the triangle, that of the lower other vertex first, and are pushed into it.
Strands that change sides pass under. At the two vertices of the coupon of the tetrahedron the
strands are joined by eight morphisms, one for each position of `v` and each vertex; the strand of
the middle edge passes over on the inner edge.

Primed objects are duals of unprimed ones.

## Main definitions

* `LatticeConjectures.LocalModel.bendFirst`, `bendMiddle`, `bendLast` and their backs: the
  coupons of junctions, by the position of `v` in the triangle.
* `LatticeConjectures.LocalModel.keepLeft`, `threeArc`, `cornerPair`, `cornerTwo`: the strands
  pushed out of the inner edge at an upper vertex.
* `LatticeConjectures.LocalModel.fuseThreeArc`, `fuseCornerOne`, `fuseCornerCross`, `fuseRight`:
  the strands pushed into the inner edge at a lower vertex.
* `LatticeConjectures.LocalModel.lift₀`, `lift₁`, `lift₂`, `lift₃`: the four coupons of a lifted
  tetrahedron other than the new one, composed in the order of the closed network.
-/

open CategoryTheory MonoidalCategory

namespace LatticeConjectures.LocalModel

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {P P' Q Q' R S Y Y' Z a a' b : C}

/-! ### Junctions as coupons -/

/-- The coupon of a junction, `v` first in the triangle: the first strand is bent down. -/
def bendFirst [ExactPairing P P'] (f : a' ⟶ (P ⊗ Q) ⊗ a) : P' ⊗ a' ⟶ Q ⊗ a :=
  P' ◁ f ⊗≫ ε_ P P' ▷ (Q ⊗ a) ≫ (λ_ _).hom

/-- The coupon back from a junction read backwards, `v` first in the triangle. -/
def bendFirstBack [ExactPairing P' P] (g : (P ⊗ Q) ⊗ a ⟶ a') : Q ⊗ a ⟶ P' ⊗ a' :=
  (λ_ _).inv ≫ η_ P' P ▷ (Q ⊗ a) ⊗≫ P' ◁ g

/-- The coupon of a junction read backwards, `v` in the middle of the triangle: the second strand
passes under the triangle and is bent up. -/
def bendMiddle [ExactPairing Q Q'] (g : (P ⊗ Q) ⊗ a ⟶ a') : P ⊗ a ⟶ a' ⊗ Q' :=
  (ρ_ _).inv ≫ (P ⊗ a) ◁ η_ Q Q' ⊗≫ (P ◁ (β_ a Q).hom) ▷ Q' ⊗≫ g ▷ Q'

/-- The coupon back from a junction, `v` in the middle of the triangle. -/
def bendMiddleBack [ExactPairing Q' Q] (f : a' ⟶ (P ⊗ Q) ⊗ a) : a' ⊗ Q' ⟶ P ⊗ a :=
  f ▷ Q' ⊗≫ (P ◁ (β_ a Q).inv) ▷ Q' ⊗≫ (P ⊗ a) ◁ ε_ Q' Q ≫ (ρ_ _).hom

/-- The coupon of a junction, `v` last in the triangle: the second strand passes under the
triangle, then the first under both, and is bent down. -/
def bendLast [ExactPairing P' P] (f : a' ⟶ (P ⊗ Q) ⊗ a) : a' ⊗ P' ⟶ a ⊗ Q :=
  f ▷ P' ⊗≫ (P ◁ (β_ a Q).inv ≫ (β_ (a ⊗ Q) P).inv) ▷ P' ⊗≫ (a ⊗ Q) ◁ ε_ P' P ≫ (ρ_ _).hom

/-- The coupon back from a junction read backwards, `v` last in the triangle. -/
def bendLastBack [ExactPairing P P'] (g : (P ⊗ Q) ⊗ a ⟶ a') : a ⊗ Q ⟶ a' ⊗ P' :=
  (ρ_ _).inv ≫ (a ⊗ Q) ◁ η_ P P' ⊗≫ ((β_ (a ⊗ Q) P).hom ≫ P ◁ (β_ a Q).hom) ▷ P' ⊗≫ g ▷ P'

/-! ### The vertices -/

variable (P R S Z a b)

/-- The strands stay on the first leg. -/
def keepLeft : Z ⊗ (a ⊗ b) ⟶ (Z ⊗ a) ⊗ (𝟙_ C ⊗ b) :=
  𝟙 _ ⊗≫ 𝟙 _

/-- The strands of the second leg pass under the first into the inner edge. -/
def fuseRight : (𝟙_ C ⊗ a) ⊗ (Z ⊗ b) ⟶ Z ⊗ (a ⊗ b) :=
  𝟙 _ ⊗≫ (β_ a Z).hom ▷ b ⊗≫ 𝟙 _

/-- An arc between the legs and a strand to each of them, passing under the first leg. -/
def threeArc [ExactPairing Y Y'] :
    (P ⊗ S) ⊗ (a ⊗ b) ⟶ ((P ⊗ Y) ⊗ a) ⊗ ((Y' ⊗ S) ⊗ b) :=
  𝟙 _ ⊗≫ P ◁ η_ Y Y' ▷ (S ⊗ a ⊗ b) ⊗≫ (P ⊗ Y) ◁ ((β_ a (Y' ⊗ S)).inv ▷ b) ⊗≫ 𝟙 _

/-- An arc between the legs and a strand from each of them into the inner edge. -/
def fuseThreeArc [ExactPairing Y' Y] :
    ((P ⊗ Y) ⊗ a) ⊗ ((Y' ⊗ S) ⊗ b) ⟶ (P ⊗ S) ⊗ (a ⊗ b) :=
  𝟙 _ ⊗≫ (P ⊗ Y) ◁ ((β_ a (Y' ⊗ S)).hom ▷ b) ⊗≫ P ◁ ε_ Y' Y ▷ (S ⊗ a ⊗ b) ⊗≫ 𝟙 _

/-- Two strands from the first leg, the second turning round the corner between the legs. -/
def fuseCornerOne : ((P ⊗ R) ⊗ a) ⊗ (𝟙_ C ⊗ b) ⟶ (P ⊗ R) ⊗ (a ⊗ b) :=
  𝟙 _ ⊗≫ P ◁ ((β_ a R).inv ≫ (β_ R a).inv) ▷ b ⊗≫ 𝟙 _

/-- A strand over the first leg and an arc between the legs round it. -/
def cornerPair [ExactPairing Y Y'] :
    (P ⊗ R) ⊗ (a ⊗ b) ⟶ ((P ⊗ Y) ⊗ a) ⊗ ((R ⊗ Y') ⊗ b) :=
  𝟙 _ ⊗≫ P ◁ (β_ R a).hom ▷ b ⊗≫ P ◁ η_ Y Y' ▷ (a ⊗ R ⊗ b) ⊗≫
    (P ⊗ Y) ◁ ((β_ (a ⊗ R) Y').inv ▷ b) ⊗≫ 𝟙 _

/-- An arc between the legs, and two strands: one round the corner, one under the first leg. -/
def fuseCornerCross [ExactPairing Y' Y] :
    ((Y ⊗ R) ⊗ a) ⊗ ((Y' ⊗ S) ⊗ b) ⟶ (S ⊗ R) ⊗ (a ⊗ b) :=
  𝟙 _ ⊗≫ Y ◁ ((β_ (R ⊗ a) Y').hom ▷ (S ⊗ b)) ⊗≫ ε_ Y' Y ▷ (R ⊗ a ⊗ S ⊗ b) ⊗≫
    ((β_ a R).inv ≫ (β_ R a).inv) ▷ (S ⊗ b) ⊗≫ (β_ (R ⊗ a) S).hom ▷ b ⊗≫ 𝟙 _

/-- Two strands to the second leg, one over the first leg, one under both. -/
def cornerTwo : (S ⊗ R) ⊗ (a ⊗ b) ⟶ (𝟙_ C ⊗ a) ⊗ ((R ⊗ S) ⊗ b) :=
  𝟙 _ ⊗≫ S ◁ (β_ R a).hom ▷ b ⊗≫ (β_ (a ⊗ R) S).inv ▷ b ⊗≫ 𝟙 _

/-! ### The lifted tetrahedron

The vertex at the position in the name is lifted. `a₀, …, a₃` label the faces of the tetrahedron
at the top, primed at the bottom; `Xⱼ` is the strand of the edge to the vertex `j`; `f₃`, `f₁` are
junctions on the faces of the lower vertex, `g₂`, `g₀` read backwards on those of the upper one;
`u` is the coupon at the top. -/

variable {X₀ X₀' X₁ X₁' X₂ X₂' X₃ X₃' a₀ a₀' a₁ a₁' a₂ a₂' a₃ a₃' : C}

/-- The lift of the first vertex; the strand of the second is left open. -/
def lift₀ [ExactPairing X₁' X₁] [ExactPairing X₂' X₂] [ExactPairing X₁ X₁']
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₃ : a₃' ⟶ (X₁' ⊗ X₂) ⊗ a₃) (f₁ : a₁' ⟶ (X₂' ⊗ X₃) ⊗ a₁)
    (g₂ : (X₁' ⊗ X₃) ⊗ a₂ ⟶ a₂') : X₁ ⊗ (a₃' ⊗ a₁') ⟶ X₁ ⊗ (a₂' ⊗ a₀) :=
  (α_ _ _ _).inv ≫ bendFirst f₃ ▷ a₁' ≫ (α_ _ _ _).hom ≫ X₂ ◁ (β_ a₃ a₁').hom ≫
    (α_ _ _ _).inv ≫ bendFirst f₁ ▷ a₃ ≫ (α_ _ _ _).hom ≫ X₃ ◁ (β_ a₃ a₁).inv ≫ X₃ ◁ u ≫
    (α_ _ _ _).inv ≫ bendFirstBack g₂ ▷ a₀ ≫ (α_ _ _ _).hom

/-- The lift of the second vertex; the strand of the third is left open. -/
def lift₁ [ExactPairing X₂ X₂'] [ExactPairing X₃' X₃]
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₃ : a₃' ⟶ (X₀ ⊗ X₂') ⊗ a₃)
    (g₂ : (X₀ ⊗ X₃') ⊗ a₂ ⟶ a₂') (g₀ : (X₂' ⊗ X₃) ⊗ a₀ ⟶ a₀') :
    (a₃' ⊗ a₁) ⊗ X₂ ⟶ (a₂' ⊗ a₀') ⊗ X₂ :=
  (α_ _ _ _).hom ≫ a₃' ◁ (β_ X₂ a₁).inv ≫ (α_ _ _ _).inv ≫ bendMiddleBack f₃ ▷ a₁ ≫
    (α_ _ _ _).hom ≫ X₀ ◁ u ≫ (α_ _ _ _).inv ≫ bendMiddle g₂ ▷ a₀ ≫ (α_ _ _ _).hom ≫
    a₂' ◁ bendFirstBack g₀ ≫ a₂' ◁ (β_ X₂ a₀').hom ≫ (α_ _ _ _).inv

/-- The lift of the third vertex; the strand of the last is left open. -/
def lift₂ [ExactPairing X₀ X₀'] [ExactPairing X₃ X₃'] [ExactPairing X₃' X₃]
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₃ : a₃' ⟶ (X₀' ⊗ X₁) ⊗ a₃) (f₁ : a₁' ⟶ (X₀ ⊗ X₃') ⊗ a₁)
    (g₀ : (X₁ ⊗ X₃') ⊗ a₀ ⟶ a₀') : (a₃' ⊗ a₁') ⊗ X₃ ⟶ (a₂ ⊗ a₀') ⊗ X₃ :=
  (α_ _ _ _).hom ≫ a₃' ◁ bendMiddleBack f₁ ≫ (α_ _ _ _).inv ≫ bendLast f₃ ▷ a₁ ≫
    (α_ _ _ _).hom ≫ a₃ ◁ (β_ X₁ a₁).hom ≫ (α_ _ _ _).inv ≫ u ▷ X₁ ≫ (α_ _ _ _).hom ≫
    a₂ ◁ (β_ X₁ a₀).inv ≫ a₂ ◁ bendMiddle g₀ ≫ (α_ _ _ _).inv

/-- The lift of the last vertex; the strand of the first is left open. -/
def lift₃ [ExactPairing X₀ X₀'] [ExactPairing X₀' X₀] [ExactPairing X₁' X₁]
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₁ : a₁' ⟶ (X₀' ⊗ X₂) ⊗ a₁)
    (g₂ : (X₀' ⊗ X₁) ⊗ a₂ ⟶ a₂') (g₀ : (X₁' ⊗ X₂) ⊗ a₀ ⟶ a₀') :
    (a₃ ⊗ a₁') ⊗ X₀ ⟶ (a₂' ⊗ a₀') ⊗ X₀ :=
  (α_ _ _ _).hom ≫ a₃ ◁ bendLast f₁ ≫ (α_ _ _ _).inv ≫ u ▷ X₂ ≫ (α_ _ _ _).hom ≫
    a₂ ◁ bendLastBack g₀ ≫ a₂ ◁ (β_ a₀' X₁).hom ≫ (α_ _ _ _).inv ≫ bendLastBack g₂ ▷ a₀' ≫
    (α_ _ _ _).hom ≫ a₂' ◁ (β_ a₀' X₀).inv ≫ (α_ _ _ _).inv

end LatticeConjectures.LocalModel
