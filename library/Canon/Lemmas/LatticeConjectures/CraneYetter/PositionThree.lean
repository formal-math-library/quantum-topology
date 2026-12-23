/-
The lift of the last vertex of a tetrahedron.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.PositionOne
import Canon.Lemmas.Pivotal.Trace
import Canon.Lemmas.Pivotal.Twist

/-!
# The lift of the last vertex as loops at a coupon

For the lift of the last vertex every strand that is created stands on the right of its edge. The
two strands of a junction pass to the left behind the edge, the outer one behind the inner one as
well. Cut at the new coupon, the lift is the junction of the right leg below, its loops behind
the left leg, the coupon at the top, an arc between the legs above and the two junctions there.
The arc carries the inverse twist of the middle edge.

## Main definitions

* `LatticeConjectures.LocalModel.passBehind`: the two strands moved behind an edge.

## Main results

* `LatticeConjectures.LocalModel.rightPartialTrace_position_three`: the closed composite of
  arbitrary coupons.
* `LatticeConjectures.LocalModel.rightPartialTrace_lift₃`: the local identity at the last vertex.
-/

namespace LatticeConjectures.LocalModel

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The two loops at the right of an edge moved to its left behind it, the outer one behind the
inner one as well. -/
def passBehind (a x y : C) : a ⊗ (x ⊗ y) ≅ (y ⊗ x) ⊗ a :=
  β_ a (x ⊗ y) ≪≫ whiskerRightIso (β_ x y) a

/-- The outer loop moves first. -/
theorem passBehind_hom_eq (a x y : C) :
    (passBehind a x y).hom =
      (α_ a x y).inv ≫ (β_ (a ⊗ x) y).hom ≫ y ◁ (β_ a x).hom ≫ (α_ y x a).inv := by
  have h : (passBehind a x y).hom = a ◁ (β_ x y).hom ≫ (β_ a (y ⊗ x)).hom := by
    exact (braiding_naturality_right a (β_ x y).hom).symm
  rw [h, braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp

/-- The loops move back, the outer one last. -/
theorem passBehind_inv_eq (a x y : C) :
    (passBehind a x y).inv =
      (α_ y x a).hom ≫ y ◁ (β_ a x).inv ≫ (β_ (a ⊗ x) y).inv ≫ (α_ a x y).hom := by
  rw [← cancel_epi (passBehind a x y).hom, Iso.hom_inv_id, passBehind_hom_eq]
  simp

/-- A coupon with its second output bent down on the right. -/
def capRight {a b x y z : C} (e : x ⊗ z ⟶ 𝟙_ C) (g : b ⊗ y ⟶ a ⊗ x) : b ⊗ (y ⊗ z) ⟶ a :=
  (α_ b y z).inv ≫ g ▷ z ≫ (α_ a x z).hom ≫ a ◁ e ≫ (ρ_ a).hom

/-- The middle loop opened and closed behind a coupon is the passage of an edge over it. -/
theorem cup_comp_capRight {f b x c c' : C} [ExactPairing c c'] (g : b ⊗ x ⟶ f ⊗ c) :
    (β_ b x).hom ≫ (λ_ _).inv ≫ η_ c c' ▷ (x ⊗ b) ≫ (α_ c c' (x ⊗ b)).hom ≫
        c ◁ ((α_ c' x b).inv ≫ (passBehind b x c').inv ≫ capRight ((β_ c c').hom ≫ ε_ c c') g) =
      g ≫ (β_ f c).hom := by
  have hK : (α_ c' x b).inv ≫ (passBehind b x c').inv ≫ capRight ((β_ c c').hom ≫ ε_ c c') g =
      c' ◁ ((β_ b x).inv ≫ g) ≫ (α_ c' f c).inv ≫ (β_ f c').inv ▷ c ≫ (α_ f c' c).hom ≫
        f ◁ ε_ c c' ≫ (ρ_ f).hom := by
    simp only [passBehind_inv_eq, capRight, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← reassoc_of% (braiding_inv_naturality_right c' g)]
    simp [braiding_tensor_left_inv]
  rw [hK]
  calc
    _ = g ≫ 𝟙 _ ⊗≫ ((η_ c c' ▷ f ⊗≫ c ◁ (β_ f c').inv) ▷ c) ⊗≫
          c ◁ f ◁ ε_ c c' ⊗≫ 𝟙 _ := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
        ← leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]
      monoidal
    _ = g ≫ 𝟙 _ ⊗≫ ((f ◁ η_ c c' ⊗≫ (β_ f c).hom ▷ c') ▷ c) ⊗≫
          c ◁ f ◁ ε_ c c' ⊗≫ 𝟙 _ := by
      calc
        _ = g ≫ 𝟙 _ ⊗≫ (𝟙 (f ⊗ 𝟙_ C) ⊗≫ η_ c c' ▷ f ⊗≫ c ◁ (β_ f c').inv ⊗≫ 𝟙 ((c ⊗ f) ⊗ c')) ▷ c ⊗≫
              c ◁ f ◁ ε_ c c' ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by
          rw [← coevaluation_under_edge f c c']
          monoidal
    _ = g ≫ 𝟙 _ ⊗≫ f ◁ (η_ c c' ▷ c) ⊗≫
        ((β_ f c).hom ▷ (c' ⊗ c) ≫ (c ⊗ f) ◁ ε_ c c') ⊗≫ 𝟙 _ := by monoidal
    _ = g ≫ 𝟙 _ ⊗≫ f ◁ (η_ c c' ▷ c ⊗≫ c ◁ ε_ c c') ⊗≫ (β_ f c).hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- Objects pass the loops one after another. -/
theorem passBehind_tensor_hom (A B x y : C) :
    (passBehind (A ⊗ B) x y).hom = (α_ A B (x ⊗ y)).hom ≫ A ◁ (passBehind B x y).hom ≫
      (α_ A (y ⊗ x) B).inv ≫ (β_ A (y ⊗ x)).hom ▷ B ≫ (α_ (y ⊗ x) A B).hom := by
  have h := braiding_naturality_right (A ⊗ B) (β_ x y).hom
  have e : (passBehind (A ⊗ B) x y).hom =
      (A ⊗ B) ◁ (β_ x y).hom ≫ (β_ (A ⊗ B) (y ⊗ x)).hom := h.symm
  have e' : (passBehind B x y).hom = B ◁ (β_ x y).hom ≫ (β_ B (y ⊗ x)).hom :=
    (braiding_naturality_right B (β_ x y).hom).symm
  rw [e, e', braiding_tensor_left_hom]
  monoidal

/-- Loops moved behind an edge and back leave their crossing. -/
theorem braiding_comp_pivot_inv (a x y : C) :
    (β_ a (y ⊗ x)).hom ≫ (passBehind a x y).inv = a ◁ (β_ x y).inv := by
  have e : passBehind a x y = whiskerLeftIso a (β_ x y) ≪≫ β_ a (y ⊗ x) :=
    Iso.ext (braiding_naturality_right a (β_ x y).hom).symm
  rw [e]
  simp

/-- A loop opened behind an edge. -/
theorem braiding_comp_threeArc {Z x c c' : C} [ExactPairing c c'] (a b : C) :
    (α_ a (Z ⊗ x) b).inv ≫ (β_ a (Z ⊗ x)).hom ▷ b ≫ (α_ (Z ⊗ x) a b).hom ≫
        threeArc (Y := c) (Y' := c') Z x a b =
      𝟙 _ ⊗≫ a ◁ Z ◁ η_ c c' ▷ (x ⊗ b) ⊗≫
        (β_ a (Z ⊗ c)).hom ▷ ((c' ⊗ x) ⊗ b) ⊗≫ 𝟙 _ := by
  obtain ⟨E, hE⟩ : ∃ E,
      E = 𝟙 (Z ⊗ x) ⊗≫ Z ◁ η_ c c' ▷ x ⊗≫ 𝟙 ((Z ⊗ c) ⊗ (c' ⊗ x)) := ⟨_, rfl⟩
  calc
    _ = 𝟙 _ ⊗≫ ((β_ a (Z ⊗ x)).hom ≫ E ▷ a) ▷ b ⊗≫
        (Z ⊗ c) ◁ (β_ a (c' ⊗ x)).inv ▷ b ⊗≫ 𝟙 _ := by
      rw [hE]
      dsimp only [threeArc]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ E ▷ b ⊗≫ (β_ a (Z ⊗ c)).hom ▷ ((c' ⊗ x) ⊗ b) ⊗≫
        (Z ⊗ c) ◁ ((β_ a (c' ⊗ x)).hom ≫ (β_ a (c' ⊗ x)).inv) ▷ b ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_right, braiding_tensor_right_hom a (Z ⊗ c) (c' ⊗ x)]
      monoidal
    _ = _ := by
      rw [Iso.hom_inv_id, hE]
      monoidal

/-- Behind the coupon the loops reach the junctions above. -/
theorem passBehind_comp_junctions {a b f₂ f₀ x X X' c c' : C} [ExactPairing c c']
    (e : X ⊗ X' ⟶ 𝟙_ C) (g₀ : b ⊗ x ⟶ f₀ ⊗ c) (g₂ : a ⊗ c ⟶ f₂ ⊗ X) :
    (passBehind (a ⊗ b) x X').hom ≫ threeArc (Y := c) (Y' := c') X' x a b ≫
        ((passBehind a c X').inv ≫ capRight e g₂ ⊗ₘ
          (passBehind b x c').inv ≫ capRight ((β_ c c').hom ≫ ε_ c c') g₀) =
      𝟙 _ ⊗≫ a ◁ g₀ ▷ X' ⊗≫ a ◁ (β_ f₀ c).hom ▷ X' ⊗≫ g₂ ▷ (f₀ ⊗ X') ⊗≫
        f₂ ◁ (β_ f₀ X).inv ▷ X' ⊗≫ (f₂ ⊗ f₀) ◁ e ⊗≫ 𝟙 _ := by
  have hM := braiding_comp_threeArc (Z := X') (x := x) (c := c) (c' := c') a b
  have hI := cup_comp_capRight (c' := c') g₀
  generalize hG : capRight e g₂ = G₂
  generalize hk : capRight ((β_ c c').hom ≫ ε_ c c') g₀ = G₀ at hI
  have hcap : G₂ = 𝟙 _ ⊗≫ g₂ ▷ X' ⊗≫ f₂ ◁ e ⊗≫ 𝟙 _ := by
    rw [← hG, capRight]
    monoidal
  calc
    _ = 𝟙 _ ⊗≫ a ◁ (passBehind b x X').hom ⊗≫ ((α_ a (X' ⊗ x) b).inv ≫
          (β_ a (X' ⊗ x)).hom ▷ b ≫ (α_ (X' ⊗ x) a b).hom ≫
          threeArc (Y := c) (Y' := c') X' x a b) ≫
          ((passBehind a c X').inv ≫ G₂ ⊗ₘ (passBehind b x c').inv ≫ G₀) := by
      rw [passBehind_tensor_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (passBehind b x X').hom ⊗≫ a ◁ X' ◁ η_ c c' ▷ (x ⊗ b) ⊗≫
          ((β_ a (X' ⊗ c)).hom ≫ (passBehind a c X').inv ≫ G₂) ▷ ((c' ⊗ x) ⊗ b) ⊗≫
          f₂ ◁ ((passBehind b x c').inv ≫ G₀) ⊗≫ 𝟙 _ := by
      rw [hM, tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (passBehind b x X').hom ⊗≫ a ◁ X' ◁ η_ c c' ▷ (x ⊗ b) ⊗≫
          a ◁ (β_ c X').inv ▷ ((c' ⊗ x) ⊗ b) ⊗≫
          (G₂ ▷ ((c' ⊗ x) ⊗ b) ≫ f₂ ◁ ((passBehind b x c').inv ≫ G₀)) ⊗≫ 𝟙 _ := by
      rw [reassoc_of% braiding_comp_pivot_inv]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (passBehind b x X').hom ⊗≫ a ◁ X' ◁ η_ c c' ▷ (x ⊗ b) ⊗≫
          (a ◁ ((β_ c X').inv ▷ ((c' ⊗ x) ⊗ b) ≫ (c ⊗ X') ◁ ((passBehind b x c').inv ≫ G₀))) ⊗≫
          G₂ ▷ f₀ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ ((passBehind b x X').hom ⊗≫ X' ◁ ((λ_ _).inv ≫ η_ c c' ▷ (x ⊗ b) ≫
          (α_ c c' (x ⊗ b)).hom ≫ c ◁ ((α_ c' x b).inv ≫ (passBehind b x c').inv ≫ G₀)) ⊗≫
          (β_ c X').inv ▷ f₀) ⊗≫ G₂ ▷ f₀ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (((β_ (b ⊗ x) X').hom ≫ X' ◁ ((β_ b x).hom ≫ (λ_ _).inv ≫
          η_ c c' ▷ (x ⊗ b) ≫ (α_ c c' (x ⊗ b)).hom ≫
          c ◁ ((α_ c' x b).inv ≫ (passBehind b x c').inv ≫ G₀))) ⊗≫
          (β_ c X').inv ▷ f₀) ⊗≫ G₂ ▷ f₀ ⊗≫ 𝟙 _ := by
      rw [passBehind_hom_eq b x X']
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (((β_ (b ⊗ x) X').hom ≫ X' ◁ (g₀ ≫ (β_ f₀ c).hom)) ⊗≫
          (β_ c X').inv ▷ f₀) ⊗≫ G₂ ▷ f₀ ⊗≫ 𝟙 _ := by
      rw [hI]
    _ = 𝟙 _ ⊗≫ a ◁ g₀ ▷ X' ⊗≫ a ◁ (β_ f₀ c).hom ▷ X' ⊗≫ a ◁ c ◁ (β_ f₀ X').hom ⊗≫
          a ◁ ((β_ c X').hom ≫ (β_ c X').inv) ▷ f₀ ⊗≫ G₂ ▷ f₀ ⊗≫ 𝟙 _ := by
      rw [← braiding_naturality_left, braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ g₀ ▷ X' ⊗≫ a ◁ (β_ f₀ c).hom ▷ X' ⊗≫
          ((a ⊗ c) ◁ (β_ f₀ X').hom ≫ g₂ ▷ (X' ⊗ f₀)) ⊗≫ f₂ ◁ e ▷ f₀ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, hcap]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ g₀ ▷ X' ⊗≫ a ◁ (β_ f₀ c).hom ▷ X' ⊗≫ g₂ ▷ (f₀ ⊗ X') ⊗≫
          f₂ ◁ (𝟙 ((X ⊗ f₀) ⊗ X') ⊗≫ X ◁ (β_ f₀ X').hom ⊗≫ e ▷ f₀ ⊗≫ 𝟙 (f₀ ⊗ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ g₀ ▷ X' ⊗≫ a ◁ (β_ f₀ c).hom ▷ X' ⊗≫ g₂ ▷ (f₀ ⊗ X') ⊗≫
          f₂ ◁ (X ◁ (β_ f₀ X').hom ≫ (α_ X X' f₀).inv ≫ e ▷ f₀ ≫ (λ_ f₀).hom) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [Pivotal.whiskerLeft_braiding_comp_cap]
      monoidal

/-- A coupon with its second input bent up on the right and both loops moved behind the edge. -/
def bendBehind {a b x y : C} (x' : C) [ExactPairing x x'] (u : a ⊗ x ⟶ b ⊗ y) :
    a ⟶ (x' ⊗ y) ⊗ b :=
  (ρ_ a).inv ≫ a ◁ η_ x x' ≫ (α_ a x x').inv ≫ u ▷ x' ≫ (α_ b y x').hom ≫ (passBehind b y x').hom

/-- Coupons joined as in the lift of the last vertex, closed on the open strand: the lowest coupon
bent, its strands behind the left leg, the coupon at the top, an arc between the legs and the two
coupons bent back. -/
theorem rightPartialTrace_position_three {f₃ f₁ a₁ a b f₂ f₀ x X X' c c' : C}
    [ExactPairing X X'] [ExactPairing X' X] [ExactPairing c c'] (u₁ : f₁ ⊗ X ⟶ a₁ ⊗ x)
    (u₃ : f₃ ⊗ a₁ ⟶ a ⊗ b) (g₀ : b ⊗ x ⟶ f₀ ⊗ c) (g₂ : a ⊗ c ⟶ f₂ ⊗ X) :
    Pivotal.rightPartialTrace X X'
        ((α_ f₃ f₁ X).hom ≫ f₃ ◁ u₁ ≫ (α_ f₃ a₁ x).inv ≫ u₃ ▷ x ≫ (α_ a b x).hom ≫
          a ◁ g₀ ≫ a ◁ (β_ f₀ c).hom ≫ (α_ a c f₀).inv ≫ g₂ ▷ f₀ ≫ (α_ f₂ X f₀).hom ≫
          f₂ ◁ (β_ f₀ X).inv ≫ (α_ f₂ f₀ X).inv) =
      f₃ ◁ bendBehind X' u₁ ≫ (α_ f₃ (X' ⊗ x) a₁).inv ≫ (β_ f₃ (X' ⊗ x)).hom ▷ a₁ ≫
        (α_ (X' ⊗ x) f₃ a₁).hom ≫ (X' ⊗ x) ◁ u₃ ≫
        threeArc (Y := c) (Y' := c') X' x a b ≫
        ((passBehind a c X').inv ≫ capRight (ε_ X' X) g₂ ⊗ₘ
          (passBehind b x c').inv ≫ capRight ((β_ c c').hom ≫ ε_ c c') g₀) := by
  have hn : u₃ ▷ (x ⊗ X') ≫ (passBehind (a ⊗ b) x X').hom =
      (passBehind (f₃ ⊗ a₁) x X').hom ≫ (X' ⊗ x) ◁ u₃ := by
    simp only [passBehind, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    rw [braiding_naturality_left_assoc, whisker_exchange]
  have hP := passBehind_comp_junctions (c' := c') (ε_ X' X) g₀ g₂
  generalize hT : ((passBehind a c X').inv ≫ capRight (ε_ X' X) g₂ ⊗ₘ
    (passBehind b x c').inv ≫ capRight ((β_ c c').hom ≫ ε_ c c') g₀) = T at hP
  symm
  calc
    _ = 𝟙 _ ⊗≫ f₃ ◁ f₁ ◁ η_ X X' ⊗≫ f₃ ◁ u₁ ▷ X' ⊗≫
          ((passBehind (f₃ ⊗ a₁) x X').hom ≫ (X' ⊗ x) ◁ u₃) ≫
          threeArc (Y := c) (Y' := c') X' x a b ≫ T := by
      rw [passBehind_tensor_hom, bendBehind]
      monoidal
    _ = 𝟙 _ ⊗≫ f₃ ◁ f₁ ◁ η_ X X' ⊗≫ f₃ ◁ u₁ ▷ X' ⊗≫ u₃ ▷ (x ⊗ X') ⊗≫
          a ◁ g₀ ▷ X' ⊗≫ a ◁ (β_ f₀ c).hom ▷ X' ⊗≫ g₂ ▷ (f₀ ⊗ X') ⊗≫
          f₂ ◁ (β_ f₀ X).inv ▷ X' ⊗≫ (f₂ ⊗ f₀) ◁ ε_ X' X ⊗≫ 𝟙 _ := by
      rw [← hn, Category.assoc, hP]
      monoidal
    _ = _ := by
      dsimp only [Pivotal.rightPartialTrace]
      monoidal

/-- The junction is its coupon with the strand bent back and both moved behind the edge. -/
theorem bendBehind_bendLast {P P' Q a a' : C} [ExactPairing P' P] (f : a' ⟶ (P ⊗ Q) ⊗ a) :
    bendBehind P (bendLast (P' := P') f) = f := by
  calc
    _ = 𝟙 _ ⊗≫ (a' ◁ η_ P' P ≫ (f ≫ (passBehind a Q P).inv) ▷ (P' ⊗ P)) ⊗≫
          (a ⊗ Q) ◁ ε_ P' P ▷ P ⊗≫ (passBehind a Q P).hom := by
      dsimp only [bendBehind, bendLast]
      rw [passBehind_inv_eq]
      monoidal
    _ = f ⊗≫ (passBehind a Q P).inv ⊗≫ (a ⊗ Q) ◁ (P ◁ η_ P' P ⊗≫ ε_ P' P ▷ P) ⊗≫
          (passBehind a Q P).hom := by
      rw [whisker_exchange]
      monoidal
    _ = f ≫ (passBehind a Q P).inv ≫ (passBehind a Q P).hom := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal
    _ = f := by simp

/-- A closed coupon back from a junction is the junction after what the strand meets. -/
theorem passBehind_inv_comp_capRight {P P' P'' Q a a' : C} [ExactPairing P P']
    (e : P' ⊗ P'' ⟶ 𝟙_ C) (g : (P ⊗ Q) ⊗ a ⟶ a') :
    (passBehind a Q P'').inv ≫ capRight e (bendLastBack (P' := P') g) =
      ((λ_ P'').inv ≫ η_ P P' ▷ P'' ≫ (α_ P P' P'').hom ≫ P ◁ e ≫ (ρ_ P).hom) ▷ Q ▷ a ≫ g := by
  generalize hφ : (λ_ P'').inv ≫ η_ P P' ▷ P'' ≫ (α_ P P' P'').hom ≫ P ◁ e ≫ (ρ_ P).hom = φ
  calc
    _ = (passBehind a Q P'').inv ⊗≫ (a ⊗ Q) ◁ (η_ P P' ▷ P'') ⊗≫
          (((passBehind a Q P).hom ≫ g) ▷ (P' ⊗ P'') ≫ a' ◁ e) ⊗≫ 𝟙 _ := by
      dsimp only [capRight, bendLastBack]
      rw [passBehind_hom_eq]
      monoidal
    _ = (passBehind a Q P'').inv ≫ a ◁ Q ◁ φ ≫ (passBehind a Q P).hom ≫ g := by
      rw [← whisker_exchange, ← hφ]
      monoidal
    _ = (passBehind a Q P'').inv ≫ ((passBehind a Q P'').hom ≫ φ ▷ Q ▷ a) ≫ g := by
      simp only [passBehind, Iso.trans_hom, whiskerRightIso_hom, Category.assoc,
        braiding_naturality_right_assoc]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, braiding_naturality_right]
    _ = _ := by simp

variable {X X' : C} [ExactPairing X X'] [ExactPairing X' X]

/-- A strand closed on the right by the other pairing turns the arc by the inverse twist. -/
theorem coevaluation_comp_turn (t : X ≅ X)
    (hη : η_ X' X ≫ (β_ X' X).hom = η_ X X' ≫ t.inv ▷ X') :
    η_ X X' ≫ X ◁ ((λ_ X').inv ≫ η_ X' X ▷ X' ≫ (α_ X' X X').hom ≫
        X' ◁ ((β_ X X').hom ≫ ε_ X X') ≫ (ρ_ X').hom) = η_ X X' ≫ t.inv ▷ X' := by
  have hη' : η_ X' X = (η_ X X' ≫ t.inv ▷ X') ≫ (β_ X' X).inv := by
    rw [← hη, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hn : η_ X' X ▷ X' = (β_ (𝟙_ C) X').hom ≫ X' ◁ η_ X' X ≫ (β_ (X' ⊗ X) X').inv := by
    rw [← braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hn]
  calc
    _ = η_ X X' ⊗≫ X ◁ X' ◁ η_ X' X ⊗≫ X ◁ (β_ X' X').inv ▷ X ⊗≫
          X ◁ X' ◁ ((β_ X X').inv ≫ (β_ X X').hom) ⊗≫ X ◁ X' ◁ ε_ X X' ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_left_inv, braiding_tensorUnit_left]
      monoidal
    _ = η_ X X' ⊗≫ X ◁ X' ◁ (η_ X X' ≫ t.inv ▷ X') ⊗≫ (X ◁ (𝟙 (X' ⊗ X ⊗ X') ⊗≫
          X' ◁ (β_ X' X).inv ⊗≫ (β_ X' X').inv ▷ X ⊗≫ 𝟙 (X' ⊗ X' ⊗ X)) ≫
          X ◁ X' ◁ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, hη']
      monoidal
    _ = η_ X X' ⊗≫ X ◁ X' ◁ (η_ X X' ≫ t.inv ▷ X') ⊗≫
          X ◁ ((β_ X' (X' ⊗ X)).inv ≫ X' ◁ ε_ X X') ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_right_inv]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ X X' ▷ 𝟙_ C ≫ (X ⊗ X') ◁ (η_ X X' ≫ t.inv ▷ X')) ⊗≫
          X ◁ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by
      rw [← braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
      monoidal
    _ = (η_ X X' ≫ t.inv ▷ X') ⊗≫ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- What one end of an opened arc meets may be met by the other. -/
theorem threeArc_comp_turn {P S Y Y' a b : C} [ExactPairing Y Y'] {φ : Y' ⟶ Y'} {t : Y ⟶ Y}
    (h : η_ Y Y' ≫ Y ◁ φ = η_ Y Y' ≫ t ▷ Y') :
    threeArc (Y := Y) (Y' := Y') P S a b ≫
        (𝟙 ((P ⊗ Y) ⊗ a) ⊗ₘ φ ▷ S ▷ b) =
      threeArc P S a b ≫ ((P ◁ t) ▷ a ⊗ₘ 𝟙 _) := by
  simp only [threeArc, id_tensorHom, tensorHom_id]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ η_ Y Y' ▷ (S ⊗ a ⊗ b) ⊗≫
          (P ⊗ Y) ◁ ((β_ a (Y' ⊗ S)).inv ≫ a ◁ (φ ▷ S)) ▷ b ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (η_ Y Y' ≫ t ▷ Y') ▷ (S ⊗ a ⊗ b) ⊗≫
          (P ⊗ Y) ◁ (β_ a (Y' ⊗ S)).inv ▷ b ⊗≫ 𝟙 _ := by
      rw [← braiding_inv_naturality_left, ← h]
      monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ Y Y' ▷ (S ⊗ a ⊗ b) ⊗≫ (P ◁ t ▷ ((Y' ⊗ S) ⊗ a) ▷ b ⊗≫
          (P ⊗ Y) ◁ (β_ a (Y' ⊗ S)).inv ▷ b) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ η_ Y Y' ▷ (S ⊗ a ⊗ b) ⊗≫
          P ◁ (t ▷ ((Y' ⊗ S) ⊗ a) ≫ Y ◁ (β_ a (Y' ⊗ S)).inv) ▷ b ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

variable {X₀ X₀' X₁ X₁' X₂ a₀ a₀' a₁ a₁' a₂ a₂' a₃ : C}

/-- **The local identity at the last vertex**: closed on its strand, the lift is the junction of
the right leg below pushed into the coupon, and an arc with the inverse twist `t` between the
junctions above. -/
theorem rightPartialTrace_lift₃ [ExactPairing X₀ X₀'] [ExactPairing X₀' X₀]
    [ExactPairing X₁' X₁] [ExactPairing X₁ X₁'] (t : X₁ ≅ X₁)
    (hη : η_ X₁' X₁ ≫ (β_ X₁' X₁).hom = η_ X₁ X₁' ≫ t.inv ▷ X₁')
    (u : a₃ ⊗ a₁ ⟶ a₂ ⊗ a₀) (f₁ : a₁' ⟶ (X₀' ⊗ X₂) ⊗ a₁)
    (g₂ : (X₀' ⊗ X₁) ⊗ a₂ ⟶ a₂') (g₀ : (X₁' ⊗ X₂) ⊗ a₀ ⟶ a₀') :
    Pivotal.rightPartialTrace X₀ X₀' (lift₃ u f₁ g₂ g₀) =
      ((λ_ a₃).inv ⊗ₘ f₁) ≫ fuseRight (X₀' ⊗ X₂) a₃ a₁ ≫ (X₀' ⊗ X₂) ◁ u ≫
        threeArc X₀' X₂ a₂ a₀ ≫
          (((X₀' ◁ t.inv) ▷ a₂ ≫ g₂) ⊗ₘ g₀) := by
  rw [lift₃, rightPartialTrace_position_three (c' := X₁'), bendBehind_bendLast,
    passBehind_inv_comp_capRight, passBehind_inv_comp_capRight]
  generalize hψ : (λ_ X₁').inv ≫ η_ X₁' X₁ ▷ X₁' ≫ (α_ X₁' X₁ X₁').hom ≫
    X₁' ◁ ((β_ X₁ X₁').hom ≫ ε_ X₁ X₁') ≫ (ρ_ X₁').hom = ψ
  have hc : η_ X₁ X₁' ≫ X₁ ◁ ψ = η_ X₁ X₁' ≫ t.inv ▷ X₁' := by
    rw [← hψ, coevaluation_comp_turn t hη]
  have hz : (λ_ X₀').inv ≫ η_ X₀' X₀ ▷ X₀' ≫ (α_ X₀' X₀ X₀').hom ≫
      X₀' ◁ ε_ X₀' X₀ ≫ (ρ_ X₀').hom = 𝟙 X₀' := by simp
  rw [hz]
  calc
    _ = ((λ_ a₃).inv ⊗ₘ f₁) ≫ fuseRight (X₀' ⊗ X₂) a₃ a₁ ≫ (X₀' ⊗ X₂) ◁ u ≫
          (threeArc (Y := X₁) (Y' := X₁') X₀' X₂ a₂ a₀ ≫
              (𝟙 ((X₀' ⊗ X₁) ⊗ a₂) ⊗ₘ ψ ▷ X₂ ▷ a₀)) ≫ (g₂ ⊗ₘ g₀) := by
      simp only [Category.assoc, tensorHom_comp_tensorHom, id_whiskerRight, Category.id_comp]
      rw [fuseRight, tensorHom_def]
      monoidal
    _ = _ := by
      rw [threeArc_comp_turn hc, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]

end LatticeConjectures.LocalModel
