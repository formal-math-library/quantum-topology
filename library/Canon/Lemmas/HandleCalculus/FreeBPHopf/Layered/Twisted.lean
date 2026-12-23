/-
The twisted cocommutativity of a BP Hopf algebra and the linearity of crossings.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Winding

/-!
# Twisted cocommutativity

By `(r5)`, `(r6)` and `(r8)` the copairing commutes with coproducts in the monoid `X ⊗ X`, and the
coproduct followed by the inverse braiding and the monodromy is multiplication by the copairing.  So
a free factor crosses every module linearly.

## Main results

* `RibbonData.cross_linear`: the crossing of a free factor past a module is linear.
* `RibbonData.cross_adjoint`: the crossing past the adjoint module is a right multiplication
  followed by the crossing past the algebra.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra CategoryTheory.BPHopfObj
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Y Z W : C}

/-- A pair of elements acting on a pair of objects. -/
def elemAct (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) (b : X ⊗ Z ⟶ Z) : Y ⊗ Z ⟶ Y ⊗ Z :=
  (λ_ (Y ⊗ Z)).inv ≫ u ▷ (Y ⊗ Z) ≫ pairAct a b

/-- Multiplication from the right by an element of `X ⊗ X`. -/
def rightMul (u : 𝟙_ C ⟶ X ⊗ X) : X ⊗ X ⟶ X ⊗ X :=
  (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ u ≫ μ[X ⊗ X]

/-- The action of `X ⊗ X` on a pair of modules is multiplicative. -/
theorem mul_pair_act {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} (ha : IsModule a) (hb : IsModule b) :
    μ[X ⊗ X] ▷ (Y ⊗ Z) ≫ pairAct a b =
      (α_ (X ⊗ X) (X ⊗ X) (Y ⊗ Z)).hom ≫ (X ⊗ X) ◁ pairAct a b ≫ pairAct a b := by
  rw [MonObj.tensorObj.mul_def, comp_whiskerRight, Category.assoc, whisker_pairAct, ha.mul_act,
    hb.mul_act]
  simp only [pairAct, ← tensorHom_comp_tensorHom]
  rw [tensor_associativity_assoc, ← tensorμ_natural_right_assoc, MonoidalCategory.whiskerLeft_comp]
  simp

/-- Right multiplication is linear. -/
theorem rightMul_linear (u : 𝟙_ C ⟶ X ⊗ X) :
    IsLinear (tensorAct μ[X] μ[X]) (tensorAct μ[X] μ[X]) (rightMul u) := by
  have e : pairAct μ[X] μ[X] = μ[X ⊗ X] := MonObj.tensorObj.mul_def.symm
  simp only [IsLinear, tensorAct_eq, e, rightMul]
  calc _ = 𝟙 _ ⊗≫ (X ◁ (X ⊗ X) ◁ u ≫ Δ[X] ▷ ((X ⊗ X) ⊗ (X ⊗ X))) ⊗≫
        ((X ⊗ X) ◁ μ[X ⊗ X] ≫ μ[X ⊗ X]) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [whisker_exchange_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ (X ⊗ X) ⊗≫
        (((X ⊗ X) ⊗ (X ⊗ X)) ◁ u ≫ μ[X ⊗ X] ▷ (X ⊗ X)) ⊗≫ μ[X ⊗ X] := by
        rw [whisker_exchange, show (X ⊗ X) ◁ μ[X ⊗ X] ≫ μ[X ⊗ X] =
          (α_ _ _ _).inv ≫ μ[X ⊗ X] ▷ (X ⊗ X) ≫ μ[X ⊗ X] by
          rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

/-- An element commuting with all coproducts acts linearly on a pair of modules. -/
theorem elemAct_linear {u : 𝟙_ C ⟶ X ⊗ X}
    (hu : (ρ_ X).inv ≫ (Δ[X] ⊗ₘ u) ≫ μ[X ⊗ X] = (λ_ X).inv ≫ (u ⊗ₘ Δ[X]) ≫ μ[X ⊗ X])
    {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} (ha : IsModule a) (hb : IsModule b) :
    IsLinear (tensorAct a b) (tensorAct a b) (elemAct u a b) := by
  have e : (X ⊗ X) ◁ pairAct a b ≫ pairAct a b =
      (α_ _ _ _).inv ≫ μ[X ⊗ X] ▷ (Y ⊗ Z) ≫ pairAct a b := by
    rw [mul_pair_act ha hb, Iso.inv_hom_id_assoc]
  simp only [IsLinear, tensorAct_eq, elemAct]
  calc _ = 𝟙 _ ⊗≫ (X ◁ u ≫ Δ[X] ▷ (X ⊗ X)) ▷ (Y ⊗ Z) ⊗≫
        ((X ⊗ X) ◁ pairAct a b ≫ pairAct a b) := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [whisker_exchange_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ ((ρ_ X).inv ≫ (Δ[X] ⊗ₘ u) ≫ μ[X ⊗ X]) ▷ (Y ⊗ Z) ⊗≫ pairAct a b := by
        rw [e, whisker_exchange Δ[X] u, tensorHom_def Δ[X] u]
        monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ X ≫ (X ⊗ X) ◁ Δ[X]) ▷ (Y ⊗ Z) ⊗≫
        (μ[X ⊗ X] ▷ (Y ⊗ Z) ≫ pairAct a b) := by
        rw [hu, tensorHom_def u Δ[X]]
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ (X ⊗ (Y ⊗ Z)) ⊗≫ (X ⊗ X) ◁ (Δ[X] ▷ (Y ⊗ Z) ≫ pairAct a b) ⊗≫
        pairAct a b := by
        rw [mul_pair_act ha hb]
        monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ (X ⊗ (Y ⊗ Z)) ≫ (X ⊗ X) ◁ (Δ[X] ▷ (Y ⊗ Z) ≫ pairAct a b)) ⊗≫
        pairAct a b := by monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- Evaluating the second of two free factors on a module is linear. -/
theorem evalAct_linear {a : X ⊗ Y ⟶ Y} (ha : IsModule a) :
    IsLinear (actLeft (tensorAct μ[X] μ[X]) Y) (tensorAct μ[X] a)
      ((α_ X X Y).hom ≫ X ◁ a) := by
  rw [← tensorAct_trivial_right]
  refine associator_linear.comp ?_
  rw [← id_tensorHom]
  refine (IsLinear.id μ[X]).tensor ?_
  rw [tensorAct_trivial_right, IsLinear, actLeft, Category.assoc, ha.mul_act,
    Iso.inv_hom_id_assoc]

/-- Winding around a module acted on is winding around the algebra before it. -/
theorem wind_act {a : X ⊗ Y ⟶ Y} (ha : IsModule a) (u : 𝟙_ C ⟶ X ⊗ X) :
    X ◁ a ≫ wind u a = (α_ X X Y).inv ≫ wind u μ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ a := by
  have h : IsLinear (actLeft μ[X] Y) a a := by
    rw [IsLinear, actLeft, Category.assoc, ha.mul_act, Iso.inv_hom_id_assoc]
  rw [← wind_natural h, wind_actLeft, Category.assoc, Category.assoc]

/-- The monodromy is a winding around the algebra. -/
theorem wind_mul_eq (u : 𝟙_ C ⟶ X ⊗ X) : wind u μ[X] = monodromy u := by
  simp only [wind, coact, monodromy, insertCopairing, tensorHom_def']
  monoidal

namespace RibbonData

variable (K : RibbonData X)

/-- The inverse ribbon morphism is linear on the left. -/
theorem mul_ribbonInv : X ◁ K.ribbon.inv ≫ μ[X] = μ[X] ≫ K.ribbon.inv := by
  have h := congrArg (X ◁ K.ribbon.inv ≫ · ≫ K.ribbon.inv) K.mul_ribbon
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp] at h
  exact h.symm

/-- The inverse ribbon morphism is linear on the right. -/
theorem ribbonInv_mul : K.ribbon.inv ▷ X ≫ μ[X] = μ[X] ≫ K.ribbon.inv := by
  have h := congrArg (K.ribbon.inv ▷ X ≫ · ≫ K.ribbon.inv) K.ribbon_mul
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp] at h
  exact h.symm

/-- A right linear endomorphism of a monoid is multiplication by its value at the unit. -/
theorem one_endo_mul (p : X ⟶ X) (hp : p ▷ X ≫ μ[X] = μ[X] ≫ p) :
    (λ_ X).inv ≫ (η[X] ≫ p) ▷ X ≫ μ[X] = p := by
  rw [comp_whiskerRight, Category.assoc, hp, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- A left linear endomorphism of a monoid is multiplication by its value at the unit. -/
theorem mul_one_endo (p : X ⟶ X) (hp : X ◁ p ≫ μ[X] = μ[X] ≫ p) :
    (ρ_ X).inv ≫ X ◁ (η[X] ≫ p) ≫ μ[X] = p := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hp, MonObj.mul_one_assoc,
    Iso.inv_hom_id_assoc]

/-- A coproduct times the value at the unit of a coproduct between linear endomorphisms. -/
theorem comul_mul_pairElem (p q : X ⟶ X) (hp : X ◁ p ≫ μ[X] = μ[X] ≫ p)
    (hq : X ◁ q ≫ μ[X] = μ[X] ≫ q) :
    (ρ_ X).inv ≫ (Δ[X] ⊗ₘ η[X] ≫ p ≫ Δ[X] ≫ (q ⊗ₘ q)) ≫ μ[X ⊗ X] =
      p ≫ Δ[X] ≫ (q ⊗ₘ q) := by
  have e : (X ⊗ X) ◁ (q ⊗ₘ q) ≫ μ[X ⊗ X] = μ[X ⊗ X] ≫ (q ⊗ₘ q) := by
    rw [MonObj.tensorObj.mul_def, tensorμ_natural_right_assoc, tensorHom_comp_tensorHom, hq,
      Category.assoc, tensorHom_comp_tensorHom]
  calc _ = (ρ_ X).inv ≫ X ◁ (η[X] ≫ p) ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ (X ⊗ X) ◁ (q ⊗ₘ q) ≫ μ[X ⊗ X] := by
        rw [← id_tensorHom X (η[X] ≫ p), tensorHom_comp_tensorHom_assoc, Category.id_comp,
          ← id_tensorHom (X ⊗ X), tensorHom_comp_tensorHom_assoc, Category.comp_id]
        simp
    _ = (ρ_ X).inv ≫ X ◁ (η[X] ≫ p) ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] ≫ (q ⊗ₘ q) := by rw [e]
    _ = _ := by
        rw [MonObj.tensorObj.mul_def, Category.assoc, ← BimonObj.mul_comul_assoc,
          reassoc_of% (mul_one_endo p hp)]

/-- The value at the unit of a coproduct between linear endomorphisms times a coproduct. -/
theorem pairElem_mul_comul (p q : X ⟶ X) (hp : p ▷ X ≫ μ[X] = μ[X] ≫ p)
    (hq : q ▷ X ≫ μ[X] = μ[X] ≫ q) :
    (λ_ X).inv ≫ ((η[X] ≫ p ≫ Δ[X] ≫ (q ⊗ₘ q)) ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] =
      p ≫ Δ[X] ≫ (q ⊗ₘ q) := by
  have e : (q ⊗ₘ q) ▷ (X ⊗ X) ≫ μ[X ⊗ X] = μ[X ⊗ X] ≫ (q ⊗ₘ q) := by
    rw [MonObj.tensorObj.mul_def, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, hq,
      Category.assoc, tensorHom_comp_tensorHom]
  calc _ = (λ_ X).inv ≫ (η[X] ≫ p) ▷ X ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ (q ⊗ₘ q) ▷ (X ⊗ X) ≫ μ[X ⊗ X] := by
        rw [← tensorHom_id (η[X] ≫ p) X, tensorHom_comp_tensorHom_assoc, Category.id_comp,
          ← tensorHom_id (q ⊗ₘ q) (X ⊗ X), tensorHom_comp_tensorHom_assoc, Category.comp_id]
        simp
    _ = (λ_ X).inv ≫ (η[X] ≫ p) ▷ X ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] ≫ (q ⊗ₘ q) := by rw [e]
    _ = _ := by
        rw [MonObj.tensorObj.mul_def, Category.assoc, ← BimonObj.mul_comul_assoc,
          reassoc_of% (one_endo_mul p hp)]

/-- A coproduct times the copairing. -/
theorem comul_mul_w : (ρ_ X).inv ≫ (Δ[X] ⊗ₘ K.w) ≫ μ[X ⊗ X] =
    K.ribbon.inv ≫ Δ[X] ≫ (K.ribbon.hom ⊗ₘ K.ribbon.hom) := by
  rw [K.w_eq]
  exact comul_mul_pairElem _ _ K.mul_ribbonInv K.mul_ribbon

/-- The copairing times a coproduct. -/
theorem w_mul_comul : (λ_ X).inv ≫ (K.w ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] =
    K.ribbon.inv ≫ Δ[X] ≫ (K.ribbon.hom ⊗ₘ K.ribbon.hom) := by
  rw [K.w_eq]
  exact pairElem_mul_comul _ _ K.ribbonInv_mul K.ribbon_mul

/-- The coproduct after the inverse braiding and the monodromy, by `(r8)`. -/
theorem comul_braidingInv_wind : Δ[X] ≫ (β_ X X).inv ≫ wind K.w μ[X] =
    K.ribbon.inv ≫ Δ[X] ≫ (K.ribbon.hom ⊗ₘ K.ribbon.hom) := by
  rw [reassoc_of% K.ribbonInv_comul, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    MonoidalCategory.id_tensorHom_id, Category.comp_id, wind_mul_eq]

/-- The copairing commutes with coproducts. -/
theorem w_commute :
    (ρ_ X).inv ≫ (Δ[X] ⊗ₘ K.w) ≫ μ[X ⊗ X] = (λ_ X).inv ≫ (K.w ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] := by
  rw [K.comul_mul_w, K.w_mul_comul]

/-- A free factor crosses a module linearly. -/
theorem cross_linear {a : X ⊗ Y ⟶ Y} (ha : IsModule a) :
    IsLinear (tensorAct a μ[X]) (tensorAct μ[X] a) (K.cross a) := by
  refine IsLinear.of_generate_right K.toIntegrals ha (IsModule.mul.tensor ha) ?_
  have hl : X ◁ (nextUnit X Y ≫ K.cross a) ≫ tensorAct μ[X] a =
      ((ρ_ X).inv ≫ (Δ[X] ⊗ₘ K.w) ≫ μ[X ⊗ X]) ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ a := by
    have h := evalAct_linear ha
    simp only [IsLinear, MonoidalCategory.whiskerLeft_comp, Category.assoc] at h
    rw [K.nextUnit_cross, coact]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [h, tensorAct_eq, tensorHom_def']
    simp only [actLeft, pairAct, MonObj.tensorObj.mul_def]
    monoidal
  have n := BraidedCategory.braiding_inv_naturality_left a X
  rw [BraidedCategory.braiding_tensor_right_inv] at n
  have hr : X ◁ nextUnit X Y ≫ tensorAct a μ[X] ≫ K.cross a =
      (Δ[X] ≫ (β_ X X).inv ≫ wind K.w μ[X]) ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ a := by
    have hn : X ◁ nextUnit X Y ≫ tensorAct a μ[X] =
        Δ[X] ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom ≫ (α_ X Y X).inv ≫ a ▷ X := by
      simp only [nextUnit, tensorAct, compAct, actRight, actLeft]
      calc _ = 𝟙 _ ⊗≫ (X ◁ (Y ◁ η[X]) ≫ Δ[X] ▷ (Y ⊗ X)) ⊗≫
            X ◁ ((β_ X Y).hom ▷ X) ⊗≫ X ◁ (Y ◁ μ[X]) ⊗≫ a ▷ X := by monoidal
        _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ ((X ⊗ Y) ◁ η[X] ≫ (β_ X Y).hom ▷ X) ⊗≫
              X ◁ Y ◁ μ[X] ⊗≫ a ▷ X := by
              rw [whisker_exchange]
              monoidal
        _ = 𝟙 _ ⊗≫ Δ[X] ▷ Y ⊗≫ X ◁ (β_ X Y).hom ⊗≫
              X ◁ Y ◁ (X ◁ η[X] ≫ μ[X]) ⊗≫ a ▷ X := by
              rw [whisker_exchange]
              monoidal
        _ = _ := by
            rw [MonObj.mul_one]
            monoidal
    rw [← Category.assoc, hn]
    simp only [cross, Category.assoc, reassoc_of% n]
    rw [wind_act ha]
    simp
  rw [hl, hr, K.comul_mul_w, K.comul_braidingInv_wind]

/-- The crossing by right multiplication, turned back. -/
theorem cross_rightAct : K.cross (rightAct X) ≫ (β_ X X).hom = rightMul (K.wInv ≫ (β_ X X).hom) := by
  have hc : coact K.w (rightAct X) = (ρ_ X).inv ≫ X ◁ K.wInv ≫ (α_ X X X).inv ≫
      (β_ X X).inv ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] := by
    have n := BraidedCategory.braiding_naturality_left K.w X
    rw [braiding_tensorUnit_left, BraidedCategory.braiding_tensor_left_hom] at n
    simp only [coact, rightAct, wInv]
    symm
    calc _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫ ((X ⊗ X) ◁ 𝒮[X] ≫ (β_ X X).inv ▷ X) ⊗≫ X ◁ μ[X] := by monoidal
      _ = 𝟙 _ ⊗≫ ((λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ K.w) ⊗≫ (β_ X X).inv ▷ X ⊗≫
          X ◁ (X ◁ 𝒮[X] ≫ μ[X]) := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ K.w ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ ((β_ X X).hom ≫ (β_ X X).inv) ▷ X ⊗≫
          X ◁ (X ◁ 𝒮[X] ≫ μ[X]) := by
          simp only [← Category.assoc] at n ⊢
          rw [← n]
          monoidal
      _ = _ := by
          rw [Iso.hom_inv_id]
          monoidal
  simp only [cross, rightMul, wind, hc, MonObj.tensorObj.mul_def, tensorμ]
  calc _ = (β_ X X).inv ⊗≫ X ◁ X ◁ K.wInv ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        ((X ⊗ X) ◁ μ[X] ≫ μ[X] ▷ X) ≫ (β_ X X).hom := by monoidal
    _ = (β_ X X).inv ⊗≫ X ◁ X ◁ K.wInv ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        ((μ[X] ⊗ₘ μ[X]) ≫ (β_ X X).hom) := by
        rw [whisker_exchange, ← tensorHom_def]
    _ = 𝟙 _ ⊗≫ ((β_ X X).inv ▷ 𝟙_ C ≫ (X ⊗ X) ◁ K.wInv) ⊗≫ X ◁ (β_ X X).inv ▷ X ⊗≫
        (β_ (X ⊗ X) (X ⊗ X)).hom ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [BraidedCategory.braiding_naturality]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ K.wInv ⊗≫ (β_ X X).inv ▷ (X ⊗ X) ⊗≫
        X ◁ ((β_ X X).inv ≫ (β_ X X).hom) ▷ X ⊗≫ (β_ X X).hom ▷ X ▷ X ⊗≫
        (X ⊗ X) ◁ (β_ X X).hom ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [← whisker_exchange]
        simp only [BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ K.wInv ⊗≫
        ((β_ X X).inv ≫ (β_ X X).hom) ▷ (X ⊗ X) ⊗≫ (X ⊗ X) ◁ (β_ X X).hom ⊗≫
        X ◁ (β_ X X).hom ▷ X ⊗≫ (μ[X] ⊗ₘ μ[X]) := by
        conv_lhs => rw [Iso.inv_hom_id]
        monoidal
    _ = _ := by
        rw [Iso.inv_hom_id]
        monoidal

/-- A free factor crosses the adjoint module by a right multiplication and a crossing. -/
theorem cross_adjoint :
    K.cross (adjointAct X) = rightMul (K.wInv ≫ (β_ X X).hom) ≫ K.cross μ[X] := by
  rw [← K.cross_rightAct]
  simp only [cross, adjointAct, K.wind_compAct, Category.assoc, Iso.hom_inv_id_assoc]

/-- The crossing commutes with equal linear endomorphisms of both factors. -/
theorem tensor_cross (q : X ⟶ X) (hl : X ◁ q ≫ μ[X] = μ[X] ≫ q)
    (hr : q ▷ X ≫ μ[X] = μ[X] ≫ q) :
    (q ⊗ₘ q) ≫ K.cross μ[X] = K.cross μ[X] ≫ (q ⊗ₘ q) := by
  have h1 : X ◁ q ≫ wind K.w μ[X] = wind K.w μ[X] ≫ X ◁ q := (wind_natural hl K.w).symm
  have h2 : q ▷ X ≫ wind K.w μ[X] = wind K.w μ[X] ≫ q ▷ X := by
    simp only [wind, Category.assoc]
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight, hr,
      comp_whiskerRight]
  simp only [cross]
  rw [BraidedCategory.braiding_inv_naturality_assoc, tensorHom_def, Category.assoc, h1,
    reassoc_of% h2, Category.assoc]

/-- The element inverse to the copairing in the monoid `X ⊗ X`, and its value under the crossing. -/
theorem wInv_braiding : K.wInv ≫ (β_ X X).hom =
    η[X] ≫ K.ribbon.hom ≫ Δ[X] ≫ (K.ribbon.inv ⊗ₘ K.ribbon.inv) := by
  have e : (η[X] ≫ K.ribbon.hom ≫ Δ[X] ≫ (K.ribbon.inv ⊗ₘ K.ribbon.inv)) ≫ K.cross μ[X] =
      η[X] ≫ Δ[X] := by
    simp only [Category.assoc]
    rw [K.tensor_cross _ K.mul_ribbonInv K.ribbonInv_mul, cross,
      ← Category.assoc (Δ[X]), K.comul_braidingInv_wind]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
      MonoidalCategory.id_tensorHom_id, Category.comp_id, Iso.hom_inv_id_assoc]
  have e' : (K.wInv ≫ (β_ X X).hom) ≫ K.cross μ[X] = η[X] ≫ Δ[X] := by
    rw [cross, Category.assoc, Iso.hom_inv_id_assoc, wind_mul_eq, K.wInv_w,
      BimonObj.one_comul, MonObj.tensorObj.one_def]
  have h := congrArg (· ≫ K.crossInv μ[X]) (e'.trans e.symm)
  simpa only [Category.assoc, K.cross_crossInv IsModule.mul, Category.comp_id] using h

/-- The inverse of the copairing commutes with coproducts. -/
theorem wInv_braiding_commute :
    (ρ_ X).inv ≫ (Δ[X] ⊗ₘ (K.wInv ≫ (β_ X X).hom)) ≫ μ[X ⊗ X] =
      (λ_ X).inv ≫ ((K.wInv ≫ (β_ X X).hom) ⊗ₘ Δ[X]) ≫ μ[X ⊗ X] := by
  rw [K.wInv_braiding, comul_mul_pairElem _ _ K.mul_ribbon K.mul_ribbonInv,
    pairElem_mul_comul _ _ K.ribbon_mul K.ribbonInv_mul]

/-- The inverse copairing cancels the copairing in `X ⊗ X`. -/
theorem wInv_braiding_mul_w :
    (λ_ (𝟙_ C)).inv ≫ ((K.wInv ≫ (β_ X X).hom) ⊗ₘ K.w) ≫ μ[X ⊗ X] =
      η[X] ≫ Δ[X] := by
  have e : (K.ribbon.inv ⊗ₘ K.ribbon.inv) ▷ (X ⊗ X) ≫ μ[X ⊗ X] =
      μ[X ⊗ X] ≫ (K.ribbon.inv ⊗ₘ K.ribbon.inv) := by
    rw [MonObj.tensorObj.mul_def, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom,
      K.ribbonInv_mul, Category.assoc, tensorHom_comp_tensorHom]
  rw [K.wInv_braiding]
  calc _ = (η[X] ≫ K.ribbon.hom) ≫ (ρ_ X).inv ≫ (Δ[X] ⊗ₘ K.w) ≫
        (K.ribbon.inv ⊗ₘ K.ribbon.inv) ▷ (X ⊗ X) ≫ μ[X ⊗ X] := by
        rw [← tensorHom_id (K.ribbon.inv ⊗ₘ K.ribbon.inv) (X ⊗ X),
          tensorHom_comp_tensorHom_assoc, Category.comp_id, rightUnitor_inv_naturality_assoc,
          ← tensorHom_id (η[X] ≫ K.ribbon.hom) (𝟙_ C), tensorHom_comp_tensorHom_assoc,
          Category.id_comp]
        simp [unitors_inv_equal]
    _ = _ := by
        rw [e, ← Category.assoc (Δ[X] ⊗ₘ K.w), ← Category.assoc (ρ_ X).inv, K.comul_mul_w]
        simp

end RibbonData

end HandleCalculus.FreeBP
