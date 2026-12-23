/-
Copairings inserted between a free factor and a module.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Action
import Canon.Lemmas.HandleCalculus.BPHopf.Linear

/-!
# Windings by a copairing

An element `u` of `X ⊗ X` and an action give a coaction of `X` on the module, a winding of a free
factor around the module, and, after the inverse braiding, the crossing of the free factor past the
module.  The axiom `(r7)` makes this crossing multiplicative in the module.

## Main definitions

* `HandleCalculus.FreeBP.RibbonData`: the ribbon morphism and copairing with the axioms used.
* `coact`, `wind`, `lift`: insertions of an element.
* `RibbonData.cross`, `RibbonData.crossInv`: the crossing and its inverse.

## Main results

* `RibbonData.cross_tensor`: the crossing is multiplicative in the module.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra CategoryTheory.BPHopfObj
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Y Z W : C}

/-- The part of a BP Hopf algebra by which chords exchange their heights. -/
structure RibbonData (X : C) [HopfObj X] extends Integrals X where
  /-- The ribbon morphism. -/
  ribbon : X ≅ X
  /-- The copairing. -/
  w : 𝟙_ C ⟶ X ⊗ X
  ribbon_antipode : ribbon.hom ≫ 𝒮[X] = 𝒮[X] ≫ ribbon.hom
  ribbon_counit : ribbon.hom ≫ ε[X] = ε[X]
  ribbon_mul : ribbon.hom ▷ X ≫ μ[X] = μ[X] ≫ ribbon.hom
  mul_ribbon : X ◁ ribbon.hom ≫ μ[X] = μ[X] ≫ ribbon.hom
  w_eq : w = η[X] ≫ ribbon.inv ≫ Δ[X] ≫ (ribbon.hom ⊗ₘ ribbon.hom)
  w_comul : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X)
  w_comul' : w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
    w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom ≫
      (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X]
  w_counit_left : w ≫ ε[X] ▷ X ≫ (λ_ X).hom = η[X]
  w_counit_right : w ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X]
  ribbonInv_comul : ribbon.inv ≫ Δ[X] =
    Δ[X] ≫ (β_ X X).inv ≫ monodromy w ≫ (ribbon.inv ⊗ₘ ribbon.inv)
  braiding_linear : ∀ {Z : C} (b : X ⊗ Z ⟶ Z), IsModule b →
    IsLinear (tensorAct (adjointAct X) b) (tensorAct b (adjointAct X)) (β_ X Z).hom
  comul_linear : IsLinear (adjointAct X) (tensorAct (adjointAct X) (adjointAct X)) Δ[X]
  w_linear : IsLinear (trivialAct X (𝟙_ C)) (tensorAct (adjointAct X) (adjointAct X)) w
  ribbon_linear : IsLinear (adjointAct X) (adjointAct X) ribbon.hom
  w_reversal : w ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom = w
  Lam_linear : IsLinear (trivialAct X (𝟙_ C)) (adjointAct X) Lam
  lam_linear : IsLinear (adjointAct X) (trivialAct X (𝟙_ C)) lam

/-- The data of a BP Hopf algebra. -/
def RibbonData.ofBP (H : BPHopfObj X) : letI := H.hopf
    RibbonData X :=
  letI := H.hopf
  ⟨BP.integrals H, H.ribbon, H.copairing, H.ribbon_antipode, H.ribbon_counit, H.ribbon_mul,
    BP.mul_ribbon' H, H.copairing_eq, H.copairing_comul, BP.copairing_comul' H,
    BP.copairing_counit_left H, BP.copairing_counit_right H, H.ribbonInv_comul,
    BP.braiding_linear H, BP.comul_linear H, BP.copairing_linear H, BP.ribbon_linear H,
    BP.copairing_reversal H, BP.cointegral_linear H, BP.integral_linear H⟩

/-- The coaction given by an element and an action. -/
def coact (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) : Y ⟶ X ⊗ Y :=
  (λ_ Y).inv ≫ u ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ a

/-- A free factor wound around a module. -/
def wind (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) : X ⊗ Y ⟶ X ⊗ Y :=
  X ◁ coact u a ≫ (α_ X X Y).inv ≫ μ[X] ▷ Y

/-- An element inserted before a map to a free factor, and multiplied into it from the left. -/
def lift (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) (F : Y ⊗ W ⟶ X ⊗ Z) : Y ⊗ W ⟶ X ⊗ Z :=
  coact u a ▷ W ≫ (α_ X Y W).hom ≫ X ◁ F ≫ (α_ X X Z).inv ≫ μ[X] ▷ Z

/-- The unit element gives the trivial coaction. -/
theorem coact_one {a : X ⊗ Y ⟶ Y} (ha : IsModule a) :
    coact ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) a = unitNext X Y := by
  simp only [coact, unitNext, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ η[X] ▷ (𝟙_ C ⊗ Y) ⊗≫ X ◁ (η[X] ▷ Y ≫ a) := by monoidal
    _ = _ := by
        rw [ha.one_act]
        monoidal

/-- Two elements inserted by one action. -/
theorem coact_coact {a : X ⊗ Y ⟶ Y} (ha : IsModule a) (u v : 𝟙_ C ⟶ X ⊗ X) :
    coact u a ≫ X ◁ coact v a ≫ (α_ X X Y).inv ≫ μ[X] ▷ Y =
      coact (u ≫ monodromy v) a := by
  have e : X ◁ a ≫ a = (α_ X X Y).inv ≫ μ[X] ▷ Y ≫ a := by
    rw [ha.mul_act, Iso.inv_hom_id_assoc]
  simp only [coact, monodromy, insertCopairing, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ u ▷ Y ⊗≫ X ◁ (a ≫ (λ_ Y).inv ≫ v ▷ Y) ⊗≫
        ((X ⊗ X) ◁ a ≫ μ[X] ▷ Y) := by monoidal
    _ = 𝟙 _ ⊗≫ u ▷ Y ⊗≫ X ◁ ((λ_ (X ⊗ Y)).inv ≫ v ▷ (X ⊗ Y) ≫ (X ⊗ X) ◁ a) ⊗≫
        μ[X] ▷ (X ⊗ Y) ⊗≫ X ◁ a := by
        rw [← whisker_exchange v a, whisker_exchange μ[X] a]
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ Y ⊗≫ X ◁ v ▷ (X ⊗ Y) ⊗≫
        ((X ⊗ X) ◁ (X ◁ a) ≫ μ[X] ▷ (X ⊗ Y)) ⊗≫ X ◁ a := by monoidal
    _ = 𝟙 _ ⊗≫ u ▷ Y ⊗≫ X ◁ v ▷ (X ⊗ Y) ⊗≫ μ[X] ▷ (X ⊗ (X ⊗ Y)) ⊗≫
        X ◁ (X ◁ a ≫ a) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [e]
        monoidal

/-- Two windings in a row. -/
theorem wind_wind_eq (u v : 𝟙_ C ⟶ X ⊗ X) (a b : X ⊗ Y ⟶ Y) :
    wind u a ≫ wind v b =
      X ◁ (coact u a ≫ X ◁ coact v b ≫ (α_ X X Y).inv ≫ μ[X] ▷ Y) ≫ (α_ X X Y).inv ≫
        μ[X] ▷ Y := by
  simp only [wind]
  calc _ = 𝟙 _ ⊗≫ X ◁ coact u a ⊗≫ (μ[X] ▷ Y ≫ X ◁ coact v b) ⊗≫ μ[X] ▷ Y := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ coact u a ⊗≫ (X ⊗ X) ◁ coact v b ⊗≫ (μ[X] ▷ X ≫ μ[X]) ▷ Y := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_assoc]
        monoidal

/-- Windings by one action multiply the elements. -/
theorem wind_wind {a : X ⊗ Y ⟶ Y} (ha : IsModule a) (u v : 𝟙_ C ⟶ X ⊗ X) :
    wind u a ≫ wind v a = wind (u ≫ monodromy v) a := by
  rw [wind_wind_eq, coact_coact ha]
  rfl

/-- Winding by the unit element does nothing. -/
theorem wind_one {a : X ⊗ Y ⟶ Y} (ha : IsModule a) :
    wind ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) a = 𝟙 _ := by
  rw [wind, coact_one ha, unitNext]
  calc _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ Y := by monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

omit [BraidedCategory C] [HopfObj X] in
/-- The coaction is natural in linear maps. -/
theorem coact_natural {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} {f : Y ⟶ Z} (hf : IsLinear a b f)
    (u : 𝟙_ C ⟶ X ⊗ X) : coact u a ≫ X ◁ f = f ≫ coact u b := by
  simp only [IsLinear] at hf
  simp only [coact]
  symm
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ u ▷ Z) ⊗≫ X ◁ b := by monoidal
    _ = 𝟙 _ ⊗≫ u ▷ Y ⊗≫ X ◁ (X ◁ f ≫ b) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [hf]
        monoidal

/-- The winding is natural in linear maps. -/
theorem wind_natural {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z} {f : Y ⟶ Z} (hf : IsLinear a b f)
    (u : 𝟙_ C ⟶ X ⊗ X) : wind u a ≫ X ◁ f = X ◁ f ≫ wind u b := by
  simp only [wind]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← coact_natural hf, Category.assoc, Category.assoc,
    ← whisker_exchange, MonoidalCategory.whiskerLeft_comp]
  monoidal

omit [BraidedCategory C] [HopfObj X] in
/-- A coaction of an action on a first factor. -/
theorem coact_actLeft (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) (Z : C) :
    coact u (actLeft a Z) = coact u a ▷ Z ≫ (α_ X Y Z).hom := by
  simp only [coact, actLeft]
  monoidal

omit [HopfObj X] in
/-- A coaction of an action on a second factor. -/
theorem coact_actRight (u : 𝟙_ C ⟶ X ⊗ X) (b : X ⊗ Z ⟶ Z) (Y : C) :
    coact u (actRight Y b) =
      Y ◁ coact u b ≫ (α_ Y X Z).inv ≫ (β_ X Y).inv ▷ Z ≫ (α_ X Y Z).hom := by
  have n := BraidedCategory.braiding_naturality_left u Y
  rw [braiding_tensorUnit_left, BraidedCategory.braiding_tensor_left_hom] at n
  simp only [coact, actRight]
  symm
  calc _ = 𝟙 _ ⊗≫ Y ◁ u ▷ Z ⊗≫ ((Y ⊗ X) ◁ b ≫ (β_ X Y).inv ▷ Z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ u) ▷ Z ⊗≫ (β_ X Y).inv ▷ (X ⊗ Z) ⊗≫
        X ◁ Y ◁ b := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ u ▷ Y ▷ Z ⊗≫ X ◁ (β_ X Y).hom ▷ Z ⊗≫
        ((β_ X Y).hom ≫ (β_ X Y).inv) ▷ (X ⊗ Z) ⊗≫ X ◁ Y ◁ b := by
        simp only [← Category.assoc] at n ⊢
        rw [← n]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

/-- Winding around a first factor. -/
theorem wind_actLeft (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) (Z : C) :
    wind u (actLeft a Z) = (α_ X Y Z).inv ≫ wind u a ▷ Z ≫ (α_ X Y Z).hom := by
  simp only [wind, coact_actLeft]
  monoidal

/-- Winding around a second factor. -/
theorem wind_actRight (u : 𝟙_ C ⟶ X ⊗ X) (b : X ⊗ Z ⟶ Z) (Y : C) :
    wind u (actRight Y b) = (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ wind u b ≫ (α_ Y X Z).inv ≫ (β_ X Y).inv ▷ Z ≫ (α_ X Y Z).hom := by
  have n := BraidedCategory.braiding_inv_naturality_right (X := Y) (f := μ[X])
  simp only [wind, coact_actRight]
  symm
  calc _ = 𝟙 _ ⊗≫ ((β_ X Y).hom ▷ Z ≫ (Y ⊗ X) ◁ coact u b) ⊗≫
        ((Y ◁ μ[X]) ≫ (β_ X Y).inv) ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ Y ◁ coact u b ⊗≫
        ((β_ X Y).hom ▷ X ≫ (α_ Y X X).hom ≫ (β_ (X ⊗ X) Y).inv) ▷ Z ⊗≫ μ[X] ▷ Y ▷ Z ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange, n]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ Y ◁ coact u b ⊗≫
        (((β_ X Y).hom ≫ (β_ X Y).inv) ▷ X) ▷ Z ⊗≫ X ◁ (β_ X Y).inv ▷ Z ⊗≫
          μ[X] ▷ Y ▷ Z ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

/-- Inserting twice with one action inserts the product. -/
theorem lift_lift {a : X ⊗ Y ⟶ Y} (ha : IsModule a) (u v : 𝟙_ C ⟶ X ⊗ X)
    (F : Y ⊗ W ⟶ X ⊗ Z) : lift u a (lift v a F) = lift (u ≫ monodromy v) a F := by
  simp only [lift, ← coact_coact ha]
  calc _ = 𝟙 _ ⊗≫ coact u a ▷ W ⊗≫ X ◁ coact v a ▷ W ⊗≫ X ◁ X ◁ F ⊗≫
        (X ◁ μ[X] ≫ μ[X]) ▷ Z := by monoidal
    _ = 𝟙 _ ⊗≫ coact u a ▷ W ⊗≫ X ◁ coact v a ▷ W ⊗≫
        ((X ⊗ X) ◁ F ≫ μ[X] ▷ (X ⊗ Z)) ⊗≫ μ[X] ▷ Z := by
        rw [show X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] by
          rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

/-- Inserting the unit element does nothing. -/
theorem lift_one {a : X ⊗ Y ⟶ Y} (ha : IsModule a) (F : Y ⊗ W ⟶ X ⊗ Z) :
    lift ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) a F = F := by
  simp only [lift, coact_one ha, unitNext]
  calc _ = 𝟙 _ ⊗≫ (η[X] ▷ (Y ⊗ W) ≫ X ◁ F) ⊗≫ μ[X] ▷ Z := by monoidal
    _ = F ⊗≫ (η[X] ▷ X ≫ μ[X]) ▷ Z := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

namespace RibbonData

variable (K : RibbonData X)

/-- The inverse of the copairing. -/
def wInv : 𝟙_ C ⟶ X ⊗ X :=
  K.w ≫ X ◁ 𝒮[X]

/-- The copairing times its inverse. -/
theorem w_wInv : K.w ≫ monodromy K.wInv = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
  have h := congrArg (· ≫ X ◁ (𝒮[X] ▷ X ≫ μ[X])) K.w_comul
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at h
  rw [HopfObj.antipode_left, MonoidalCategory.whiskerLeft_comp] at h
  have e : insertCopairing K.w ≫ μ[X] ▷ (X ⊗ X) ≫ X ◁ (𝒮[X] ▷ X ≫ μ[X]) =
      monodromy K.wInv := by
    simp only [wInv, monodromy, insertCopairing, tensorHom_def]
    calc _ = 𝟙 _ ⊗≫ X ◁ K.w ▷ X ⊗≫ (μ[X] ▷ (X ⊗ X) ≫ X ◁ (𝒮[X] ▷ X)) ⊗≫ X ◁ μ[X] := by
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  rw [← e, ← h]
  calc K.w ≫ X ◁ ε[X] ≫ X ◁ η[X]
    _ = (K.w ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ η[X] := by simp
    _ = _ := by
        rw [K.w_counit_right, tensorHom_def]
        monoidal

/-- The inverse copairing times the copairing. -/
theorem wInv_w : K.wInv ≫ monodromy K.w = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) :=
  HopfPairing.antipode_monodromy_right K.w K.w_comul K.w_counit_right

/-- The antipode moves from one leg of the copairing to the other. -/
theorem wInv_eq : K.wInv = K.w ≫ 𝒮[X] ▷ X := by
  have hl := HopfPairing.antipode_monodromy_left K.w K.w_comul' K.w_counit_left
  have e : ∀ u : 𝟙_ C ⟶ X ⊗ X, η[X] ≫ unitNext X X ≫ wind u μ[X] = u := fun u => by
    have e1 : unitNext X X ≫ wind u μ[X] = coact u μ[X] := by
      simp only [unitNext, wind]
      calc _ = 𝟙 _ ⊗≫ (η[X] ▷ X ≫ X ◁ coact u μ[X]) ⊗≫ μ[X] ▷ X := by monoidal
        _ = coact u μ[X] ⊗≫ (η[X] ▷ X ≫ μ[X]) ▷ X := by
            rw [← whisker_exchange]
            monoidal
        _ = _ := by
            rw [MonObj.one_mul]
            monoidal
    rw [e1, coact]
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η[X] ≫ u ▷ X) ⊗≫ X ◁ μ[X] := by monoidal
      _ = u ⊗≫ X ◁ (X ◁ η[X] ≫ μ[X]) := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [MonObj.mul_one]
          monoidal
  have hw : wind (K.w ≫ 𝒮[X] ▷ X) μ[X] = wind K.wInv μ[X] := by
    rw [← Category.comp_id (wind (K.w ≫ 𝒮[X] ▷ X) μ[X]), ← wind_one IsModule.mul, ← K.w_wInv,
      ← wind_wind IsModule.mul, ← Category.assoc, wind_wind IsModule.mul, hl,
      wind_one IsModule.mul, Category.id_comp]
  rw [← e K.wInv, ← hw, e]

variable {a : X ⊗ Y ⟶ Y} {b : X ⊗ Z ⟶ Z}

/-- Winding around a composite of actions is winding around one after the other. -/
theorem wind_compAct (c b : X ⊗ Y ⟶ Y) : wind K.w (compAct c b) = wind K.w c ≫ wind K.w b := by
  rw [wind_wind_eq, wind]
  congr 2
  simp only [coact, compAct]
  symm
  calc _ = 𝟙 _ ⊗≫ K.w ▷ Y ⊗≫ X ◁ (c ≫ (λ_ Y).inv ≫ K.w ▷ Y) ⊗≫
        ((X ⊗ X) ◁ b ≫ μ[X] ▷ Y) := by monoidal
    _ = 𝟙 _ ⊗≫ (K.w ≫ insertCopairing K.w ≫ μ[X] ▷ (X ⊗ X)) ▷ Y ⊗≫ X ◁ X ◁ c ⊗≫ X ◁ b := by
        rw [show c ≫ (λ_ Y).inv ≫ K.w ▷ Y =
          (λ_ (X ⊗ Y)).inv ≫ K.w ▷ (X ⊗ Y) ≫ (X ⊗ X) ◁ c by
          rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]]
        simp only [insertCopairing]
        calc _ = 𝟙 _ ⊗≫ K.w ▷ Y ⊗≫ X ◁ K.w ▷ (X ⊗ Y) ⊗≫
              ((X ⊗ X) ◁ (X ◁ c) ≫ μ[X] ▷ (X ⊗ Y)) ⊗≫ X ◁ b := by
              rw [whisker_exchange μ[X] b]
              monoidal
          _ = _ := by
              rw [whisker_exchange]
              monoidal
    _ = _ := by
        rw [← K.w_comul]
        monoidal

/-- A free factor crossing a module. -/
def cross (a : X ⊗ Y ⟶ Y) : Y ⊗ X ⟶ X ⊗ Y :=
  (β_ X Y).inv ≫ wind K.w a

/-- The inverse of the crossing. -/
def crossInv (a : X ⊗ Y ⟶ Y) : X ⊗ Y ⟶ Y ⊗ X :=
  wind K.wInv a ≫ (β_ X Y).hom

/-- The crossing is inverted on the right. -/
theorem cross_crossInv (ha : IsModule a) : K.cross a ≫ K.crossInv a = 𝟙 _ := by
  rw [cross, crossInv, Category.assoc, ← Category.assoc (wind K.w a), wind_wind ha, K.w_wInv,
    wind_one ha, Category.id_comp, Iso.inv_hom_id]

/-- The crossing is inverted on the left. -/
theorem crossInv_cross (ha : IsModule a) : K.crossInv a ≫ K.cross a = 𝟙 _ := by
  rw [cross, crossInv, Category.assoc, Iso.hom_inv_id_assoc, wind_wind ha, K.wInv_w, wind_one ha]

/-- The crossing with a trivial action is the inverse braiding. -/
theorem cross_trivial : K.cross (trivialAct X Y) = (β_ X Y).inv := by
  have h : wind K.w (trivialAct X Y) = 𝟙 _ := by
    simp only [wind, coact, trivialAct]
    calc _ = 𝟙 _ ⊗≫ X ◁ (K.w ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ▷ Y ⊗≫ μ[X] ▷ Y := by monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ Y := by
          rw [K.w_counit_right]
          monoidal
      _ = _ := by
          rw [MonObj.mul_one]
          monoidal
  rw [cross, h, Category.comp_id]

/-- The inverse crossing with a trivial action is the braiding. -/
theorem crossInv_trivial : K.crossInv (trivialAct X Y) = (β_ X Y).hom := by
  have h := congrArg ((β_ X Y).hom ≫ ·) (K.cross_crossInv (IsModule.trivial (Y := Y)))
  simp only [K.cross_trivial, Iso.hom_inv_id_assoc, Category.comp_id] at h
  exact h

/-- The crossing is natural in linear maps. -/
theorem cross_natural {f : Y ⟶ Z} (hf : IsLinear a b f) :
    f ▷ X ≫ K.cross b = K.cross a ≫ X ◁ f := by
  rw [cross, cross, Category.assoc, wind_natural hf,
    BraidedCategory.braiding_inv_naturality_left_assoc]

/-- The inverse crossing is natural in linear maps. -/
theorem crossInv_natural {f : Y ⟶ Z} (hf : IsLinear a b f) :
    X ◁ f ≫ K.crossInv b = K.crossInv a ≫ f ▷ X := by
  rw [crossInv, crossInv, Category.assoc, ← BraidedCategory.braiding_naturality_right,
    reassoc_of% (wind_natural hf K.wInv)]

/-- The crossing past a tensor product is one crossing after the other. -/
theorem cross_tensor (a : X ⊗ Y ⟶ Y) (b : X ⊗ Z ⟶ Z) :
    K.cross (tensorAct a b) = (α_ Y Z X).hom ≫ Y ◁ K.cross b ≫ (α_ Y X Z).inv ≫
      K.cross a ▷ Z ≫ (α_ X Y Z).hom := by
  simp only [cross, tensorAct, K.wind_compAct, wind_actLeft, wind_actRight,
    BraidedCategory.braiding_tensor_right_inv, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
    inv_hom_whiskerRight_assoc]

/-- The crossing past a factor next to the unit is the coaction. -/
theorem nextUnit_cross (a : X ⊗ Y ⟶ Y) : nextUnit X Y ≫ K.cross a = coact K.w a := by
  simp only [nextUnit, cross, wind]
  calc _ = 𝟙 _ ⊗≫ (Y ◁ η[X] ≫ (β_ X Y).inv) ⊗≫ X ◁ coact K.w a ⊗≫ μ[X] ▷ Y := by monoidal
    _ = 𝟙 _ ⊗≫ (η[X] ▷ Y ≫ X ◁ coact K.w a) ⊗≫ μ[X] ▷ Y := by
        rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
        monoidal
    _ = coact K.w a ⊗≫ (η[X] ▷ X ≫ μ[X]) ▷ Y := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

/-- A product crosses by its second factor, the first one passing plainly. -/
theorem mul_cross (a : X ⊗ Y ⟶ Y) :
    Y ◁ μ[X] ≫ K.cross a = (α_ Y X X).inv ≫ (β_ X Y).inv ▷ X ≫ (α_ X Y X).hom ≫
      X ◁ K.cross a ≫ (α_ X X Y).inv ≫ μ[X] ▷ Y := by
  simp only [cross, wind]
  rw [BraidedCategory.braiding_inv_naturality_right_assoc,
    BraidedCategory.braiding_tensor_left_inv]
  calc _ = 𝟙 _ ⊗≫ (β_ X Y).inv ▷ X ⊗≫ X ◁ (β_ X Y).inv ⊗≫
        (μ[X] ▷ Y ≫ X ◁ coact K.w a) ⊗≫ μ[X] ▷ Y := by monoidal
    _ = 𝟙 _ ⊗≫ (β_ X Y).inv ▷ X ⊗≫ X ◁ (β_ X Y).inv ⊗≫ (X ⊗ X) ◁ coact K.w a ⊗≫
        (μ[X] ▷ X ≫ μ[X]) ▷ Y := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_assoc]
        monoidal

end RibbonData

end HandleCalculus.FreeBP
