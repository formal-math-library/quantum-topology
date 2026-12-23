/-
The crossings are linear for the actions of prefixes of the ends, and pass an inserted copairing.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Twisted

/-!
# Linearity of crossings and the insertion identities

An element acts on a chord through the trivial, the regular or the adjoint action, according to the
number of ends of the chord among the ends acted on.  The crossings are linear for the pairs of
these actions that occur, and a copairing inserted before the inverse of one crossing gives another.

## Main results

* `RibbonData.cross_linear_trivial`, `cross_linear_regular_adjoint`, `cross_linear_adjoint`.
* `RibbonData.lift_braiding`, `lift_crossInv_mul`, `lift_crossInv_adjoint`: the insertions.
* `RibbonData.rightMul_cross`, `cross_adjoint_cross`: two crossings in a row.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra CategoryTheory.BPHopfObj
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X : C} [HopfObj X] {Y Z W : C}

/-- Every module is linear for the inverse crossing past a factor acted on trivially. -/
theorem braidingInv_linear_trivial (a : X ⊗ Y ⟶ Y) (Z : C) :
    IsLinear (tensorAct (trivialAct X Z) a) (tensorAct a (trivialAct X Z)) (β_ Y Z).inv := by
  simp [IsLinear, tensorAct_trivial_left, tensorAct_trivial_right, actRight_eq]

/-- An inserted map commutes with linear maps applied before it. -/
theorem coact_linear {a b : X ⊗ Y ⟶ Y} (h : IsLinear (tensorAct (adjointAct X) b) b a)
    {u : 𝟙_ C ⟶ X ⊗ X}
    (hu : IsLinear (trivialAct X (𝟙_ C)) (tensorAct (adjointAct X) (adjointAct X)) u) :
    IsLinear b (tensorAct (adjointAct X) b) (coact u a) := by
  rw [coact, ← tensorHom_id u, ← id_tensorHom X a]
  exact (leftUnitor_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
    ((hu.tensor (IsLinear.id b)).comp (associator_linear.comp ((IsLinear.id _).tensor h)))

/-- A winding is linear if its action is. -/
theorem wind_linear {a b : X ⊗ Y ⟶ Y} (h : IsLinear (tensorAct (adjointAct X) b) b a)
    {u : 𝟙_ C ⟶ X ⊗ X}
    (hu : IsLinear (trivialAct X (𝟙_ C)) (tensorAct (adjointAct X) (adjointAct X)) u) :
    IsLinear (tensorAct (adjointAct X) b) (tensorAct (adjointAct X) b) (wind u a) := by
  rw [wind, ← tensorHom_id μ[X], ← id_tensorHom X (coact u a)]
  exact ((IsLinear.id _).tensor (coact_linear h hu)).comp
    ((associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
      (mul_linear_adjoint_adjoint.tensor (IsLinear.id _)))

/-- An insertion is linear if its parts are. -/
theorem lift_linear {a b : X ⊗ Y ⟶ Y} (h : IsLinear (tensorAct (adjointAct X) b) b a)
    {u : 𝟙_ C ⟶ X ⊗ X}
    (hu : IsLinear (trivialAct X (𝟙_ C)) (tensorAct (adjointAct X) (adjointAct X)) u)
    {c : X ⊗ W ⟶ W} {c' : X ⊗ X ⟶ X} {d : X ⊗ Z ⟶ Z} {F : Y ⊗ W ⟶ X ⊗ Z}
    (hF : IsLinear (tensorAct b c) (tensorAct c' d) F) {c'' : X ⊗ X ⟶ X}
    (hm : IsLinear (tensorAct (adjointAct X) c') c'' μ[X]) :
    IsLinear (tensorAct b c) (tensorAct c'' d) (lift u a F) := by
  simp only [lift, ← tensorHom_id, ← id_tensorHom]
  exact ((coact_linear h hu).tensor (IsLinear.id c)).comp (associator_linear.comp
    (((IsLinear.id _).tensor hF).comp
      ((associator_linear.inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)).comp
        (hm.tensor (IsLinear.id _)))))

/-- Right multiplications multiply the elements. -/
theorem rightMul_rightMul (u v : 𝟙_ C ⟶ X ⊗ X) :
    rightMul u ≫ rightMul v = rightMul ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ μ[X ⊗ X]) := by
  simp only [rightMul]
  calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ u ⊗≫ (μ[X ⊗ X] ▷ 𝟙_ C ≫ (X ⊗ X) ◁ v) ⊗≫ μ[X ⊗ X] := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ u ⊗≫ ((X ⊗ X) ⊗ (X ⊗ X)) ◁ v ⊗≫
        (μ[X ⊗ X] ▷ (X ⊗ X) ≫ μ[X ⊗ X]) := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_assoc, tensorHom_def u v]
        monoidal

/-- Right multiplication commutes with left multiplication of the first factor. -/
theorem mul_rightMul (u : 𝟙_ C ⟶ X ⊗ X) :
    μ[X] ▷ X ≫ rightMul u =
      (α_ X X X).hom ≫ X ◁ rightMul u ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
  simp only [rightMul, MonObj.tensorObj.mul_def, tensorμ, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ (μ[X] ▷ (X ⊗ 𝟙_ C) ≫ X ◁ (X ◁ u)) ⊗≫
        X ◁ (β_ X X).hom ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ (X ◁ u) ⊗≫ (μ[X] ▷ ((X ⊗ X) ⊗ X) ≫ X ◁ ((β_ X X).hom ▷ X)) ⊗≫
        μ[X] ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ X ◁ (X ◁ u) ⊗≫ X ◁ X ◁ (β_ X X).hom ▷ X ⊗≫
        ((μ[X] ▷ X ≫ μ[X]) ▷ (X ⊗ X)) ⊗≫ X ◁ μ[X] := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ X ◁ (X ◁ u) ⊗≫ X ◁ X ◁ (β_ X X).hom ▷ X ⊗≫ X ◁ μ[X] ▷ (X ⊗ X) ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
        rw [MonObj.mul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ X ◁ (X ◁ u) ⊗≫ X ◁ X ◁ (β_ X X).hom ▷ X ⊗≫
        X ◁ (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) ⊗≫ μ[X] ▷ X := by
        conv_lhs => rw [← whisker_exchange]
        monoidal
    _ = _ := by monoidal

/-- An insertion commutes with a map after it that commutes with left multiplication. -/
theorem lift_comp (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) (F : Y ⊗ W ⟶ X ⊗ Z) {V : C}
    (G : X ⊗ Z ⟶ X ⊗ V)
    (hG : μ[X] ▷ Z ≫ G = (α_ X X Z).hom ≫ X ◁ G ≫ (α_ X X V).inv ≫ μ[X] ▷ V) :
    lift u a (F ≫ G) = lift u a F ≫ G := by
  simp [lift, hG]

/-- A map next to the unit, multiplied into it from the left, is the map. -/
theorem unitNext_mul (f : Y ⟶ X ⊗ Z) :
    unitNext X Y ≫ X ◁ f ≫ (α_ X X Z).inv ≫ μ[X] ▷ Z = f := by
  simp only [unitNext]
  calc _ = 𝟙 _ ⊗≫ (η[X] ▷ Y ≫ X ◁ f) ⊗≫ μ[X] ▷ Z := by monoidal
    _ = f ⊗≫ (η[X] ▷ X ≫ μ[X]) ▷ Z := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

/-- The coaction is the winding next to the unit. -/
theorem unitNext_wind (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) :
    unitNext X Y ≫ wind u a = coact u a := by
  rw [wind, unitNext_mul]

/-- An insertion by a product of coactions is one insertion after the other. -/
theorem lift_of_coact {u v v' : 𝟙_ C ⟶ X ⊗ X} {p c b : X ⊗ Y ⟶ Y}
    (h : coact u p = coact v c ≫ X ◁ coact v' b ≫ (α_ X X Y).inv ≫ μ[X] ▷ Y)
    (F : Y ⊗ W ⟶ X ⊗ Z) : lift u p F = lift v c (lift v' b F) := by
  simp only [lift, h]
  calc _ = 𝟙 _ ⊗≫ coact v c ▷ W ⊗≫ X ◁ coact v' b ▷ W ⊗≫
        (μ[X] ▷ (Y ⊗ W) ≫ X ◁ F) ⊗≫ μ[X] ▷ Z := by monoidal
    _ = 𝟙 _ ⊗≫ coact v c ▷ W ⊗≫ X ◁ coact v' b ▷ W ⊗≫ (X ⊗ X) ◁ F ⊗≫
        (μ[X] ▷ X ≫ μ[X]) ▷ Z := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_assoc]
        monoidal

/-- An insertion next to the unit of the factor passing by. -/
theorem nextUnit_lift (u : 𝟙_ C ⟶ X ⊗ X) (a : X ⊗ Y ⟶ Y) (F : Y ⊗ X ⟶ X ⊗ Z) :
    nextUnit X Y ≫ lift u a F =
      coact u a ≫ X ◁ (nextUnit X Y ≫ F) ≫ (α_ X X Z).inv ≫ μ[X] ▷ Z := by
  simp only [nextUnit, lift]
  calc _ = 𝟙 _ ⊗≫ (Y ◁ η[X] ≫ coact u a ▷ X) ⊗≫ X ◁ F ⊗≫ μ[X] ▷ Z := by monoidal
    _ = _ := by
        rw [whisker_exchange]
        monoidal

namespace RibbonData

variable (K : RibbonData X)

/-- The crossing past a module passes a factor acted on trivially. -/
theorem cross_linear_trivial (a : X ⊗ Y ⟶ Y) :
    IsLinear (tensorAct (trivialAct X Y) μ[X]) (tensorAct μ[X] (trivialAct X Y)) (K.cross a) := by
  rw [tensorAct_trivial_left, tensorAct_trivial_right]
  simp [IsLinear, actLeft, actRight, K.mul_cross]

include K in
/-- The inverse crossing with the adjoint action passes any module linearly. -/
theorem braidingInv_linear {b : X ⊗ Z ⟶ Z} (hb : IsModule b) :
    IsLinear (tensorAct b (adjointAct X)) (tensorAct (adjointAct X) b) (β_ X Z).inv :=
  (K.braiding_linear b hb).inverse (Iso.hom_inv_id _) (Iso.inv_hom_id _)

/-- The crossing is linear from a module and the adjoint action. -/
theorem cross_linear_adjoint_right {a b : X ⊗ Y ⟶ Y} (hb : IsModule b)
    (h : IsLinear (tensorAct (adjointAct X) b) b a) :
    IsLinear (tensorAct b (adjointAct X)) (tensorAct (adjointAct X) b) (K.cross a) :=
  (K.braidingInv_linear hb).comp (wind_linear h K.w_linear)

/-- The crossing past the algebra, from the regular and the adjoint action. -/
theorem cross_linear_regular_adjoint :
    IsLinear (tensorAct μ[X] (adjointAct X)) (tensorAct (adjointAct X) μ[X]) (K.cross μ[X]) :=
  K.cross_linear_adjoint_right IsModule.mul IsModule.mul.act_linear

/-- The crossing past the adjoint module is linear for the regular actions. -/
theorem cross_linear_adjoint :
    IsLinear (tensorAct μ[X] μ[X]) (tensorAct μ[X] μ[X]) (K.cross (adjointAct X)) := by
  rw [K.cross_adjoint]
  exact (rightMul_linear _).comp (K.cross_linear IsModule.mul)

/-- The inverse braiding next to the unit of the free factor. -/
theorem unitNext_cross_adjoint :
    unitNext X X ≫ K.cross (adjointAct X) = nextUnit X X := by
  have h := K.cross_natural (one_linear (X := X))
  rw [K.cross_trivial] at h
  simp only [unitNext, nextUnit, Category.assoc, h, braiding_inv_tensorUnit_right]
  simp

/-- The crossing past the algebra next to the unit is right multiplication by the copairing. -/
theorem unitNext_cross_mul : unitNext X X ≫ K.cross μ[X] = nextUnit X X ≫ rightMul K.w := by
  have h : unitNext X X ≫ (β_ X X).inv = nextUnit X X := by
    simp only [unitNext, nextUnit, Category.assoc]
    rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
    simp
  rw [cross, reassoc_of% h]
  simp only [nextUnit, wind, coact, rightMul, MonObj.tensorObj.mul_def, tensorμ, tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ X ◁ (𝟙_ C ◁ η[X] ≫ K.w ▷ X) ⊗≫ X ◁ X ◁ μ[X] ⊗≫ μ[X] ▷ X := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫ X ◁ X ◁ (X ◁ η[X] ≫ μ[X]) ⊗≫ μ[X] ▷ X := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫ μ[X] ▷ X := by
        rw [MonObj.mul_one]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫ X ◁ ((η[X] ▷ X ≫ (β_ X X).hom)) ▷ X ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
        rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
        symm
        calc _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫ ((X ⊗ X) ◁ η[X] ▷ X ≫ μ[X] ▷ (X ⊗ X)) ⊗≫
              X ◁ μ[X] := by monoidal
          _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫ μ[X] ▷ X ⊗≫ X ◁ (η[X] ▷ X ≫ μ[X]) := by
              rw [whisker_exchange]
              monoidal
          _ = _ := by
              rw [MonObj.one_mul]
              monoidal
    _ = _ := by
        symm
        calc _ = 𝟙 _ ⊗≫ X ◁ (η[X] ▷ 𝟙_ C ≫ X ◁ K.w) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
              (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by monoidal
          _ = _ := by
              rw [← whisker_exchange]
              monoidal

/-- The right multiplications by the inverse and by the copairing cancel. -/
theorem rightMul_w_inv : rightMul K.w ≫ rightMul (K.wInv ≫ (β_ X X).hom) = 𝟙 _ := by
  have hi : rightMul (K.wInv ≫ (β_ X X).hom) ≫ rightMul K.w = 𝟙 _ := by
    rw [rightMul_rightMul, K.wInv_braiding_mul_w, BimonObj.one_comul, rightMul, MonObj.mul_one,
      Iso.inv_hom_id]
  have hp := K.cross_rightAct (X := X)
  have e : rightMul K.w = ((β_ X X).inv ≫ K.crossInv (rightAct X)) := by
    have h := congrArg (((β_ X X).inv ≫ K.crossInv (rightAct X)) ≫ ·) hi
    rw [← hp] at h
    simpa [reassoc_of% (K.crossInv_cross (IsModule.right (X := X)))] using h
  rw [e, ← hp]
  simp [reassoc_of% (K.crossInv_cross (IsModule.right (X := X)))]

/-- Right multiplication by the inverse of the copairing undoes that by the copairing. -/
theorem rightMul_inv_w : rightMul (K.wInv ≫ (β_ X X).hom) ≫ rightMul K.w = 𝟙 _ := by
  rw [rightMul_rightMul, K.wInv_braiding_mul_w, BimonObj.one_comul, rightMul, MonObj.mul_one,
    Iso.inv_hom_id]

/-- The two crossings that make up the crossing past the adjoint module commute. -/
theorem rightMul_cross :
    rightMul (K.wInv ≫ (β_ X X).hom) ≫ K.cross μ[X] =
      K.cross μ[X] ≫ rightMul (K.wInv ≫ (β_ X X).hom) := by
  refine IsLinear.ext_generate (i := unitNext X X) (generate_left IsModule.mul)
    ((rightMul_linear _).comp (K.cross_linear IsModule.mul))
    ((K.cross_linear IsModule.mul).comp (rightMul_linear _)) ?_
  rw [← K.cross_adjoint, K.unitNext_cross_adjoint, reassoc_of% K.unitNext_cross_mul,
    K.rightMul_w_inv, Category.comp_id]

/-- A copairing inserted before the braiding gives the crossing past the adjoint module. -/
theorem lift_braiding : lift K.w (adjointAct X) (β_ X X).hom = K.cross (adjointAct X) := by
  refine IsLinear.ext_generate (i := nextUnit X X) (generate_right K.toIntegrals IsModule.adjoint)
    (lift_linear IsModule.adjoint.act_linear K.w_linear (K.braiding_linear _ IsModule.mul)
      IsModule.mul.act_linear)
    (K.cross_linear IsModule.adjoint) ?_
  have h : nextUnit X X ≫ (β_ X X).hom = unitNext X X := by
    simp only [unitNext, nextUnit, Category.assoc]
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
    simp
  rw [nextUnit_lift, h, K.nextUnit_cross]
  calc _ = coact K.w (adjointAct X) ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ X := by
        simp only [unitNext]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

/-- A copairing inserted before the inverse crossing past the algebra. -/
theorem lift_crossInv_mul : lift K.w μ[X] (K.crossInv μ[X]) = K.cross (adjointAct X) := by
  refine IsLinear.ext_generate (i := nextUnit X X) (generate_right K.toIntegrals IsModule.adjoint)
    (lift_linear mul_linear_adjoint_adjoint K.w_linear
      (K.cross_linear_regular_adjoint.inverse (K.cross_crossInv IsModule.mul)
        (K.crossInv_cross IsModule.mul)) IsModule.mul.act_linear)
    (K.cross_linear IsModule.adjoint) ?_
  have hf : nextUnit X X ≫ K.crossInv μ[X] =
      unitNext X X ≫ rightMul (K.wInv ≫ (β_ X X).hom) := by
    have e : unitNext X X ≫ (β_ X X).inv = nextUnit X X := by
      simp only [unitNext, nextUnit, Category.assoc]
      rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
      simp
    rw [← K.cross_rightAct, cross, crossInv]
    simp only [← Category.assoc, e]
    congr 1
    simp only [nextUnit, wind, coact, rightAct, wInv, Category.assoc]
    calc _ = 𝟙 _ ⊗≫ X ◁ ((𝟙_ C ◁ η[X]) ≫ (K.w ≫ X ◁ 𝒮[X]) ▷ X) ⊗≫
          X ◁ X ◁ μ[X] ⊗≫ μ[X] ▷ X := by monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (K.w ≫ X ◁ 𝒮[X]) ⊗≫ X ◁ X ◁ (X ◁ η[X] ≫ μ[X]) ⊗≫ μ[X] ▷ X := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (K.w ≫ X ◁ 𝒮[X]) ⊗≫ μ[X] ▷ X := by
          rw [MonObj.mul_one]
          monoidal
      _ = _ := by
          symm
          calc _ = 𝟙 _ ⊗≫ X ◁ (𝟙_ C ◁ η[X] ≫ K.w ▷ X) ⊗≫
                X ◁ X ◁ ((β_ X X).hom ≫ X ◁ 𝒮[X] ≫ μ[X]) ⊗≫ μ[X] ▷ X := by monoidal
            _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫
                X ◁ X ◁ ((X ◁ η[X] ≫ (β_ X X).hom) ≫ X ◁ 𝒮[X] ≫ μ[X]) ⊗≫ μ[X] ▷ X := by
                rw [whisker_exchange]
                monoidal
            _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫
                X ◁ X ◁ ((η[X] ▷ X ≫ X ◁ 𝒮[X]) ≫ μ[X]) ⊗≫ μ[X] ▷ X := by
                rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
                monoidal
            _ = _ := by
                rw [← whisker_exchange, Category.assoc, MonObj.one_mul]
                monoidal
  have e2 : coact K.w μ[X] ≫ X ◁ (unitNext X X ≫ rightMul (K.wInv ≫ (β_ X X).hom)) ≫
      (α_ X X X).inv ≫ μ[X] ▷ X = coact K.w μ[X] ≫ rightMul (K.wInv ≫ (β_ X X).hom) := by
    have h := mul_rightMul (K.wInv ≫ (β_ X X).hom)
    have s : X ◁ unitNext X X ≫ (α_ X X X).inv ≫ μ[X] ▷ X = 𝟙 _ := by
      calc _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ X := by
            simp only [unitNext]
            monoidal
        _ = _ := by
            rw [MonObj.mul_one]
            monoidal
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      show X ◁ rightMul (K.wInv ≫ (β_ X X).hom) ≫ (α_ X X X).inv ≫ μ[X] ▷ X =
        (α_ X X X).inv ≫ μ[X] ▷ X ≫ rightMul (K.wInv ≫ (β_ X X).hom) by
        rw [h, Iso.inv_hom_id_assoc], reassoc_of% s]
  rw [nextUnit_lift, hf, e2, ← K.nextUnit_cross, Category.assoc, ← K.rightMul_cross,
    ← K.cross_adjoint]

/-- A copairing inserted before the inverse crossing past the adjoint module. -/
theorem lift_crossInv_adjoint : lift K.w μ[X] (K.crossInv (adjointAct X)) = K.cross μ[X] := by
  have hc : K.crossInv (adjointAct X) = K.crossInv μ[X] ≫ rightMul K.w := by
    have h : K.cross (adjointAct X) ≫ (K.crossInv μ[X] ≫ rightMul K.w) = 𝟙 _ := by
      rw [K.cross_adjoint, Category.assoc, reassoc_of% (K.cross_crossInv IsModule.mul),
        K.rightMul_inv_w]
    have e := congrArg (K.crossInv (adjointAct X) ≫ ·) h
    simpa [reassoc_of% (K.crossInv_cross IsModule.adjoint)] using e.symm
  rw [hc, lift_comp _ _ _ _ (mul_rightMul _), K.lift_crossInv_mul, K.cross_adjoint,
    K.rightMul_cross, Category.assoc, K.rightMul_inv_w, Category.comp_id]

/-- Crossing past the adjoint module and then past the algebra lets the copairing act in front. -/
theorem cross_adjoint_cross :
    K.cross (adjointAct X) ≫ K.cross μ[X] = elemAct K.w μ[X] μ[X] := by
  refine IsLinear.ext_generate (i := unitNext X X) (generate_left IsModule.mul)
    (K.cross_linear_adjoint.comp (K.cross_linear IsModule.mul))
    (elemAct_linear K.w_commute IsModule.mul IsModule.mul) ?_
  rw [reassoc_of% K.unitNext_cross_adjoint, K.nextUnit_cross]
  symm
  simp only [elemAct, pairAct, tensorμ, unitNext, coact]
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (η[X] ▷ X) ≫ K.w ▷ (X ⊗ X)) ⊗≫ X ◁ (β_ X X).hom ▷ X ⊗≫
        (μ[X] ⊗ₘ μ[X]) := by monoidal
    _ = 𝟙 _ ⊗≫ K.w ▷ X ⊗≫ X ◁ (X ◁ η[X] ≫ (β_ X X).hom) ▷ X ⊗≫
        (μ[X] ▷ (X ⊗ X) ≫ X ◁ μ[X]) := by
        rw [whisker_exchange, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ K.w ▷ X ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ (X ⊗ X) ⊗≫ X ◁ μ[X] := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

end RibbonData

end HandleCalculus.FreeBP
