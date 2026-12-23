/-
The square of the antipode as a multiplication by the legs of the copairing.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.Doubling
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.JoinNormal

/-!
# The square of the antipode

An invariant element is central, and so the product of the legs of the copairing is the square of
the inverse ribbon element.  Twisted cocommutativity then shows that multiplying an element by the
two legs of the copairing from its two sides is the squared flip of the upper sense.  The integral
form is a trace up to the square of the antipode.

## Main results

* `RibbonData.mul_comm_of_linear`: invariant elements are central.
* `RibbonData.mul_between`: multiplying between the legs of the copairing is the squared flip.
* `RibbonData.mul_lam`: the integral form of a product in the opposite order.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra CategoryTheory.BPHopfObj
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

variable [HopfObj X]

/-- A map convolved from the left is recovered with an antipode. -/
theorem eq_of_comul_mul {G H : X ⟶ X}
    (h : Δ[X] ≫ X ◁ G ≫ μ[X] = H) : G = Δ[X] ≫ (𝒮[X] ⊗ₘ H) ≫ μ[X] := by
  subst h
  symm
  calc _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ (𝒮[X] ▷ X ≫ X ◁ Δ[X]) ⊗≫ X ◁ (X ◁ G) ⊗≫
        (X ◁ μ[X] ≫ μ[X]) := by
        simp only [tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ⊗≫ (𝒮[X] ▷ (X ⊗ X) ≫ X ◁ (X ◁ G)) ⊗≫
        (X ◁ μ[X] ≫ μ[X]) := by
        rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X) ⊗≫ ((𝒮[X] ▷ X) ▷ X ≫ (X ⊗ X) ◁ G) ⊗≫
        (μ[X] ▷ X ≫ μ[X]) := by
        rw [ComonObj.comul_assoc, MonObj.mul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ (Δ[X] ≫ 𝒮[X] ▷ X) ▷ X) ⊗≫ ((X ⊗ X) ◁ G ≫ μ[X] ▷ X) ≫ μ[X] := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X]) ▷ X) ⊗≫ X ◁ G ≫ μ[X] := by
        rw [whisker_exchange μ[X] G]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ⊗≫ (η[X] ▷ X ≫ X ◁ G) ≫ μ[X] := by
        rw [HopfObj.antipode_left]
        monoidal
    _ = G ⊗≫ (η[X] ▷ X ≫ μ[X]) := by
        rw [ComonObj.counit_comul, ← whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

/-- Four factors multiplied in pairs are multiplied with the middle ones first. -/
theorem mul_mul_mul : (μ[X] ⊗ₘ μ[X]) ≫ μ[X] =
    (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫ X ◁ (μ[X] ▷ X ≫ μ[X]) ≫ μ[X] := by
  calc _ = ((X ⊗ X) ◁ μ[X] ≫ μ[X] ▷ X) ≫ μ[X] := by
        rw [tensorHom_def']
    _ = 𝟙 _ ⊗≫ X ◁ X ◁ μ[X] ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (X ◁ μ[X] ≫ μ[X]) ⊗≫ μ[X] := by
        rw [MonObj.mul_assoc]
        monoidal
    _ = _ := by
        rw [show X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] by simp]
        monoidal

/-- An element inserted between two factors that are then multiplied stands between them. -/
theorem monodromy_mul (u : 𝟙_ C ⟶ X ⊗ X) :
    monodromy u ≫ μ[X] = X ◁ ((λ_ X).inv ≫ (u ≫ μ[X]) ▷ X ≫ μ[X]) ≫ μ[X] := by
  rw [monodromy, Category.assoc, mul_mul_mul]
  simp only [insertCopairing]
  monoidal

omit [HopfObj X] in
/-- An element inserted on the left is an element inserted on the right, passed under. -/
theorem insert_left_braiding (u : 𝟙_ C ⟶ X ⊗ X) (Y : C) :
    (λ_ Y).inv ≫ u ▷ Y ≫ (α_ X X Y).hom ≫ X ◁ (β_ X Y).hom =
      (ρ_ Y).inv ≫ Y ◁ u ≫ (α_ Y X X).inv ≫ (β_ X Y).inv ▷ X ≫ (α_ X Y X).hom := by
  have n : u ▷ Y ≫ (β_ (X ⊗ X) Y).hom = (β_ (𝟙_ C) Y).hom ≫ Y ◁ u :=
    BraidedCategory.braiding_naturality_left u Y
  rw [braiding_tensorUnit_left, BraidedCategory.braiding_tensor_left_hom] at n
  symm
  calc _ = 𝟙 _ ⊗≫ ((λ_ Y).hom ≫ (ρ_ Y).inv ≫ Y ◁ u) ⊗≫ (β_ X Y).inv ▷ X ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ u ▷ Y ⊗≫ X ◁ (β_ X Y).hom ⊗≫ ((β_ X Y).hom ≫ (β_ X Y).inv) ▷ X ⊗≫ 𝟙 _ := by
        simp only [← Category.assoc] at n ⊢
        rw [← n]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

namespace RibbonData

variable (K : RibbonData X)

/-- The product is recovered from the adjoint action. -/
theorem adjointAct_mul :
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAct X ▷ X ≫ μ[X] =
      μ[X] := by
  have h : convRight μ[X] 𝒮[X] = adjointAct X := by
    simp only [convRight, adjointAct, compAct, rightAct, tensorHom_def]
    calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (μ[X] ▷ X ≫ X ◁ 𝒮[X]) ≫ μ[X] := by
          monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (β_ X X).hom ⊗≫ (X ⊗ X) ◁ 𝒮[X] ⊗≫ (μ[X] ▷ X ≫ μ[X]) := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [MonObj.mul_assoc]
          monoidal
  have e := convRight_cancel (Y := X) μ[X] (g := 𝒮[X]) (g' := 𝟙 X) (by
    rw [tensorHom_id]
    exact HopfObj.antipode_left X)
  rw [h] at e
  simpa [convRight] using e

include K in
/-- The adjoint action is braided cocommutative. -/
theorem adjointAct_cocomm :
    Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAct X ▷ X =
      Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAct X ≫ (β_ X X).inv := by
  have h := congrArg (X ◁ nextUnit X X ≫ ·) (K.braiding_linear μ[X] IsModule.mul)
  have e₁ : nextUnit X X ≫ (β_ X X).hom = unitNext X X := by
    simp [nextUnit, unitNext]
  have e₂ : X ◁ nextUnit X X ≫ tensorAct (adjointAct X) μ[X] =
      Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫ adjointAct X ▷ X := by
    rw [nextUnit, tensorAct_insert_right, MonObj.mul_one, Iso.inv_hom_id, tensorHom_id]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, e₁, tensorAct_unitNext, ← Category.assoc (X ◁ _),
    e₂] at h
  simp only [Category.assoc] at h
  rw [← cancel_mono (β_ X X).hom]
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h.symm

/-- A product and a reversed product by the inverse antipode. -/
theorem braidingInv_mul_rightUnder :
    X ◁ ((β_ X X).inv ≫ μ[X]) ≫ K.toIntegrals.rightUnder =
      (α_ X X X).inv ≫ K.toIntegrals.rightUnder ▷ X ≫ (β_ X X).inv ≫ μ[X] := by
  rw [BraidedCategory.braiding_inv_naturality_left_assoc, K.toIntegrals.mul_rightUnder_comm,
    BraidedCategory.braiding_tensor_right_inv]
  simp

include K in
/-- The adjoint action through the inverse antipode is the adjoint action. -/
theorem adOp_eq_adjointAct : K.toIntegrals.adOp = adjointAct X := by
  have e : Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAct X ≫ (β_ X X).inv ≫ μ[X] = μ[X] := by
    rw [← reassoc_of% K.adjointAct_cocomm, adjointAct_mul]
  calc _ = 𝟙 _ ⊗≫ Δ[X] ▷ X ⊗≫ X ◁ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ adjointAct X) ⊗≫
        (X ◁ ((β_ X X).inv ≫ μ[X]) ≫ K.toIntegrals.rightUnder) := by
        conv_lhs => rw [Integrals.adOp, ← e]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ▷ X ⊗≫
        ((X ⊗ X) ◁ adjointAct X ≫ K.toIntegrals.rightUnder ▷ X) ⊗≫ (β_ X X).inv ≫ μ[X] := by
        rw [K.braidingInv_mul_rightUnder]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ (Δ[X] ≫ K.toIntegrals.rightUnder) ▷ X) ▷ X ⊗≫
        X ◁ adjointAct X ⊗≫ (β_ X X).inv ≫ μ[X] := by
        rw [whisker_exchange, ComonObj.comul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ▷ X ⊗≫ (η[X] ▷ (X ⊗ X) ≫ X ◁ adjointAct X) ⊗≫
        (β_ X X).inv ≫ μ[X] := by
        rw [Integrals.rightUnder, K.toIntegrals.comul_antiInv_mul]
        monoidal
    _ = 𝟙 _ ⊗≫ adjointAct X ⊗≫ (η[X] ▷ X ≫ (β_ X X).inv) ≫ μ[X] := by
        rw [← whisker_exchange, ComonObj.counit_comul]
        monoidal
    _ = adjointAct X ⊗≫ (X ◁ η[X] ≫ μ[X]) := by
        rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one]
        monoidal

/-- Invariant elements are central. -/
theorem mul_comm_of_linear {e : 𝟙_ C ⟶ X}
    (he : IsLinear (trivialAct X (𝟙_ C)) (adjointAct X) e) :
    (ρ_ X).inv ≫ X ◁ e ≫ μ[X] = (λ_ X).inv ≫ e ▷ X ≫ μ[X] := by
  simp only [IsLinear, trivialAct] at he
  calc _ = 𝟙 _ ⊗≫ (X ◁ e ≫ Δ[X] ▷ X) ⊗≫ X ◁ (β_ X X).hom ⊗≫ adjointAct X ▷ X ≫ μ[X] := by
        conv_lhs => rw [← adjointAct_mul (X := X)]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ▷ 𝟙_ C ⊗≫ X ◁ (X ◁ e ≫ (β_ X X).hom) ⊗≫ adjointAct X ▷ X ≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ (X ◁ e ≫ adjointAct X) ▷ X ≫ μ[X] := by
        rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ⊗≫ e ▷ X ≫ μ[X] := by
        rw [he]
        monoidal
    _ = _ := by
        rw [ComonObj.counit_comul]
        monoidal

/-- The product of the legs of the copairing is the squared inverse ribbon element. -/
theorem w_mul : K.w ≫ μ[X] = η[X] ≫ K.ribbon.inv ≫ K.ribbon.inv := by
  have hc : IsLinear (trivialAct X (𝟙_ C)) (adjointAct X) (K.w ≫ μ[X]) :=
    K.w_linear.comp mul_linear_adjoint_adjoint
  set q := K.w ≫ μ[X] with hq
  have hm : monodromy K.w ≫ μ[X] = μ[X] ≫ (ρ_ X).inv ≫ X ◁ q ≫ μ[X] := by
    rw [monodromy_mul, ← hq, ← mul_comm_of_linear hc]
    calc _ = 𝟙 _ ⊗≫ (X ⊗ X) ◁ q ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by monoidal
      _ = 𝟙 _ ⊗≫ ((X ⊗ X) ◁ q ≫ μ[X] ▷ X) ≫ μ[X] := by
          rw [show X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] by simp]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  have hi : K.wInv ≫ μ[X] = η[X] ≫ K.ribbon.hom ≫ K.ribbon.hom := by
    rw [wInv, K.w_eq]
    simp only [Category.assoc]
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, K.ribbon_antipode,
      ← Category.id_comp K.ribbon.hom, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
      Category.id_comp, tensorHom_def, Category.assoc, K.mul_ribbon, reassoc_of% K.ribbon_mul,
      HopfObj.antipode_right_assoc]
    simp [reassoc_of% (show K.ribbon.inv ≫ ε[X] = ε[X] by
      rw [Iso.inv_comp_eq, K.ribbon_counit])]
  have h := congrArg (· ≫ μ[X]) K.wInv_w
  simp only [Category.assoc, hm, reassoc_of% hi] at h
  have hp : (K.ribbon.hom ≫ K.ribbon.hom) ▷ X ≫ μ[X] =
      μ[X] ≫ K.ribbon.hom ≫ K.ribbon.hom := by
    rw [comp_whiskerRight, Category.assoc, K.ribbon_mul, reassoc_of% K.ribbon_mul]
  have e : η[X] ≫ K.ribbon.hom ≫ K.ribbon.hom ≫ (ρ_ X).inv ≫ X ◁ q ≫ μ[X] =
      q ≫ K.ribbon.hom ≫ K.ribbon.hom := by
    calc _ = 𝟙 _ ⊗≫ ((η[X] ≫ K.ribbon.hom ≫ K.ribbon.hom) ▷ 𝟙_ C ≫ X ◁ q) ≫ μ[X] := by monoidal
      _ = q ⊗≫ η[X] ▷ X ≫ ((K.ribbon.hom ≫ K.ribbon.hom) ▷ X ≫ μ[X]) := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [hp, MonObj.one_mul_assoc]
          monoidal
  have h1 : (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) ≫ μ[X] = η[X] := by
    rw [tensorHom_def, Category.assoc, MonObj.mul_one]
    monoidal
  rw [e, h1] at h
  rw [← h]
  simp

/-- An element placed between the legs of the copairing is flipped twice. -/
theorem mul_between :
    (ρ_ X).inv ≫ X ◁ K.w ≫ (α_ X X X).inv ≫ ((β_ X X).hom ≫ μ[X]) ▷ X ≫ μ[X] =
      𝒮[X] ≫ 𝒮[X] ≫ K.ribbon.inv ≫ K.ribbon.inv := by
  set P := K.ribbon.inv ≫ K.ribbon.inv with hP
  set T := (ρ_ X).inv ≫ X ◁ K.w ≫ (α_ X X X).inv ≫ ((β_ X X).hom ≫ μ[X]) ▷ X ≫ μ[X] with hT
  have hl : P ▷ X ≫ μ[X] = μ[X] ≫ P := by
    rw [hP, comp_whiskerRight, Category.assoc, K.ribbonInv_mul, reassoc_of% K.ribbonInv_mul]
  have hr : X ◁ P ≫ μ[X] = μ[X] ≫ P := by
    rw [hP, MonoidalCategory.whiskerLeft_comp, Category.assoc, K.mul_ribbonInv,
      reassoc_of% K.mul_ribbonInv]
  have hS : P ≫ 𝒮[X] = 𝒮[X] ≫ P := by
    rw [hP, Category.assoc, K.ribbonInv_antipode, reassoc_of% K.ribbonInv_antipode]
  have hη : η[X] ≫ P ≫ K.antiInv = η[X] ≫ P := by
    rw [hP, Category.assoc, K.ribbonInv_antiInv, reassoc_of% K.ribbonInv_antiInv,
      K.toIntegrals.one_antiInv_assoc]
  -- the twisted coproduct, multiplied
  have f₁ : monodromy K.w ≫ μ[X] = μ[X] ≫ P := by
    rw [monodromy_mul, K.w_mul, one_endo_mul P hl, hr]
  have f₂ : Δ[X] ≫ (β_ X X).inv ≫ μ[X] ≫ P = Δ[X] ≫ X ◁ T ≫ μ[X] := by
    rw [← f₁, ← wind_mul_eq, ← Category.assoc (β_ X X).inv (wind K.w μ[X]), ← cross,
      reassoc_of% K.comul_cross_mul]
    simp only [rightMul, MonObj.tensorObj.mul_def, Category.assoc, mul_mul_mul, hT]
    simp only [tensorμ]
    monoidal
  -- contracted with the inverse antipode of the first part
  have f₃ : Δ[X] ≫ X ◁ (Δ[X] ≫ (β_ X X).inv ≫ μ[X] ≫ P) ≫ K.toIntegrals.rightUnder = P := by
    have hP' : X ◁ P ≫ K.toIntegrals.rightUnder = K.toIntegrals.rightUnder ≫ P := by
      rw [Integrals.rightUnder, BraidedCategory.braiding_inv_naturality_right_assoc,
        ← whisker_exchange_assoc, hl]
      simp
    calc _ = (Δ[X] ≫ X ◁ Δ[X]) ≫
          (X ◁ ((β_ X X).inv ≫ μ[X]) ≫ K.toIntegrals.rightUnder) ≫ P := by
          simp [hP']
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ (Δ[X] ≫ K.toIntegrals.rightUnder) ▷ X) ⊗≫
          (β_ X X).inv ≫ μ[X] ≫ P := by
          rw [K.braidingInv_mul_rightUnder, ComonObj.comul_assoc]
          monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ⊗≫ (η[X] ▷ X ≫ (β_ X X).inv) ≫ μ[X] ≫ P := by
          rw [Integrals.rightUnder, K.toIntegrals.comul_antiInv_mul]
          monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ μ[X]) ≫ P := by
          rw [ComonObj.counit_comul, BraidedCategory.braiding_inv_naturality_left,
            braiding_inv_tensorUnit_right]
          monoidal
      _ = _ := by
          rw [MonObj.mul_one]
          monoidal
  have f₄ : Δ[X] ≫ X ◁ (Δ[X] ≫ X ◁ T ≫ rightAct X) ≫ μ[X] = P := by
    rw [← f₃, f₂]
    calc _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ⊗≫ X ◁ (X ◁ T ≫ rightAct X) ⊗≫ μ[X] := by monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ (Δ[X] ▷ X ≫ (X ⊗ X) ◁ T) ⊗≫ X ◁ rightAct X ≫ μ[X] := by
          rw [ComonObj.comul_assoc]
          monoidal
      _ = Δ[X] ≫ X ◁ T ≫ K.toIntegrals.adOp := by
          rw [← whisker_exchange, K.adOp_eq_adjointAct]
          simp only [adjointAct, compAct]
          monoidal
      _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ (X ◁ T ≫ Δ[X] ▷ X) ⊗≫ X ◁ μ[X] ≫ K.toIntegrals.rightUnder := by
          simp only [Integrals.adOp]
          monoidal
      _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ⊗≫ (X ◁ (X ◁ T)) ⊗≫
          X ◁ μ[X] ≫ K.toIntegrals.rightUnder := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [← ComonObj.comul_assoc]
          monoidal
  have f₅ : Δ[X] ≫ X ◁ T ≫ rightAct X = ε[X] ≫ η[X] ≫ P := by
    rw [eq_of_comul_mul f₄, tensorHom_def, Category.assoc, hr, HopfObj.antipode_left_assoc]
  have f₆ : Δ[X] ≫ X ◁ (T ≫ K.antiInv) ≫ μ[X] = ε[X] ≫ η[X] ≫ P := by
    have h := congrArg (· ≫ K.antiInv) f₅
    simp only [Category.assoc, hη, rightAct] at h
    rw [← h, K.toIntegrals.mul_antiInv, BraidedCategory.braiding_inv_naturality_right_assoc,
      Iso.hom_inv_id_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, K.antipode_antiInv,
      Category.id_comp, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have f₇ : T ≫ K.antiInv = 𝒮[X] ≫ P := by
    rw [eq_of_comul_mul f₆]
    calc _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ⊗≫ (X ◁ (η[X] ≫ P) ≫ 𝒮[X] ▷ X) ≫ μ[X] := by
          rw [tensorHom_def']
          monoidal
      _ = 𝒮[X] ≫ (ρ_ X).inv ≫ X ◁ (η[X] ≫ P) ≫ μ[X] := by
          rw [ComonObj.comul_counit, whisker_exchange]
          monoidal
      _ = _ := by
          rw [mul_one_endo P hr]
  rw [← hS, ← reassoc_of% f₇, K.antiInv_antipode, Category.comp_id]

/-- An element placed between the legs of the copairing on the other side is flipped twice. -/
theorem mul_between' :
    (ρ_ X).inv ≫ X ◁ K.w ≫ (α_ X X X).inv ≫ ((β_ X X).inv ≫ μ[X]) ▷ X ≫ μ[X] =
      𝒮[X] ≫ 𝒮[X] ≫ K.ribbon.inv ≫ K.ribbon.inv := by
  set T := (ρ_ X).inv ≫ X ◁ K.w ≫ (α_ X X X).inv ≫ ((β_ X X).inv ≫ μ[X]) ▷ X ≫ μ[X] with hT
  have hw : K.w ≫ (𝒮[X] ⊗ₘ 𝒮[X]) = K.w ≫ (β_ X X).inv := by
    conv_rhs => rw [← K.w_reversal]
    simp
  have hs : (β_ X X).inv ≫ μ[X] ≫ 𝒮[X] = (𝒮[X] ⊗ₘ 𝒮[X]) ≫ μ[X] := by
    rw [HopfObj.mul_antipode, BraidedCategory.braiding_naturality_assoc, Iso.inv_hom_id_assoc]
  have e : T ≫ 𝒮[X] = 𝒮[X] ≫
      ((ρ_ X).inv ≫ X ◁ K.w ≫ (α_ X X X).inv ≫ ((β_ X X).hom ≫ μ[X]) ▷ X ≫ μ[X]) := by
    have e₁ : T ≫ 𝒮[X] = 𝒮[X] ≫ (ρ_ X).inv ≫ X ◁ (K.w ≫ (β_ X X).inv) ≫ (α_ X X X).inv ≫
        μ[X] ▷ X ≫ (β_ X X).hom ≫ μ[X] := by
      rw [← hw, hT]
      simp only [Category.assoc, HopfObj.mul_antipode]
      rw [← tensorHom_id (_ ≫ μ[X]) X, tensorHom_comp_tensorHom_assoc, Category.id_comp,
        Category.assoc, hs, ← tensorHom_id μ[X] X, ← Category.comp_id 𝒮[X],
        ← tensorHom_comp_tensorHom_assoc, ← associator_inv_naturality_assoc,
        ← id_tensorHom X K.w, tensorHom_comp_tensorHom_assoc, Category.id_comp, tensorHom_def,
        Category.assoc, rightUnitor_inv_naturality_assoc]
      simp
    rw [e₁]
    congr 1
    calc _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫ X ◁ (β_ X X).inv ⊗≫ ((β_ (X ⊗ X) X).hom ≫ X ◁ μ[X]) ≫ μ[X] := by
          rw [← BraidedCategory.braiding_naturality_left]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ K.w ⊗≫ X ◁ ((β_ X X).inv ≫ (β_ X X).hom) ⊗≫ (β_ X X).hom ▷ X ⊗≫
          (X ◁ μ[X] ≫ μ[X]) := by
          rw [BraidedCategory.braiding_tensor_left_hom]
          monoidal
      _ = _ := by
          rw [Iso.inv_hom_id, show X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] by simp]
          monoidal
  rw [K.mul_between] at e
  rw [← Category.comp_id T, ← K.antipode_antiInv, ← Category.assoc, e]
  simp only [Category.assoc, K.ribbonInv_antiInv, reassoc_of% K.ribbonInv_antiInv,
    K.antipode_antiInv_assoc]

/-- The integral form of a product in the opposite order. -/
theorem mul_lam : μ[X] ≫ K.lam = 𝒮[X] ▷ X ≫ rightAct X ≫ K.lam := by
  have h : compAct (𝒮[X] ▷ X ≫ rightAct X) (rightAct X) = trivialAct X X := by
    have e : X ◁ rightAct X ≫ rightAct X = (α_ X X X).inv ≫ μ[X] ▷ X ≫ rightAct X := by
      rw [IsModule.right.mul_act, Iso.inv_hom_id_assoc]
    simp only [compAct, MonoidalCategory.whiskerLeft_comp, Category.assoc, e]
    calc _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ 𝒮[X] ≫ μ[X]) ▷ X ⊗≫ rightAct X := by monoidal
      _ = _ := by
          rw [HopfObj.antipode_right, comp_whiskerRight]
          calc _ = ε[X] ▷ X ≫ η[X] ▷ X ≫ rightAct X := by monoidal
            _ = _ := by rw [IsModule.right.one_act, trivialAct]
  have hl := K.lam_linear
  simp only [IsLinear] at hl
  calc _ = compAct (𝒮[X] ▷ X ≫ rightAct X) (adjointAct X) ≫ K.lam := by
        rw [adjointAct, compAct_assoc, h, compAct_trivial_left]
    _ = compAct (𝒮[X] ▷ X ≫ rightAct X) (trivialAct X X) ≫ K.lam := by
        simp only [compAct, Category.assoc]
        rw [← hl, (trivialAct_linear (X := X) K.lam)]
    _ = _ := by rw [compAct_trivial_right, Category.assoc]

end RibbonData

end HandleCalculus.FreeBP
