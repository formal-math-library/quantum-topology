/-
Radford's formula for integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Crossing
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Translations

/-!
# Radford's formula for integrals of any type

Let `P` be a system of integrals of any type of a Hopf object, with the phase elements `a` and `α`,
the right integral `r` and the right cointegral `e`. The laws `r(e₁ x) ⊗ e₂ = 𝒮 x` and
`r(x e₁) ⊗ 𝒮 e₂ = α(x₁) x₂` give `r(x y) = r(y 𝒮⁻²(α(x₁) x₂))`. With the value of `r` after the
antipode it follows that the conjugation by `a` is the square of the antipode times the inverse
tilt. So the tilt of the dual system in the opposite category is the inverse tilt.

## Main results

* `AdditionalLemmas.Hennings.mul_rightIntegral`: the right integral of a product in the other order.
* `AdditionalLemmas.Hennings.mulLeft_phasePow`: Radford's formula.
* `AdditionalLemmas.Hennings.crossing_opSystem`: the crossings in the opposite category.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open Supplements.TypedSystem (opSystem)
open FurtherProofs.KuperbergFramed (mulLeft mulRight mulLeft_whiskerRight_mul_assoc
  mulRight_whiskerRight_mul_assoc op_mulLeft op_mulRight)
open scoped MonObj ComonObj HopfObj

universe v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] {L : C} (P : TypedIntegrals H L)

section Nondegenerate

/-- `r(x₁ y) ⊗ x₂ = r(x y₁) ⊗ 𝒮 y₂` for the right integral `r`. -/
theorem comul_mul_rightIntegral :
    Δ ▷ H ≫ (α_ H H H).hom ≫ H ◁ (β_ H H).hom ≫ (α_ H H H).inv ≫ (μ ≫ P.rightIntegral) ▷ H =
      H ◁ Δ ≫ (α_ H H H).inv ≫ (μ ≫ P.rightIntegral) ▷ H ≫ L ◁ 𝒮 := by
  let : HopfObj (op H) := opHopfObj H
  have h := congrArg Quiver.Hom.unop
    (Supplements.TypedSystem.comul_mul_rightCointegral (opSystem P).rightCointegral_mul)
  simp only [comp_whiskerRight, Category.assoc]
  exact (by simpa [opSystem, op_mul, op_comul] using h : _ = H ◁ Δ ≫ (α_ H H H).inv ≫ μ ▷ H ≫
    P.rightIntegral ▷ H ≫ L ◁ (𝒮 : op H ⟶ op H).unop)

/-- `r(e₁ x) ⊗ e₂ = 𝒮 x` for the right integral `r` and the right cointegral `e`. -/
theorem rightCointegral_comul_mul : (P.rightCointegral ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫
    H ◁ (β_ H H).hom ≫ (α_ H H H).inv ≫ (μ ≫ P.rightIntegral) ▷ H = L ◁ 𝒮 := by
  have h := Supplements.TypedSystem.comul_mul_rightCointegral P.rightCointegral_mul
  have e : (P.rightCointegral ≫ Δ) ▷ H ≫ (α_ H H H).hom ≫ H ◁ μ ≫ P.rightIntegral ▷ H =
      𝟙 (L ⊗ H) := by
    calc _ = (P.rightCointegral ≫ Δ ≫ P.rightIntegral ▷ H) ▷ H ≫ (α_ L H H).hom ≫ L ◁ μ := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [P.comul_rightIntegral, reassoc_of% P.rightCointegral_rightIntegral]
          have h : (η ▷ H ≫ μ : 𝟙_ C ⊗ H ⟶ H) = (λ_ H).hom := MonObj.one_mul H
          rw [comp_whiskerRight_assoc, associator_naturality_middle_assoc, ← whiskerLeft_comp, h]
          monoidal
  rw [comp_whiskerRight μ, reassoc_of% h, e, Category.comp_id]

/-- A twisted cointegral and the right integral pair to `1`. -/
theorem cointegral_rightIntegral (m : ℤ) : cointegral P m ≫ P.rightIntegral = 𝟙 L := by
  have h : rightSlice (dualPhasePow P m) ≫ P.rightIntegral = P.rightIntegral := by
    have h1 : η ≫ dualPhasePow P m = 𝟙 (𝟙_ C) := IsMonHom.one_hom _
    rw [rightSlice, Category.assoc, Category.assoc, ← rightUnitor_naturality,
      whisker_exchange_assoc, reassoc_of% P.comul_rightIntegral, ← whiskerLeft_comp_assoc, h1]
    simp
  change (P.rightCointegral ≫ rightSlice (dualPhasePow P m)) ≫ _ = _
  rw [Category.assoc, h, P.rightCointegral_rightIntegral]

/-- `r(x e₁) ⊗ 𝒮 e₂ = α¹⁻ᵐ(x₁) x₂` for the twisted cointegral `e` of index `m`. -/
theorem mul_comul_cointegral (m : ℤ) : H ◁ (cointegral P m ≫ Δ) ≫ (α_ H H H).inv ≫
    (μ ≫ P.rightIntegral) ▷ H ≫ L ◁ 𝒮 =
      leftSlice (dualPhasePow P (1 - m)) ▷ L ≫ (β_ H L).hom := by
  rw [whiskerLeft_comp, Category.assoc, ← comul_mul_rightIntegral]
  calc _ = Δ ▷ L ≫ (α_ H H L).hom ≫ H ◁ (β_ H L).hom ≫ (α_ H L H).inv ≫
        (H ◁ cointegral P m ≫ μ ≫ P.rightIntegral) ▷ H := by
        rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
          BraidedCategory.braiding_naturality_right]
        monoidal
    _ = _ := by
        rw [mul_cointegral_assoc, cointegral_rightIntegral, Category.comp_id, leftSlice,
          comp_whiskerRight, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]
        monoidal

/-- A family of morphisms on `H` is determined by its values at the coproduct of the right
cointegral. -/
theorem eq_of_rightCointegral {X Z : C} {f g : X ⊗ H ⟶ Z}
    (h : X ◁ (P.rightCointegral ≫ Δ) ≫ (α_ X H H).inv ≫ f ▷ H =
      X ◁ (P.rightCointegral ≫ Δ) ≫ (α_ X H H).inv ≫ g ▷ H) : f = g := by
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  have key (f : X ⊗ H ⟶ Z) : X ◁ (β_ L H).hom ≫ (α_ X H L).inv ≫ f ▷ L =
      X ◁ L ◁ 𝒮 ≫ (α_ X L H).inv ≫ (X ◁ (P.rightCointegral ≫ Δ) ≫ (α_ X H H).inv ≫ f ▷ H) ▷ H ≫
        (α_ Z H H).hom ≫ Z ◁ (μ ≫ P.leftIntegral) := by
    have h := Supplements.TypedSystem.comul_leftIntegral_mul P.rightCointegral_mul
      P.comul_leftIntegral
    rw [P.rightCointegral_leftIntegral, id_whiskerRight, Category.id_comp] at h
    have e : f ▷ H ▷ H ≫ (α_ Z H H).hom ≫ Z ◁ (μ ≫ P.leftIntegral) =
        (α_ (X ⊗ H) H H).hom ≫ (X ⊗ H) ◁ (μ ≫ P.leftIntegral) ≫ f ▷ L := by
      rw [whisker_exchange, associator_naturality_left_assoc]
    rw [← h, comp_whiskerRight _ (_ ≫ _), comp_whiskerRight _ (f ▷ H)]
    simp only [Category.assoc]
    rw [e]
    monoidal
  have h' := (key f).trans (h ▸ (key g).symm)
  rw [cancel_epi, cancel_epi] at h'
  exact Supplements.TypedSystem.eq_of_whiskerRight_eq i h'

omit [HopfObj H] in
/-- A factor moved past the first one of a pair of vectors. -/
theorem whiskerLeft_comul_braiding {X Y : C} (c : Y ⟶ H ⊗ H) :
    X ◁ c ≫ (α_ X H H).inv ≫ (β_ X H).hom ▷ H =
      (β_ X Y).hom ≫ c ▷ X ≫ (α_ H H X).hom ≫ H ◁ (β_ H X).hom ≫ (α_ H X H).inv := by
  rw [← BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id, Category.comp_id]

/-- **The right integral of a product in the other order**: `r(x y) = r(y 𝒮⁻²(α(x₁) x₂))`. -/
theorem mul_rightIntegral : μ ≫ P.rightIntegral = (β_ H H).hom ≫
    H ◁ (leftSlice (dualPhase P) ≫ crossing P (-2) 0) ≫ μ ≫ P.rightIntegral := by
  have hS : IsIso (𝒮 : H ⟶ H) := Supplements.TypedSystem.isIso_antipode P
  refine eq_of_rightCointegral P ((cancel_mono (L ◁ 𝒮)).1 ?_)
  have h := mul_comul_cointegral P 0
  have e : (leftSlice (dualPhase P) ≫ crossing P (-2) 0) ≫ 𝒮 ≫ 𝒮 = leftSlice (dualPhase P) := by
    rw [← crossing_one_zero P, crossing_comp_crossing, Category.assoc, crossing_comp_crossing]
    simp
  rw [cointegral_zero, sub_zero, dualPhasePow_one, ← e] at h
  generalize leftSlice (dualPhase P) ≫ crossing P (-2) 0 = N at h
  simp only [Category.assoc] at h ⊢
  rw [h, comp_whiskerRight (β_ H H).hom, Category.assoc,
    reassoc_of% whiskerLeft_comul_braiding (P.rightCointegral ≫ Δ), comp_whiskerRight (H ◁ N),
    Category.assoc, ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc H _ (N ▷ H),
    ← BraidedCategory.braiding_naturality_right, whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    reassoc_of% rightCointegral_comul_mul P, ← whiskerLeft_comp, ← whiskerLeft_comp,
    BraidedCategory.braiding_naturality_left]

/-- An endomorphism is determined by the right integral of its products. -/
theorem eq_of_whiskerRight_mul {f g : H ⟶ H}
    (h : f ▷ H ≫ μ ≫ P.rightIntegral = g ▷ H ≫ μ ≫ P.rightIntegral) : f = g := by
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  have key (f : H ⟶ H) : f ▷ L ≫ (β_ H L).hom = H ◁ (cointegral P 1 ≫ Δ) ≫ (α_ H H H).inv ≫
      (f ▷ H ≫ μ ≫ P.rightIntegral) ▷ H ≫ L ◁ 𝒮 := by
    have h := mul_comul_cointegral P 1
    rw [sub_self, dualPhasePow_zero, leftSlice_counit, id_whiskerRight, Category.id_comp] at h
    rw [← h, ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc]
  have h' := (key f).trans (h ▸ (key g).symm)
  rw [cancel_mono] at h'
  exact Supplements.TypedSystem.eq_of_whiskerRight_eq i h'

end Nondegenerate

section Formula

/-- `r(𝒮 x) = σ r(a x)` for the phase element `a`. -/
theorem antipode_rightIntegral : 𝒮 ≫ P.rightIntegral =
    scale (signScalar L (-1)) (mulLeft (phase P) ≫ P.rightIntegral) := by
  let : HopfObj (op H) := opHopfObj H
  have h := cointegral_antipode (opSystem P) 0
  rw [sub_zero, ← scale_scale, cointegral_one, ← rightCointegral_leftSlice_dualPhase,
    cointegral_zero, signScalar_op P, dualPhase_opSystem, ← op_mulLeft] at h
  refine Quiver.Hom.op_inj (Eq.trans ?_ (h.trans ?_))
  · rfl
  · rw [scale_op]
    rfl

/-- `r(𝒮 y 𝒮 x) = σ r(a x y)`. -/
theorem antipode_antipode_braiding_mul :
    (𝒮[H] ⊗ₘ 𝒮[H]) ≫ (β_ H H).hom ≫ μ ≫ P.rightIntegral =
      scale (signScalar L (-1)) (mulLeft (phase P) ▷ H ≫ μ ≫ P.rightIntegral) := by
  rw [← reassoc_of% HopfObj.mul_antipode H, antipode_rightIntegral, comp_scale,
    mulLeft_whiskerRight_mul_assoc]

/-- The product with the phase element on the right, by an endomorphism `N` with
`r(x y) = r(y N x)`. -/
theorem mulRight_phase_aux {N S' : H ⟶ H} (hS : S' ≫ 𝒮 = 𝟙 H)
    (hN : μ ≫ P.rightIntegral = (β_ H H).hom ≫ H ◁ N ≫ μ ≫ P.rightIntegral) :
    mulRight (phase P) = N ≫ 𝒮 ≫ N ≫ S' ≫ mulLeft (phase P) := by
  have hN' : μ ≫ P.rightIntegral = N ▷ H ≫ (β_ H H).hom ≫ μ ≫ P.rightIntegral := by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← hN]
  have h : mulLeft (phase P) ▷ H ≫ μ ≫ P.rightIntegral =
      scale (signScalar L (-1)) ((𝒮[H] ⊗ₘ 𝒮[H]) ≫ (β_ H H).hom ≫ μ ≫ P.rightIntegral) := by
    have h := signScalar_comp P.exists_inverse (-1) (-1)
    rw [neg_mul_neg, one_mul, signScalar_one] at h
    rw [antipode_antipode_braiding_mul, scale_scale, h]
    exact (scale_one _).symm
  refine eq_of_whiskerRight_mul P ?_
  calc mulRight (phase P) ▷ H ≫ μ ≫ P.rightIntegral
      = N ▷ H ≫ (β_ H H).hom ≫ mulLeft (phase P) ▷ H ≫ μ ≫ P.rightIntegral := by
        rw [← BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc, ← hN',
          mulRight_whiskerRight_mul_assoc]
    _ = scale (signScalar L (-1)) (N ▷ H ≫ (𝒮[H] ⊗ₘ 𝒮[H]) ≫ μ ≫ P.rightIntegral) := by
        rw [h, comp_scale, comp_scale, ← BraidedCategory.braiding_naturality_assoc,
          SymmetricCategory.symmetry_assoc]
    _ = (N ≫ 𝒮 ≫ N ≫ S') ▷ H ≫ scale (signScalar L (-1))
          ((𝒮[H] ⊗ₘ 𝒮[H]) ≫ (β_ H H).hom ≫ μ ≫ P.rightIntegral) := by
        conv_lhs => rw [hN']
        rw [comp_scale]
        simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc, hS,
          Category.id_comp, Category.comp_id]
    _ = _ := by
        rw [← h, ← comp_whiskerRight_assoc]
        simp only [Category.assoc]

/-- The coadjoint action of a power of the dual phase element as the endomorphism of a crossing. -/
theorem rightSlice_leftSlice_dualPhasePow (m : ℤ) :
    rightSlice (dualPhasePow P (-m)) ≫ leftSlice (dualPhasePow P m) = crossing P (2 * m) m := by
  refine eq_of_add (M := End H)
    (f := fun m => rightSlice (dualPhasePow P (-m)) ≫ leftSlice (dualPhasePow P m))
    (g := fun m => crossing P (2 * m) m) (fun i j => ?_) ?_ (fun i j => ?_) ?_ ?_ m
  · rw [End.mul_def, Category.assoc, ← rightSlice_comp_leftSlice_assoc,
      rightSlice_comp_rightSlice_assoc, leftSlice_comp_leftSlice, formMul_dualPhasePow,
      formMul_dualPhasePow, neg_add, add_comm j]
  · rw [neg_zero, dualPhasePow_zero, rightSlice_counit, leftSlice_counit, Category.comp_id]
    rfl
  · rw [End.mul_def, crossing_comp_crossing, mul_add, add_comm j, add_comm (2 * j)]
  · exact crossing_zero_zero P
  · have h := crossing_zero_one P
    have e : 𝒮 ≫ dualPhase P = dualPhasePow P (-1) := (formZPow_neg_one _).symm
    rw [coadjointEnd_eq, e, ← dualPhasePow_one] at h
    have h' := congrArg (· ≫ crossing P 2 0) h
    simp only [Category.assoc, crossing_comp_crossing] at h'
    simpa using h'.symm

/-- The inverse of the antipode before a slice by a power of the dual phase element. -/
@[reassoc]
theorem crossing_neg_one_leftSlice (m : ℤ) : crossing P (-1) 0 ≫ leftSlice (dualPhasePow P m) =
    rightSlice (dualPhasePow P (-m)) ≫ crossing P (-1) 0 := by
  have h := antipode_comp_rightSlice (dualPhasePow P (-m))
  have e : 𝒮 ≫ dualPhasePow P (-m) = dualPhasePow P m := by
    rw [dualPhasePow, dualPhasePow, antipode_formZPow, neg_neg]
  rw [e, ← crossing_one_zero P] at h
  have h' := congrArg (fun f => crossing P (-1) 0 ≫ f ≫ crossing P (-1) 0) h
  simpa using h'.symm

/-- **Radford's formula**: `x a = a 𝒮⁻²(T x)` for the phase element `a` and the tilt `T`. -/
theorem mulRight_phase : mulRight (phase P) = crossing P (-2) 1 ≫ mulLeft (phase P) := by
  have hS : crossing P (-1) 0 ≫ 𝒮 = 𝟙 H := by
    rw [← crossing_one_zero P, crossing_comp_crossing]
    simp
  have h := rightSlice_leftSlice_dualPhasePow P 1
  rw [mulRight_phase_aux P hS (mul_rightIntegral P), ← crossing_one_zero P, ← dualPhasePow_one]
  simp only [Category.assoc, crossing_comp_crossing_assoc, Int.reduceAdd, Int.reduceNeg, add_zero]
  rw [crossing_neg_one_leftSlice_assoc, ← rightSlice_comp_leftSlice_assoc, reassoc_of% h,
    crossing_comp_crossing_assoc, crossing_comp_crossing_assoc]
  rfl

section Opposite

attribute [local instance] opHopfObj

/-- Products with powers of the phase element on the right. -/
@[reassoc]
theorem mulRight_phasePow_comp (m n : ℤ) :
    mulRight (phasePow P m) ≫ mulRight (phasePow P n) = mulRight (phasePow P (m + n)) := by
  refine Quiver.Hom.op_inj ?_
  rw [op_comp, op_mulRight, op_mulRight, op_mulRight, ← dualPhasePow_opSystem,
    ← dualPhasePow_opSystem, ← dualPhasePow_opSystem, rightSlice_comp_rightSlice,
    formMul_dualPhasePow]

/-- Products with powers of the phase element on the left. -/
@[reassoc]
theorem mulLeft_phasePow_comp (m n : ℤ) :
    mulLeft (phasePow P n) ≫ mulLeft (phasePow P m) = mulLeft (phasePow P (m + n)) := by
  refine Quiver.Hom.op_inj ?_
  rw [op_comp, op_mulLeft, op_mulLeft, op_mulLeft, ← dualPhasePow_opSystem,
    ← dualPhasePow_opSystem, ← dualPhasePow_opSystem, leftSlice_comp_leftSlice,
    formMul_dualPhasePow]

/-- The product with the power `0` of the phase element on the right. -/
theorem mulRight_phasePow_zero : mulRight (phasePow P 0) = 𝟙 H := by
  refine Quiver.Hom.op_inj ?_
  rw [op_mulRight, ← dualPhasePow_opSystem, dualPhasePow_zero, rightSlice_counit]
  rfl

/-- The product with the power `0` of the phase element on the left. -/
theorem mulLeft_phasePow_zero : mulLeft (phasePow P 0) = 𝟙 H := by
  refine Quiver.Hom.op_inj ?_
  rw [op_mulLeft, ← dualPhasePow_opSystem, dualPhasePow_zero, leftSlice_counit]
  rfl

/-- **Radford's formula** for the powers of the phase element. -/
@[reassoc]
theorem mulLeft_phasePow (m : ℤ) :
    mulLeft (phasePow P m) = crossing P (2 * m) (-m) ≫ mulRight (phasePow P m) := by
  have hcomm (i j : ℤ) : mulRight (phasePow P i) ≫ mulLeft (phasePow P j) =
      mulLeft (phasePow P j) ≫ mulRight (phasePow P i) := by
    refine Quiver.Hom.op_inj ?_
    rw [op_comp, op_comp, op_mulLeft, op_mulRight, rightSlice_comp_leftSlice]
  have h : mulLeft (phasePow P m) ≫ mulRight (phasePow P (-m)) = crossing P (2 * m) (-m) := by
    refine eq_of_add (M := End H)
      (f := fun m => mulLeft (phasePow P m) ≫ mulRight (phasePow P (-m)))
      (g := fun m => crossing P (2 * m) (-m)) (fun i j => ?_) ?_ (fun i j => ?_) ?_ ?_ m
    · rw [End.mul_def, Category.assoc, reassoc_of% hcomm, mulLeft_phasePow_comp_assoc,
        mulRight_phasePow_comp, neg_add, add_comm (-j)]
    · rw [neg_zero, mulLeft_phasePow_zero, mulRight_phasePow_zero, Category.comp_id]
      rfl
    · rw [End.mul_def, crossing_comp_crossing, mul_add, add_comm (2 * j), neg_add, add_comm (-j)]
    · exact crossing_zero_zero P
    · have h : mulLeft (phase P) = crossing P 2 (-1) ≫ mulRight (phase P) := by
        rw [mulRight_phase, crossing_comp_crossing_assoc, add_neg_cancel, neg_add_cancel,
          crossing_zero_zero, Category.id_comp]
      rw [phasePow_one, h, ← phasePow_one, Category.assoc, mulRight_phasePow_comp, add_neg_cancel,
        mulRight_phasePow_zero, Category.comp_id, mul_one]
  rw [← h, Category.assoc, mulRight_phasePow_comp, neg_add_cancel, mulRight_phasePow_zero,
    Category.comp_id]

/-- The crossings of the opposite category: the exponent of the tilt changes its sign. -/
theorem crossing_opSystem (n t : ℤ) : crossing (opSystem P) n t = (crossing P n (-t)).op := by
  have h₁ (n : ℤ) : crossing (opSystem P) n 0 = (crossing P n 0).op := by
    refine eq_of_add (M := End (op H)) (f := fun n => crossing (opSystem P) n 0)
      (g := fun n => (crossing P n 0).op) (fun i j => ?_) ?_ (fun i j => ?_) ?_ ?_ n
    · rw [End.mul_def, crossing_comp_crossing, add_comm j, add_zero]
    · exact crossing_zero_zero _
    · rw [End.mul_def, ← op_comp, crossing_comp_crossing, add_zero]
    · rw [crossing_zero_zero]
      rfl
    · rw [crossing_one_zero, crossing_one_zero]
      rfl
  have h₂ : crossing (opSystem P) (2 * t) t = (crossing P (2 * t) (-t)).op := by
    rw [← rightSlice_leftSlice_dualPhasePow, dualPhasePow_opSystem, dualPhasePow_opSystem,
      ← op_mulLeft, ← op_mulRight, ← op_comp, mulLeft_phasePow, Category.assoc,
      mulRight_phasePow_comp, add_neg_cancel, mulRight_phasePow_zero, Category.comp_id]
  have e : crossing (opSystem P) n t = crossing (opSystem P) (2 * t) t ≫
      crossing (opSystem P) (n - 2 * t) 0 := by
    rw [crossing_comp_crossing, add_sub_cancel, add_zero]
  rw [e, h₁, h₂, ← op_comp, crossing_comp_crossing, sub_add_cancel, zero_add]

end Opposite

end Formula

end AdditionalLemmas.Hennings
