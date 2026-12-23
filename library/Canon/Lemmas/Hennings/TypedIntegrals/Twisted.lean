/-
The laws of the twisted integrals and cointegrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Phase
import Mathlib.Data.Int.Cast.Lemmas

/-!
# The laws of the twisted integrals and cointegrals

Let `P` be a system of integrals of any type, with the phase elements `a` and `α` and the twisted
cointegrals `eₘ = e₁ αᵐ(e₂)`, and let `q = α(a)`. Then `eₘ x = α⁻ᵐ(x) eₘ` and `x eₘ = α¹⁻ᵐ(x) eₘ`.
The antipode leads `eₘ` to `σ q ^ (1 - m) e₁₋ₘ`, where `σ` is the scalar with which two integrals
change places. The twisted integrals satisfy the dual laws.

## Main definitions

* `AdditionalLemmas.Hennings.qUnit P`: the scalar `q`.
* `AdditionalLemmas.Hennings.qPow P j`: the power `q ^ j` as the value of `αʲ` at `a`.

## Main results

* `AdditionalLemmas.Hennings.cointegral_mul`, `AdditionalLemmas.Hennings.mul_cointegral`.
* `AdditionalLemmas.Hennings.cointegral_antipode`: the twisted cointegrals and the antipode.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open Supplements.TypedSystem (opSystem)
open scoped MonObj ComonObj HopfObj

universe v u

namespace AdditionalLemmas.Hennings

/-- Two families of elements of a monoid in which the indices are added are equal if they agree at
the index `1`. -/
theorem eq_of_add {M : Type*} [Monoid M] {f g : ℤ → M} (hf : ∀ i j, f i * f j = f (i + j))
    (hf0 : f 0 = 1) (hg : ∀ i j, g i * g j = g (i + j)) (hg0 : g 0 = 1) (h : f 1 = g 1) (j : ℤ) :
    f j = g j := by
  let F : Multiplicative ℤ →* M := ⟨⟨fun i => f i.toAdd, hf0⟩, fun i j => (hf _ _).symm⟩
  let G : Multiplicative ℤ →* M := ⟨⟨fun i => g i.toAdd, hg0⟩, fun i j => (hg _ _).symm⟩
  exact DFunLike.congr_fun (MonoidHom.ext_mint (f := F) (g := G) h) (Multiplicative.ofAdd j)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] {L : C} (P : TypedIntegrals H L)

section Powers

/-- The exponents of the powers of the dual phase element are added. -/
theorem formMul_dualPhasePow (m n : ℤ) :
    formMul (dualPhasePow P m) (dualPhasePow P n) = dualPhasePow P (m + n) :=
  formMul_formZPow _ m n

/-- The power `0` of the dual phase element. -/
@[simp]
theorem dualPhasePow_zero : dualPhasePow P 0 = ε := rfl

/-- The power `1` of the dual phase element. -/
@[simp]
theorem dualPhasePow_one : dualPhasePow P 1 = dualPhase P := formZPow_one _

/-- Two opposite powers of the dual phase element, as right slices. -/
@[reassoc]
theorem rightSlice_dualPhasePow_neg (m : ℤ) :
    rightSlice (dualPhasePow P (-m)) ≫ rightSlice (dualPhasePow P m) = 𝟙 H :=
  rightSlice_formZPow_neg _ m

/-- Two opposite powers of the dual phase element, as left slices. -/
@[reassoc]
theorem leftSlice_dualPhasePow_neg (m : ℤ) :
    leftSlice (dualPhasePow P (-m)) ≫ leftSlice (dualPhasePow P m) = 𝟙 H :=
  leftSlice_formZPow_neg _ m

/-- The exponents of the powers of the phase element are added. -/
theorem phasePow_mul (m n : ℤ) :
    (λ_ (𝟙_ C)).inv ≫ (phasePow P m ⊗ₘ phasePow P n) ≫ μ = phasePow P (m + n) := by
  let : HopfObj (op H) := opHopfObj H
  refine Quiver.Hom.op_inj ?_
  have h := formMul_dualPhasePow (opSystem P) m n
  rw [dualPhasePow_opSystem, dualPhasePow_opSystem, dualPhasePow_opSystem] at h
  rw [← h, ← Category.assoc]
  rfl

/-- The power `1` of the phase element. -/
@[simp]
theorem phasePow_one : phasePow P 1 = phase P := by
  let : HopfObj (op H) := opHopfObj H
  refine Quiver.Hom.op_inj ?_
  rw [← dualPhasePow_opSystem, dualPhasePow_one, dualPhase_opSystem]

/-- The phase element is group-like. -/
theorem phase_comul : phase P ≫ Δ = (λ_ (𝟙_ C)).inv ≫ (phase P ⊗ₘ phase P) := by
  let : HopfObj (op H) := opHopfObj H
  have h := IsMonHom.mul_hom (dualPhase (opSystem P))
  rw [dualPhase_opSystem] at h
  exact congrArg Quiver.Hom.unop h

/-- The counit is `1` at the phase element. -/
theorem phase_counit : phase P ≫ ε = 𝟙 (𝟙_ C) := by
  let : HopfObj (op H) := opHopfObj H
  have h := IsMonHom.one_hom (dualPhase (opSystem P))
  rw [dualPhase_opSystem] at h
  exact congrArg Quiver.Hom.unop h

/-- The power `q ^ j` of the scalar `q = α(a)`: the value of `αʲ` at the phase element `a`. -/
noncomputable def qPow (j : ℤ) : 𝟙_ C ⟶ 𝟙_ C := phase P ≫ dualPhasePow P j

/-- The power `q ^ 0`. -/
@[simp]
theorem qPow_zero : qPow P 0 = 𝟙 _ := phase_counit P

/-- The exponents of the powers of `q` are added. -/
@[reassoc]
theorem qPow_comp (i j : ℤ) : qPow P i ≫ qPow P j = qPow P (i + j) := by
  rw [qPow, qPow, qPow, ← formMul_dualPhasePow, formMul, ← Category.assoc (phase P) Δ,
    phase_comul]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
  simp only [endUnit_comp_eq, Category.assoc]

/-- The scalar `q = α(a)`. -/
noncomputable def qUnit : (End (𝟙_ C))ˣ where
  val := qPow P 1
  inv := qPow P (-1)
  val_inv := (qPow_comp P (-1) 1).trans (qPow_zero P)
  inv_val := (qPow_comp P 1 (-1)).trans (qPow_zero P)

/-- The powers of the scalar `q`. -/
theorem coe_qUnit_zpow (j : ℤ) :
    ((qUnit P ^ j : (End (𝟙_ C))ˣ) : End (𝟙_ C)) = qPow P j :=
  eq_of_add (f := fun j => ((qUnit P ^ j : (End (𝟙_ C))ˣ) : End (𝟙_ C))) (g := qPow P)
    (fun i j => by rw [← Units.val_mul, zpow_add]) (by simp)
    (fun i j => (qPow_comp P j i).trans (by rw [add_comm])) (qPow_zero P) (by simp [qUnit]) j

/-- Two powers of the scalar `q`. -/
theorem qUnit_zpow_comp (i j : ℤ) : (((qUnit P ^ i : (End (𝟙_ C))ˣ) : End (𝟙_ C)) ≫
      ((qUnit P ^ j : (End (𝟙_ C))ˣ) : End (𝟙_ C))) =
    ((qUnit P ^ (i + j) : (End (𝟙_ C))ˣ) : End (𝟙_ C)) := by
  rw [← End.mul_def, ← Units.val_mul, ← zpow_add, add_comm]

/-- The value of a power of the dual phase element at a power of the phase element. -/
theorem phasePow_dualPhasePow (i j : ℤ) : phasePow P i ≫ dualPhasePow P j = qPow P (i * j) := by
  refine eq_of_add (M := End (𝟙_ C)) (f := fun i => phasePow P i ≫ dualPhasePow P j)
    (g := fun i => qPow P (i * j)) (fun i i' => ?_) (IsMonHom.one_hom (dualPhasePow P j))
    (fun i i' => ?_) ?_ ?_ i
  · rw [End.mul_def, ← endUnit_comp_eq, add_comm, ← phasePow_mul]
    simp only [Category.assoc]
    rw [IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
    rfl
  · rw [End.mul_def, qPow_comp, ← add_mul, add_comm]
  · rw [zero_mul, qPow_zero]
    rfl
  · change phasePow P 1 ≫ _ = qPow P (1 * j)
    rw [phasePow_one, one_mul, qPow]

/-- The powers of the scalar `q` of the dual system. -/
theorem qPow_opSystem (j : ℤ) :
    letI := opHopfObj H
    qPow (opSystem P) j = (qPow P j).op := by
  let : HopfObj (op H) := opHopfObj H
  rw [qPow, phase_opSystem, dualPhasePow_opSystem, ← op_comp, ← dualPhasePow_one,
    phasePow_dualPhasePow, mul_one]

/-- The powers of the scalar `q` of the dual system, as units. -/
theorem qUnit_op_zpow (j : ℤ) :
    letI := opHopfObj H
    ((qUnit (opSystem P) ^ j : (End (𝟙_ Cᵒᵖ))ˣ) : End (𝟙_ Cᵒᵖ)) =
      opEnd ((qUnit P ^ j : (End (𝟙_ C))ˣ) : End (𝟙_ C)) := by
  let : HopfObj (op H) := opHopfObj H
  rw [coe_qUnit_zpow, coe_qUnit_zpow, qPow_opSystem]
  rfl

end Powers

section Cointegrals

/-- The twisted cointegral of index `0` is the right cointegral. -/
theorem cointegral_zero : cointegral P 0 = P.rightCointegral := by
  change P.rightCointegral ≫ rightSlice (ε : H ⟶ 𝟙_ C) = _
  rw [rightSlice_counit, Category.comp_id]

/-- The twisted cointegral of index `1` is the left cointegral. -/
theorem cointegral_one : cointegral P 1 = P.leftCointegral :=
  Supplements.TypedSystem.twistedCointegral_one P (isDualPhase_dualPhase P)

/-- A right slice by a power of the dual phase element shifts the index of a twisted cointegral. -/
@[reassoc]
theorem cointegral_rightSlice (m n : ℤ) :
    cointegral P m ≫ rightSlice (dualPhasePow P n) = cointegral P (m + n) := by
  change (P.rightCointegral ≫ rightSlice (dualPhasePow P m)) ≫ _ =
    P.rightCointegral ≫ rightSlice (dualPhasePow P (m + n))
  rw [Category.assoc, rightSlice_comp_rightSlice, formMul_dualPhasePow, add_comm]

/-- A family of vectors moved by an endomorphism `τ` of monoid objects with the right inverse `τ'`
is multiplied from the right as the family is, after `τ'`. -/
theorem comp_isMonHom_mul {X : C} (x : X ⟶ H) (τ τ' : H ⟶ H) [IsMonHom τ] (h : τ' ≫ τ = 𝟙 H) :
    (x ≫ τ) ▷ H ≫ μ = X ◁ τ' ≫ x ▷ H ≫ μ ≫ τ := by
  have e : H ◁ τ' ≫ (τ ⊗ₘ τ) = τ ▷ H := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, h, tensorHom_id]
  rw [IsMonHom.mul_hom τ, whisker_exchange_assoc, reassoc_of% e, comp_whiskerRight_assoc]

/-- The law of a twisted cointegral from the right: `eₘ x = α⁻ᵐ(x) eₘ`. -/
@[reassoc]
theorem cointegral_mul (m : ℤ) : cointegral P m ▷ H ≫ μ =
    L ◁ dualPhasePow P (-m) ≫ (ρ_ L).hom ≫ cointegral P m := by
  have := isMonHom_rightSlice (dualPhasePow P m)
  change (P.rightCointegral ≫ rightSlice (dualPhasePow P m)) ▷ H ≫ μ = _
  rw [comp_isMonHom_mul _ _ _ (rightSlice_dualPhasePow_neg P m),
    reassoc_of% P.rightCointegral_mul, ← whiskerLeft_comp_assoc, rightSlice_comp_counit]
  rfl

/-- The law of a twisted cointegral from the left: `x eₘ = α¹⁻ᵐ(x) eₘ`. -/
@[reassoc]
theorem mul_cointegral (m : ℤ) : H ◁ cointegral P m ≫ μ =
    dualPhasePow P (1 - m) ▷ L ≫ (λ_ L).hom ≫ cointegral P m := by
  have := isMonHom_rightSlice (dualPhasePow P m)
  change H ◁ (P.rightCointegral ≫ rightSlice (dualPhasePow P m)) ≫ μ = _
  rw [Supplements.TypedSystem.mul_comp_isMonHom _ _ _
    (rightSlice_dualPhasePow_neg P m),
    reassoc_of% Supplements.TypedSystem.mul_rightCointegral P (isDualPhase_dualPhase P),
    ← comp_whiskerRight_assoc, rightSlice_comp_form, ← dualPhasePow_one]
  rw [formMul_dualPhasePow, ← sub_eq_add_neg]
  rfl

/-- The left slice of the right cointegral by the dual phase element: `α(e₁) e₂ = q e_L`. -/
theorem rightCointegral_leftSlice_dualPhase :
    P.rightCointegral ≫ leftSlice (dualPhase P) = scale (qPow P 1) P.leftCointegral := by
  have := isMonHom_leftSlice (dualPhase P)
  have h := Supplements.TypedSystem.leftCointegral_unique P
    (g := P.rightCointegral ≫ leftSlice (dualPhase P)) (by
      have h1 := leftSlice_dualPhasePow_neg P 1
      have h2 := formMul_dualPhasePow P (-1) 1
      rw [dualPhasePow_one] at h1 h2
      rw [Supplements.TypedSystem.mul_comp_isMonHom _ _ _ h1,
        reassoc_of% Supplements.TypedSystem.mul_rightCointegral P (isDualPhase_dualPhase P),
        ← comp_whiskerRight_assoc, leftSlice_comp_form, h2]
      rfl)
  have e : (P.rightCointegral ≫ leftSlice (dualPhase P)) ≫ P.rightIntegral =
      scale (qPow P 1) (𝟙 L) := by
    have h1 : P.rightCointegral ≫ Δ ≫ H ◁ P.rightIntegral = (λ_ L).inv ≫ phase P ▷ L :=
      isPhase_phase P
    simp only [leftSlice, Category.assoc]
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, reassoc_of% h1, scale, qPow,
      dualPhasePow_one]
    simp
  rw [h, ← Category.assoc, e, scale_comp, Category.id_comp]

/-- A left slice by the dual phase element raises the index of a twisted cointegral. -/
@[reassoc]
theorem cointegral_leftSlice_dualPhase (m : ℤ) :
    cointegral P m ≫ leftSlice (dualPhase P) = scale (qPow P 1) (cointegral P (m + 1)) := by
  change (P.rightCointegral ≫ rightSlice (dualPhasePow P m)) ≫ _ = _
  rw [Category.assoc, rightSlice_comp_leftSlice, reassoc_of% rightCointegral_leftSlice_dualPhase P,
    scale_comp, ← cointegral_one, cointegral_rightSlice, add_comm]

/-- The left slice by `αʲ` gives `q ^ j` times the twisted cointegral whose index is higher by
`j`. -/
theorem cointegral_leftSlice (m j : ℤ) :
    cointegral P m ≫ leftSlice (dualPhasePow P j) = scale (qPow P j) (cointegral P (m + j)) := by
  have hinv := leftSlice_dualPhasePow_neg P (-1)
  rw [neg_neg, dualPhasePow_one] at hinv
  induction j using Int.induction_on with
  | zero =>
    rw [dualPhasePow_zero, leftSlice_counit, Category.comp_id, qPow_zero, scale_one, add_zero]
  | succ i ih =>
    rw [← formMul_dualPhasePow, ← leftSlice_comp_leftSlice, reassoc_of% ih, dualPhasePow_one,
      scale_comp, cointegral_leftSlice_dualPhase, scale_scale, qPow_comp, add_assoc]
  | pred i ih =>
    have h : cointegral P (m + -i) =
        scale (qPow P (-1)) (cointegral P (m + (-i - 1)) ≫ leftSlice (dualPhase P)) := by
      rw [cointegral_leftSlice_dualPhase, scale_scale, qPow_comp, neg_add_cancel, qPow_zero,
        scale_one]
      congr 1
      omega
    rw [sub_eq_add_neg, ← formMul_dualPhasePow, ← leftSlice_comp_leftSlice, reassoc_of% ih, h]
    simp only [scale_comp, scale_scale, Category.assoc]
    rw [hinv, Category.comp_id, qPow_comp, ← sub_eq_add_neg]

end Cointegrals

section Antipode

/-- The antipode before the left integral: `μ_L ∘ 𝒮 = σ μ_R`. -/
theorem antipode_leftIntegral :
    𝒮 ≫ P.leftIntegral = scale (signScalar L (-1)) P.rightIntegral := by
  have h := Supplements.TypedSystem.rightIntegral_leftIntegral P.rightCointegral_mul
    P.comul_rightIntegral P.comul_leftIntegral
  rw [P.rightCointegral_leftIntegral, P.rightCointegral_rightIntegral, id_whiskerRight,
    Category.id_comp, id_tensorHom, ← BraidedCategory.braiding_naturality_right,
    braiding_eq P.exists_inverse, comp_scale, Category.comp_id, ← whiskerLeft_scale] at h
  obtain ⟨L', ⟨i⟩⟩ := P.exists_inverse
  refine Supplements.TypedSystem.eq_of_whiskerRight_eq i ?_
  rw [← cancel_epi (β_ L H).hom, ← BraidedCategory.braiding_naturality_right, ← h,
    BraidedCategory.braiding_naturality_right]

/-- The antipode after the left cointegral: `𝒮 e_L = σ e_R`. -/
theorem leftCointegral_antipode :
    P.leftCointegral ≫ 𝒮 = scale (signScalar L (-1)) P.rightCointegral := by
  let : HopfObj (op H) := opHopfObj H
  have h := antipode_leftIntegral (opSystem P)
  rw [signScalar_op P] at h
  refine Quiver.Hom.op_inj (Eq.trans ?_ (h.trans ?_))
  · rfl
  · rw [scale_op]
    rfl

/-- **The antipode and the twisted cointegrals**: `𝒮 eₘ = σ q ^ (1 - m) e₁₋ₘ`. -/
theorem cointegral_antipode (m : ℤ) : cointegral P m ≫ 𝒮 =
    scale (signScalar L (-1) ≫ qPow P (1 - m)) (cointegral P (1 - m)) := by
  have h : cointegral P m = P.leftCointegral ≫ rightSlice (dualPhasePow P (m - 1)) := by
    rw [← cointegral_one, cointegral_rightSlice, add_sub_cancel]
  have h' : rightSlice (dualPhasePow P (m - 1)) ≫ 𝒮 =
      𝒮 ≫ leftSlice (dualPhasePow P (1 - m)) := by
    rw [antipode_comp_leftSlice, dualPhasePow, dualPhasePow, antipode_formZPow, neg_sub]
  rw [h, Category.assoc, h', reassoc_of% leftCointegral_antipode P, scale_comp, ← cointegral_zero,
    cointegral_leftSlice, scale_scale, zero_add]

end Antipode

end AdditionalLemmas.Hennings
