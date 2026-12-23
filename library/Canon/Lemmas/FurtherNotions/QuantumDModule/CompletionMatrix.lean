/-
The L-operators of a ribbon structure, as matrices over the completion.
-/
import Canon.Lemmas.FurtherNotions.QuantumDModule.Completion
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.Intertwines

/-!
# L-operators over the completion

Over the completion of `U` by the class of a ribbon structure there are L-operators: the matrices
`(ρ_W ⊗ id) R` and `(ρ_W ⊗ id) R₂₁`, which act on `W ⊗ Z` as `R` and `R₂₁` (`upper`, `lower`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace FurtherNotions.QuantumDModule

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

section Act

variable {E F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]

/-- The action of a matrix over the completion on `E ⊗ Z`. -/
abbrev act (Z : Subtype 𝓡.category) :
    Module.End k E ⊗[k] completion 𝓡 →ₐ[k] Module.End k (E ⊗[k] Z.1.V) :=
  actOn k E (completion 𝓡) (completion.eval 𝓡 Z)

/-- A matrix over the completion is given by its actions. -/
theorem act_ext [FiniteDimensional k E] {s t : Module.End k E ⊗[k] completion 𝓡}
    (h : ∀ Z, act Z s = act Z t) : s = t :=
  (matrixHom_bijective 𝓡 E).1 (Subtype.ext (funext h))

/-- The matrix of a natural family of endomorphisms of `E ⊗ Z`. -/
def ofNatural [FiniteDimensional k E] : naturalEnd 𝓡 E ≃ₐ[k] Module.End k E ⊗[k] completion 𝓡 :=
  (AlgEquiv.ofBijective (matrixHom 𝓡 E) (matrixHom_bijective 𝓡 E)).symm

theorem act_ofNatural [FiniteDimensional k E] (t : naturalEnd 𝓡 E) (Z : Subtype 𝓡.category) :
    act Z (ofNatural t) = t.1 Z :=
  congrArg (fun s : naturalEnd 𝓡 E => s.1 Z)
    ((AlgEquiv.ofBijective (matrixHom 𝓡 E) (matrixHom_bijective 𝓡 E)).apply_symm_apply t)

theorem act_tmul_one (T : Module.End k E) (Z : Subtype 𝓡.category) :
    act Z (T ⊗ₜ[k] (1 : completion 𝓡)) = T.rTensor Z.1.V :=
  actOn_tmul_one _ T

theorem act_firstLeg (t : Module.End k E ⊗[k] completion 𝓡) (Z : Subtype 𝓡.category) :
    act Z (firstLeg k E F _ t) =
      (TensorProduct.rightComm k E Z.1.V F).conj ((act Z t).rTensor F) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.rTensor_add, hs, ht]
  | tmul T h =>
    rw [firstLeg_tmul]
    exact TensorProduct.ext_threefold fun e f z => rfl

theorem act_secondLeg (t : Module.End k F ⊗[k] completion 𝓡) (Z : Subtype 𝓡.category) :
    act Z (secondLeg k E F _ t) =
      (TensorProduct.assoc k E F Z.1.V).symm.conj ((act Z t).lTensor E) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.lTensor_add, hs, ht]
  | tmul T h =>
    rw [secondLeg_tmul]
    exact TensorProduct.ext_threefold fun e f z => rfl

end Act

/-- A linear map intertwines two matrices over the completion when it intertwines their actions. -/
theorem intertwines_of_act {E F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    [FiniteDimensional k E] [FiniteDimensional k F] {f : E →ₗ[k] F}
    {s : Module.End k E ⊗[k] completion 𝓡} {t : Module.End k F ⊗[k] completion 𝓡}
    (h : ∀ Z : Subtype 𝓡.category, f.rTensor Z.1.V ∘ₗ act Z s = act Z t ∘ₗ f.rTensor Z.1.V) :
    (LinearMap.llcomp k E E F f).rTensor _ s = (LinearMap.lcomp k F f).rTensor _ t := by
  refine lid_rTensor_ext fun ω => completion.ext fun Z => ?_
  have e : ∀ r : (E →ₗ[k] F) ⊗[k] completion 𝓡,
      completion.eval 𝓡 Z (TensorProduct.lid k _ (ω.rTensor _ r)) =
        TensorProduct.lid k _ (ω.rTensor _ ((completion.eval 𝓡 Z).toLinearMap.lTensor _ r)) :=
    fun r => (lid_rTensor_lTensor ω (completion.eval 𝓡 Z).toLinearMap r).symm
  rw [e, e]
  refine congrArg (fun r => TensorProduct.lid k _ (ω.rTensor _ r))
    ((homTensorHomEquiv k E Z.1.V F Z.1.V).injective ?_)
  have e₁ : ∀ s : Module.End k E ⊗[k] completion 𝓡, homTensorHomEquiv k E Z.1.V F Z.1.V
      ((completion.eval 𝓡 Z).toLinearMap.lTensor _ ((LinearMap.llcomp k E E F f).rTensor _ s)) =
        f.rTensor Z.1.V ∘ₗ act Z s := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, hs, ht]
    | tmul T h => rw [homTensorHomEquiv_apply]; exact TensorProduct.ext' fun e z => rfl
  have e₂ : ∀ s : Module.End k F ⊗[k] completion 𝓡, homTensorHomEquiv k E Z.1.V F Z.1.V
      ((completion.eval 𝓡 Z).toLinearMap.lTensor _ ((LinearMap.lcomp k F f).rTensor _ s)) =
        act Z s ∘ₗ f.rTensor Z.1.V := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_comp, hs, ht]
    | tmul T h => rw [homTensorHomEquiv_apply]; exact TensorProduct.ext' fun e z => rfl
  rw [e₁, e₂, h]

/-- The matrix of a natural family of automorphisms. -/
def unitOfNatural {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (r : ∀ Z : Subtype 𝓡.category, (Module.End k (E ⊗[k] Z.1.V))ˣ)
    (hr : ∀ (Z Z' : Subtype 𝓡.category) (f : Z.1.V →ₗ[k] Z'.1.V), IsRepHom Z.1.ρ Z'.1.ρ f →
      f.lTensor E ∘ₗ (r Z).val = (r Z').val ∘ₗ f.lTensor E) :
    (Module.End k E ⊗[k] completion 𝓡)ˣ :=
  Units.map (ofNatural (𝓡 := 𝓡) (E := E)).toAlgHom.toMonoidHom
    { val := ⟨fun Z => (r Z).val, hr⟩
      inv := ⟨fun Z => (r Z)⁻¹.val, fun Z Z' f hf => comp_units_inv (hr Z Z' f hf)⟩
      val_inv := Subtype.ext (funext fun Z => (r Z).mul_inv)
      inv_val := Subtype.ext (funext fun Z => (r Z).inv_mul) }

theorem act_unitOfNatural {E : Type*} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (r : ∀ Z : Subtype 𝓡.category, (Module.End k (E ⊗[k] Z.1.V))ˣ) (hr) (Z : Subtype 𝓡.category) :
    act Z (unitOfNatural r hr).val = (r Z).val :=
  act_ofNatural _ Z

variable (𝓡)

/-- The L-operator `(ρ_W ⊗ id) R`, which acts on `W ⊗ Z` as `R`. -/
def upper (W : Hopf.FDRep k U) (hW : 𝓡.category W) : (Module.End k W.V ⊗[k] completion 𝓡)ˣ :=
  unitOfNatural (fun Z => 𝓡.rMatrix W Z.1 hW Z.2) fun Z Z' _ hf =>
    𝓡.rMatrix_natural_right W Z.1 hW Z.2 Z'.2 hf

/-- The L-operator `(ρ_W ⊗ id) R₂₁`, which acts on `W ⊗ Z` as `R₂₁`. -/
def lower (W : Hopf.FDRep k U) (hW : 𝓡.category W) : (Module.End k W.V ⊗[k] completion 𝓡)ˣ :=
  unitOfNatural (fun Z => 𝓡.rMatrixSwap W Z.1 hW Z.2) fun Z Z' _ hf =>
    𝓡.rMatrixSwap_natural_right W Z.1 hW Z.2 Z'.2 hf

variable {𝓡}

theorem act_upper (W : Hopf.FDRep k U) (hW : 𝓡.category W) (Z : Subtype 𝓡.category) :
    act Z (upper 𝓡 W hW).val = (𝓡.rMatrix W Z.1 hW Z.2).val :=
  act_unitOfNatural _ _ Z

theorem act_lower (W : Hopf.FDRep k U) (hW : 𝓡.category W) (Z : Subtype 𝓡.category) :
    act Z (lower 𝓡 W hW).val = (𝓡.rMatrixSwap W Z.1 hW Z.2).val :=
  act_unitOfNatural _ _ Z

variable (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- `(Δ ⊗ id) R = R₁₃ R₂₃`. -/
theorem upper_tensor : (upper 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW)).val =
    firstLeg k V.V W.V _ (upper 𝓡 V hV).val * secondLeg k V.V W.V _ (upper 𝓡 W hW).val :=
  act_ext fun Z => by
    rw [map_mul, act_firstLeg, act_secondLeg, act_upper V, act_upper W]
    exact (act_upper _ _ Z).trans (𝓡.rMatrix_tensor_left V W Z.1 hV hW Z.2)

/-- `(id ⊗ Δ) R = R₁₃ R₁₂`, read in `R₂₁`. -/
theorem lower_tensor : (lower 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW)).val =
    secondLeg k V.V W.V _ (lower 𝓡 W hW).val * firstLeg k V.V W.V _ (lower 𝓡 V hV).val :=
  act_ext fun Z => by
    rw [map_mul, act_firstLeg, act_secondLeg, act_lower V, act_lower W]
    exact (act_lower _ _ Z).trans (𝓡.rMatrixSwap_tensor_left V W hV hW Z.1 Z.2)

/-- `R` is natural in its first leg. -/
theorem upper_natural {f : V.V →ₗ[k] W.V} (hf : IsRepHom V.ρ W.ρ f) :
    (LinearMap.llcomp k V.V V.V W.V f).rTensor _ (upper 𝓡 V hV).val =
      (LinearMap.lcomp k W.V f).rTensor _ (upper 𝓡 W hW).val :=
  intertwines_of_act fun Z => by
    rw [act_upper, act_upper]
    exact 𝓡.rMatrix_natural_left V Z.1 hV Z.2 hW hf

/-- `R₂₁` is natural in its first leg. -/
theorem lower_natural {f : V.V →ₗ[k] W.V} (hf : IsRepHom V.ρ W.ρ f) :
    (LinearMap.llcomp k V.V V.V W.V f).rTensor _ (lower 𝓡 V hV).val =
      (LinearMap.lcomp k W.V f).rTensor _ (lower 𝓡 W hW).val :=
  intertwines_of_act fun Z => by
    rw [act_lower, act_lower]
    exact 𝓡.rMatrixSwap_natural_left V Z.1 hV Z.2 hW hf

/-- The Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂`. -/
theorem upper_yangBaxter :
    (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        (firstLeg k V.V W.V _ (upper 𝓡 V hV).val * secondLeg k V.V W.V _ (upper 𝓡 W hW).val) =
      secondLeg k V.V W.V _ (upper 𝓡 W hW).val * firstLeg k V.V W.V _ (upper 𝓡 V hV).val *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
  have h := rMatrix_mul_of_intertwines V W hV hW (upper_natural (V.tensor W) (W.tensor V)
    (𝓡.tensor_mem V W hV hW) (𝓡.tensor_mem W V hW hV) (𝓡.isRepHom_braidingEquiv V W hV hW))
  refine (congrArg (_ * ·) (upper_tensor V W hV hW).symm).trans (h.trans (congrArg (· * _) ?_))
  exact (congrArg _ (upper_tensor W V hW hV)).trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (conjLeg_comm_firstLeg _) (conjLeg_comm_secondLeg _)))

/-- The Yang–Baxter equation `R₁₂ R₃₂ R₃₁ = R₃₁ R₃₂ R₁₂`. -/
theorem lower_yangBaxter :
    (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        (secondLeg k V.V W.V _ (lower 𝓡 W hW).val * firstLeg k V.V W.V _ (lower 𝓡 V hV).val) =
      firstLeg k V.V W.V _ (lower 𝓡 V hV).val * secondLeg k V.V W.V _ (lower 𝓡 W hW).val *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
  have h := rMatrix_mul_of_intertwines V W hV hW (lower_natural (V.tensor W) (W.tensor V)
    (𝓡.tensor_mem V W hV hW) (𝓡.tensor_mem W V hW hV) (𝓡.isRepHom_braidingEquiv V W hV hW))
  refine (congrArg (_ * ·) (lower_tensor V W hV hW).symm).trans (h.trans (congrArg (· * _) ?_))
  exact (congrArg _ (lower_tensor W V hW hV)).trans ((map_mul _ _ _).trans
    (congrArg₂ (· * ·) (conjLeg_comm_secondLeg _) (conjLeg_comm_firstLeg _)))

theorem conj_mul {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (e : A ≃ₗ[k] B) (f g : Module.End k A) : e.conj (f * g) = e.conj f * e.conj g :=
  e.conj_comp g f

section Flip

variable {A B C : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C]

theorem conj_rightComm_rightComm (T : Module.End k ((A ⊗[k] B) ⊗[k] C)) :
    (TensorProduct.rightComm k A C B).conj ((TensorProduct.rightComm k A B C).conj T) = T :=
  (TensorProduct.rightComm k A B C).conj.symm_apply_apply T

theorem conj_rightComm_assoc (T : Module.End k (C ⊗[k] B)) :
    (TensorProduct.rightComm k A C B).conj
        ((TensorProduct.assoc k A C B).symm.conj (T.lTensor A)) =
      (TensorProduct.assoc k A B C).symm.conj
        (((TensorProduct.comm k C B).conj T).lTensor A) := by
  refine TensorProduct.ext_threefold fun a b c => ?_
  simp [LinearEquiv.conj_apply]
  induction T (c ⊗ₜ[k] b) using TensorProduct.induction_on with
  | zero => simp
  | tmul c b => simp
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]

end Flip

/-- The Yang–Baxter equation on three modules. -/
theorem yangBaxter_act (Z : Hopf.FDRep k U) (hZ : 𝓡.category Z) :
    (𝓡.rMatrix V W hV hW).val.rTensor Z.V *
        ((TensorProduct.rightComm k V.V Z.V W.V).conj ((𝓡.rMatrix V Z hV hZ).val.rTensor W.V) *
          (TensorProduct.assoc k V.V W.V Z.V).symm.conj
            ((𝓡.rMatrix W Z hW hZ).val.lTensor V.V)) =
      (TensorProduct.assoc k V.V W.V Z.V).symm.conj ((𝓡.rMatrix W Z hW hZ).val.lTensor V.V) *
          (TensorProduct.rightComm k V.V Z.V W.V).conj ((𝓡.rMatrix V Z hV hZ).val.rTensor W.V) *
        (𝓡.rMatrix V W hV hW).val.rTensor Z.V := by
  have key : ∀ Z : Subtype 𝓡.category, (𝓡.rMatrix V W hV hW).val.rTensor Z.1.V *
        ((TensorProduct.rightComm k V.V Z.1.V W.V).conj
            ((𝓡.rMatrix V Z.1 hV Z.2).val.rTensor W.V) *
          (TensorProduct.assoc k V.V W.V Z.1.V).symm.conj
            ((𝓡.rMatrix W Z.1 hW Z.2).val.lTensor V.V)) =
      (TensorProduct.assoc k V.V W.V Z.1.V).symm.conj
            ((𝓡.rMatrix W Z.1 hW Z.2).val.lTensor V.V) *
          (TensorProduct.rightComm k V.V Z.1.V W.V).conj
            ((𝓡.rMatrix V Z.1 hV Z.2).val.rTensor W.V) *
        (𝓡.rMatrix V W hV hW).val.rTensor Z.1.V := fun Z => by
    have h := congrArg (act Z) (upper_yangBaxter V W hV hW)
    simp only [map_mul, act_firstLeg, act_secondLeg, act_upper, act_tmul_one] at h
    exact h
  exact key ⟨Z, hZ⟩

/-- The Yang–Baxter equation `R₁₃ R₁₂ R₃₂ = R₃₂ R₁₂ R₁₃`. -/
theorem upper_lower_yangBaxter :
    firstLeg k V.V W.V _ (upper 𝓡 V hV).val * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V _ (lower 𝓡 W hW).val =
      secondLeg k V.V W.V _ (lower 𝓡 W hW).val * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V _ (upper 𝓡 V hV).val := by
  refine act_ext fun Z => ?_
  have h := congrArg (TensorProduct.rightComm k V.V Z.1.V W.V).conj
    (yangBaxter_act V Z.1 hV Z.2 W hW)
  simp only [map_mul, act_firstLeg, act_secondLeg, act_upper, act_lower, act_tmul_one]
  simp only [conj_mul, conj_rightComm_rightComm, conj_rightComm_assoc] at h
  exact (mul_assoc _ _ _).trans h

end FurtherNotions.QuantumDModule

end
