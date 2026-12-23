/-
Translations of the completion of `U`.
-/
import Canon.Lemmas.FurtherNotions.QuantumDModule.CompletionMatrix
import Canon.Lemmas.FurtherNotions.QuantumDModule.OperatorMatrix

/-!
# Translations of the completion of `U`

For a module `W` of the class the opposite coproduct takes an element of the completion to a matrix
on `W` (`opDiag`).  As a matrix of operators on the completion this is the translation by the matrix
coefficients of `W` (`translation`); past an L-operator it costs `R` (`secondLeg_translation_mul`,
`insertLeg_upper`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace FurtherNotions.QuantumDModule

section Turn

variable {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup C] [Module k C]

theorem conj_turn_leftComm (T : Module.End k (A ⊗[k] B)) :
    ((TensorProduct.assoc k A C B).symm ≪≫ₗ TensorProduct.rightComm k A C B).conj
        ((TensorProduct.leftComm k C A B).conj (T.lTensor C)) = T.rTensor C := by
  refine TensorProduct.ext_threefold fun a b c => ?_
  simp [LinearEquiv.conj_apply]
  induction T (a ⊗ₜ[k] b) using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul, hs, ht]

theorem conj_turn_assoc (T : Module.End k ((A ⊗[k] C) ⊗[k] B)) :
    ((TensorProduct.assoc k A C B).symm ≪≫ₗ TensorProduct.rightComm k A C B).conj
        ((TensorProduct.assoc k A C B).conj T) = (TensorProduct.rightComm k A C B).conj T := by
  refine LinearMap.ext fun t => ?_
  simp [LinearEquiv.conj_apply]

theorem eq_conj_of_comp {e : A ≃ₗ[k] B} {f : Module.End k A} {g : Module.End k B}
    (h : e.toLinearMap ∘ₗ f = g ∘ₗ e.toLinearMap) : g = e.conj f := by
  refine LinearMap.ext fun b => ?_
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  exact (LinearMap.congr_fun h a).symm

end Turn

section Diagonal

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

/-- The matrix of a homomorphism of algebras to natural families. -/
def homOfNatural {A E : Type*} [Ring A] [Algebra k A] [AddCommGroup E] [Module k E]
    [FiniteDimensional k E]
    (t : ∀ Z : Subtype 𝓡.category, A →ₐ[k] Module.End k (E ⊗[k] Z.1.V))
    (ht : ∀ (a : A) (Z Z' : Subtype 𝓡.category) (f : Z.1.V →ₗ[k] Z'.1.V), IsRepHom Z.1.ρ Z'.1.ρ f →
      f.lTensor E ∘ₗ t Z a = t Z' a ∘ₗ f.lTensor E) :
    A →ₐ[k] Module.End k E ⊗[k] completion 𝓡 :=
  (ofNatural (𝓡 := 𝓡) (E := E)).toAlgHom.comp (AlgHom.codRestrict (AlgHom.pi t) _ ht)

theorem act_homOfNatural {A E : Type*} [Ring A] [Algebra k A] [AddCommGroup E] [Module k E]
    [FiniteDimensional k E]
    (t : ∀ Z : Subtype 𝓡.category, A →ₐ[k] Module.End k (E ⊗[k] Z.1.V)) (ht) (a : A)
    (Z : Subtype 𝓡.category) : act Z (homOfNatural t ht a) = t Z a :=
  act_ofNatural _ Z

/-- The module `Z ⊗ W`. -/
def tensorWith (W : Hopf.FDRep k U) (hW : 𝓡.category W) (Z : Subtype 𝓡.category) :
    Subtype 𝓡.category :=
  ⟨Z.1.tensor W, 𝓡.tensor_mem Z.1 W Z.2 hW⟩

variable (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- The opposite coproduct of the completion with its first leg on `W`: it acts on `W ⊗ Z` as an
element does on `Z ⊗ W`. -/
def opDiag : completion 𝓡 →ₐ[k] Module.End k W.V ⊗[k] completion 𝓡 :=
  homOfNatural (fun Z => ((TensorProduct.comm k Z.1.V W.V).conjAlgEquiv k).toAlgHom.comp
    (completion.eval 𝓡 (tensorWith W hW Z))) fun h Z Z' f hf => by
      have e := completion.eval_comp h (Z := tensorWith W hW Z) (Z' := tensorWith W hW Z')
        (f := f.rTensor W.V) (hf.tensor (IsRepHom.id W.ρ))
      exact conj_comm_square e (TensorProduct.ext' fun _ _ => rfl)
        (TensorProduct.ext' fun _ _ => rfl)

theorem act_opDiag (h : completion 𝓡) (Z : Subtype 𝓡.category) : act Z (opDiag W hW h) =
    (TensorProduct.comm k Z.1.V W.V).conj (completion.eval 𝓡 (tensorWith W hW Z) h) :=
  act_homOfNatural _ _ h Z

/-- The opposite coproduct on the entries of a matrix, with its first leg on `W`. -/
def insertLeg : Module.End k V.V ⊗[k] completion 𝓡 →ₐ[k]
    Module.End k (V.V ⊗[k] W.V) ⊗[k] completion 𝓡 :=
  homOfNatural (fun Z => (((TensorProduct.assoc k V.V Z.1.V W.V).symm ≪≫ₗ
    TensorProduct.rightComm k V.V Z.1.V W.V).conjAlgEquiv k).toAlgHom.comp
      (act (tensorWith W hW Z))) fun t Z Z' f hf => by
        have e := (matrixHom 𝓡 V.V t).2 (tensorWith W hW Z) (tensorWith W hW Z')
          (f.rTensor W.V) (hf.tensor (IsRepHom.id W.ρ))
        exact conj_comm_square e (TensorProduct.ext_threefold' fun _ _ _ => rfl)
          (TensorProduct.ext_threefold fun _ _ _ => rfl)

theorem act_insertLeg (t : Module.End k V.V ⊗[k] completion 𝓡) (Z : Subtype 𝓡.category) :
    act Z (insertLeg V W hW t) = ((TensorProduct.assoc k V.V Z.1.V W.V).symm ≪≫ₗ
      TensorProduct.rightComm k V.V Z.1.V W.V).conj (act (tensorWith W hW Z) t) :=
  act_homOfNatural _ _ t Z

theorem insertLeg_tmul (f : Module.End k V.V) (h : completion 𝓡) :
    insertLeg V W hW (f ⊗ₜ[k] h) =
      firstLeg k V.V W.V _ (f ⊗ₜ[k] 1) * secondLeg k V.V W.V _ (opDiag W hW h) := by
  refine act_ext fun Z => ?_
  rw [act_insertLeg, map_mul, act_firstLeg, act_secondLeg, act_opDiag]
  refine TensorProduct.ext_threefold fun v w z => ?_
  have e : ∀ s : Z.1.V ⊗[k] W.V, TensorProduct.rightComm k V.V Z.1.V W.V
      ((TensorProduct.assoc k V.V Z.1.V W.V).symm (f v ⊗ₜ[k] s)) =
        (TensorProduct.rightComm k V.V Z.1.V W.V).conj
          ((act Z (f ⊗ₜ[k] (1 : completion 𝓡))).rTensor W.V)
          ((TensorProduct.assoc k V.V W.V Z.1.V).symm
            (v ⊗ₜ[k] TensorProduct.comm k Z.1.V W.V s)) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
    | tmul z w => simp [LinearEquiv.conj_apply, act_tmul_one]
  exact e (completion.eval 𝓡 (tensorWith W hW Z) h (z ⊗ₜ[k] w))

/-- `(id ⊗ Δᵒᵖ) R = R₁₂ R₁₃`. -/
theorem insertLeg_upper : insertLeg V W hW (upper 𝓡 V hV).val =
    (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * firstLeg k V.V W.V _ (upper 𝓡 V hV).val := by
  refine act_ext fun Z => ?_
  rw [act_insertLeg, map_mul, act_firstLeg, act_upper V hV Z, act_tmul_one,
    act_upper V hV (tensorWith W hW Z)]
  refine (congrArg _ (𝓡.rMatrix_tensor_right V Z.1 W hV Z.2 hW)).trans ?_
  rw [conj_mul, conj_turn_leftComm, conj_turn_assoc]

/-- `(id ⊗ Δᵒᵖ) R₂₁ = R₃₁ R₂₁`. -/
theorem insertLeg_lower : insertLeg V W hW (lower 𝓡 V hV).val =
    firstLeg k V.V W.V _ (lower 𝓡 V hV).val * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 := by
  refine act_ext fun Z => ?_
  rw [act_insertLeg, map_mul, act_firstLeg, act_lower V hV Z, act_tmul_one,
    act_lower V hV (tensorWith W hW Z)]
  refine (congrArg _ (𝓡.rMatrixSwap_tensor_right Z.1 W Z.2 hW V hV)).trans ?_
  rw [conj_mul, conj_turn_leftComm, conj_turn_assoc]

/-- The matrix of operators on the completion that takes an element to its opposite coproduct. -/
def translation : Module.End k W.V ⊗[k] Module.End k (completion 𝓡) :=
  (exists_valueAt_eq (opDiag W hW).toLinearMap).choose

theorem valueAt_translation (h : completion 𝓡) :
    valueAt h (translation W hW) = opDiag W hW h :=
  (exists_valueAt_eq (opDiag W hW).toLinearMap).choose_spec h

theorem secondLeg_translation_mul (t : Module.End k V.V ⊗[k] completion 𝓡) :
    secondLeg k V.V W.V (Module.End k (completion 𝓡)) (translation W hW) *
        leftMul k _ _ (firstLeg k V.V W.V _ t) =
      leftMul k _ _ (insertLeg V W hW t) *
        secondLeg k V.V W.V (Module.End k (completion 𝓡)) (translation W hW) :=
  secondLeg_mul_leftMul (valueAt_translation W hW) (insertLeg_tmul V W hW) t

theorem firstLeg_translation_mul (t : Module.End k W.V ⊗[k] completion 𝓡) :
    firstLeg k V.V W.V (Module.End k (completion 𝓡)) (translation V hV) *
        leftMul k _ _ (secondLeg k V.V W.V _ t) =
      leftMul k _ _ (conjLeg _ (TensorProduct.comm k W.V V.V) (insertLeg W V hV t)) *
        firstLeg k V.V W.V (Module.End k (completion 𝓡)) (translation V hV) :=
  firstLeg_mul_leftMul (valueAt_translation V hV) (insertLeg_tmul W V hV) t

theorem act_conjLeg {E F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
    (e : E ≃ₗ[k] F) (t : Module.End k E ⊗[k] completion 𝓡) (Z : Subtype 𝓡.category) :
    act Z (conjLeg _ e t) = (LinearEquiv.rTensor Z.1.V e).conj (act Z t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u => exact TensorProduct.ext' fun _ _ => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The translations of a tensor product. -/
theorem translation_tensor :
    firstLeg k V.V W.V (Module.End k (completion 𝓡)) (translation V hV) *
        secondLeg k V.V W.V (Module.End k (completion 𝓡)) (translation W hW) =
      translation (V.tensor W) (𝓡.tensor_mem V W hV hW) := by
  refine valueAt_ext fun h => ?_
  refine (firstLeg_mul_secondLeg (valueAt_translation V hV) (insertLeg_tmul W V hV) _ h).trans ?_
  refine Eq.trans ?_ (valueAt_translation (V.tensor W) (𝓡.tensor_mem V W hV hW) h).symm
  refine act_ext fun Z => ?_
  rw [act_conjLeg, act_insertLeg, valueAt_translation, act_opDiag]
  refine Eq.trans ?_ (act_opDiag (V.tensor W) _ h Z).symm
  have e := completion.eval_comp h (Z := tensorWith W hW (tensorWith V hV Z))
    (Z' := tensorWith (V.tensor W) (𝓡.tensor_mem V W hV hW) Z)
    (f := (TensorProduct.assoc k Z.1.V V.V W.V).toLinearMap) (isRepHom_assoc Z.1.ρ V.ρ W.ρ)
  refine Eq.trans ?_ (congrArg (TensorProduct.comm k Z.1.V (V.V ⊗[k] W.V)).conj
    (eq_conj_of_comp e).symm)
  have h' : (TensorProduct.comm k (Z.1.V ⊗[k] V.V) W.V ≪≫ₗ
      (TensorProduct.assoc k W.V Z.1.V V.V).symm ≪≫ₗ TensorProduct.rightComm k W.V Z.1.V V.V ≪≫ₗ
        LinearEquiv.rTensor Z.1.V (TensorProduct.comm k W.V V.V)).toLinearMap =
      (TensorProduct.assoc k Z.1.V V.V W.V ≪≫ₗ
        TensorProduct.comm k Z.1.V (V.V ⊗[k] W.V)).toLinearMap :=
    TensorProduct.ext_threefold fun _ _ _ => rfl
  exact TensorProduct.ext_threefold fun v w z => LinearMap.congr_fun h'
    (completion.eval 𝓡 (tensorWith W hW (tensorWith V hV Z)) h ((z ⊗ₜ[k] v) ⊗ₜ[k] w))

/-- The translations are natural. -/
theorem translation_natural {f : V.V →ₗ[k] W.V} (hf : IsRepHom V.ρ W.ρ f) :
    (LinearMap.llcomp k V.V V.V W.V f).rTensor (Module.End k (completion 𝓡)) (translation V hV) =
      (LinearMap.lcomp k W.V f).rTensor (Module.End k (completion 𝓡)) (translation W hW) := by
  refine intertwines_of_valueAt fun h => ?_
  rw [valueAt_translation, valueAt_translation]
  refine intertwines_of_act fun Z => ?_
  rw [act_opDiag, act_opDiag]
  exact conj_comm_square (completion.eval_comp h (Z := tensorWith V hV Z) (Z' := tensorWith W hW Z)
    (f := f.lTensor Z.1.V) ((IsRepHom.id Z.1.ρ).tensor hf)) (TensorProduct.ext' fun _ _ => rfl)
      (TensorProduct.ext' fun _ _ => rfl)

/-- The translation of the trivial module. -/
theorem translation_trivial : translation (FDRep.trivial k U) 𝓡.trivial_mem = 1 := by
  refine valueAt_ext fun h => ?_
  refine (valueAt_translation _ _ h).trans (act_ext fun Z => (act_opDiag _ _ h Z).trans ?_)
  have e := completion.eval_comp h (Z := tensorWith (FDRep.trivial k U) 𝓡.trivial_mem Z) (Z' := Z)
    (f := (TensorProduct.rid k Z.1.V).toLinearMap) (isRepHom_rid Z.1.ρ)
  refine TensorProduct.ext' fun (c : k) z => ?_
  have e' : completion.eval 𝓡 (tensorWith (FDRep.trivial k U) 𝓡.trivial_mem Z) h (z ⊗ₜ[k] c) =
      completion.eval 𝓡 Z h (c • z) ⊗ₜ[k] (1 : k) :=
    (TensorProduct.rid k Z.1.V).injective (((LinearMap.congr_fun e (z ⊗ₜ[k] c)).trans
      (congrArg (completion.eval 𝓡 Z h) (TensorProduct.rid_tmul z c))).trans
        (by rw [TensorProduct.rid_tmul, one_smul]))
  refine (congrArg (TensorProduct.comm k Z.1.V k) e').trans ?_
  rw [map_smul, ← TensorProduct.smul_tmul', map_smul, TensorProduct.comm_tmul]
  change c • ((1 : k) ⊗ₜ[k] completion.eval 𝓡 Z h z) = c ⊗ₜ[k] completion.eval 𝓡 Z h z
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end Diagonal

end FurtherNotions.QuantumDModule

end
