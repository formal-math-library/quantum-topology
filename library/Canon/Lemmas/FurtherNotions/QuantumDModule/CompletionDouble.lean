/-
The algebra of quantum differential operators acts on the completion of `U`.
-/
import Canon.Lemmas.FurtherNotions.QuantumDModule.CompletionAction
import Canon.Lemmas.FurtherNotions.QuantumDModule.TranslationFamily

/-!
# `D_q(U)` acts on the completion of `U`

The entries of the `B_W` act by the left multiplication with the entries of `(ρ_W ⊗ id)(R₂₁ R)`, and
those of the `A_W` by translations (`exists_action`).  If the modules of the class separate the
elements of `U` and Rosso's map is a bijection onto a subspace of `U`, then the entries of the `B_W`
are a copy of it (`eq_zero_of_matB`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace FurtherNotions.QuantumDModule

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- The L-operators and translations of the completion. -/
theorem isTranslation_translation : IsTranslation 𝓡 (upper 𝓡) translation where
  lop_trivial := Units.ext (act_ext fun Z =>
    (act_upper _ 𝓡.trivial_mem Z).trans
      ((𝓡.rMatrix_trivial_left Z.1 𝓡.trivial_mem Z.2).trans (map_one _).symm))
  lop_natural V W hV hW _ hf := upper_natural V W hV hW hf
  lop_tensor := upper_tensor
  trivial := translation_trivial
  natural V W hV hW _ hf := translation_natural V W hV hW hf
  tensor := translation_tensor
  move V W hV hW := (secondLeg_translation_mul V W hW _).trans
    (congrArg (leftMul k (V.V ⊗[k] W.V) (completion 𝓡) · * _) (insertLeg_upper V W hV hW))

private theorem fusion_mul {M : Type*} [Monoid M] {r l₁ l₂ m₁ m₂ : M}
    (h₁ : r * (m₂ * m₁) = m₁ * m₂ * r) (h₂ : l₁ * r * m₂ = m₂ * r * l₁) :
    m₁ * l₁ * r * (m₂ * l₂) = r * (m₂ * m₁ * (l₁ * l₂)) := by
  calc m₁ * l₁ * r * (m₂ * l₂) = m₁ * (l₁ * r * m₂) * l₂ := by simp only [mul_assoc]
    _ = m₁ * m₂ * r * (l₁ * l₂) := by rw [h₂]; simp only [mul_assoc]
    _ = r * (m₂ * m₁ * (l₁ * l₂)) := by rw [← h₁]; simp only [mul_assoc]

/-- The product of the L-operators `(ρ_W ⊗ id)(R₂₁ R)`. -/
def monodromyMatrix (W : Hopf.FDRep k U) (hW : 𝓡.category W) :
    Module.End k W.V ⊗[k] completion 𝓡 :=
  (lower 𝓡 W hW).val * (upper 𝓡 W hW).val

variable {𝓡} in
/-- The fusion of the matrices `(ρ_W ⊗ id)(R₂₁ R)` over the completion. -/
theorem fusion_monodromyMatrix (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    firstLeg k V.V W.V _ (monodromyMatrix 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V _ (monodromyMatrix 𝓡 W hW) =
      (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        monodromyMatrix 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) := by
  have h₃ : monodromyMatrix 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) = _ :=
    congrArg₂ (· * ·) (lower_tensor V W hV hW) (upper_tensor V W hV hW)
  have h₁ : firstLeg k V.V W.V _ (monodromyMatrix 𝓡 V hV) = _ :=
    map_mul (firstLeg k V.V W.V (completion 𝓡)) (lower 𝓡 V hV).val (upper 𝓡 V hV).val
  have h₂ : secondLeg k V.V W.V _ (monodromyMatrix 𝓡 W hW) = _ :=
    map_mul (secondLeg k V.V W.V (completion 𝓡)) (lower 𝓡 W hW).val (upper 𝓡 W hW).val
  rw [h₁, h₂, h₃]
  exact fusion_mul (lower_yangBaxter V W hV hW) (upper_lower_yangBaxter V W hV hW)

/-- The matrices `(ρ_W ⊗ id)(R₂₁ R)` act as `R₂₁ R`. -/
theorem act_monodromyMatrix (W : Hopf.FDRep k U) (hW : 𝓡.category W) (Z : Subtype 𝓡.category) :
    act Z (monodromyMatrix 𝓡 W hW) =
      (𝓡.rMatrixSwap W Z.1 hW Z.2).val * (𝓡.rMatrix W Z.1 hW Z.2).val :=
  (map_mul (act Z) (lower 𝓡 W hW).val (upper 𝓡 W hW).val).trans
    (congrArg₂ (· * ·) (act_lower W hW Z) (act_upper W hW Z))

/-- The matrices `(ρ_W ⊗ id)(R₂₁ R)` over the completion are a fusion family. -/
theorem isFusionFamily_monodromyMatrix : 𝓡.IsFusionFamily (monodromyMatrix 𝓡) where
  trivial := act_ext fun Z => by
    refine (act_monodromyMatrix 𝓡 _ 𝓡.trivial_mem Z).trans ?_
    refine (congrArg₂ (· * ·) (𝓡.rMatrixSwap_trivial_left Z.1 𝓡.trivial_mem Z.2)
      (𝓡.rMatrix_trivial_left Z.1 𝓡.trivial_mem Z.2)).trans ?_
    exact (mul_one _).trans (map_one _).symm
  natural V W hV hW f hf :=
    Intertwines.mul (lower_natural V W hV hW hf) (upper_natural V W hV hW hf)
  fusion := fusion_monodromyMatrix

section Flip

variable {X E F : Type*} [Ring X] [Algebra k X] [AddCommGroup E] [Module k E] [AddCommGroup F]
  [Module k F] {r : Module.End k (F ⊗[k] E)} {a : Module.End k F ⊗[k] X} {b : Module.End k E ⊗[k] X}

private theorem flip_mixed (h : firstLeg k F E X a * r ⊗ₜ[k] 1 * secondLeg k F E X b =
      secondLeg k F E X b * r ⊗ₜ[k] 1 * firstLeg k F E X a) :
    secondLeg k E F X a * (TensorProduct.comm k F E).conj r ⊗ₜ[k] 1 * firstLeg k E F X b =
      firstLeg k E F X b * (TensorProduct.comm k F E).conj r ⊗ₜ[k] 1 * secondLeg k E F X a := by
  have h' := congrArg (conjLeg X (TensorProduct.comm k F E)) h
  rwa [map_mul, map_mul, map_mul, map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg] at h'

end Flip

variable {𝓡} (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- The Yang–Baxter equation `R₂₃ R₂₁ R₃₁ = R₃₁ R₂₁ R₂₃`. -/
theorem swap_upper_lower_yangBaxter :
    secondLeg k V.V W.V _ (upper 𝓡 W hW).val * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V _ (lower 𝓡 V hV).val =
      firstLeg k V.V W.V _ (lower 𝓡 V hV).val * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V _ (upper 𝓡 W hW).val :=
  flip_mixed (upper_lower_yangBaxter W V hW hV)

variable (𝓡) in
/-- **`D_q(U)` acts on the completion of `U`**, the entries of the `B_W` by left multiplication with
those of `(ρ_W ⊗ id)(R₂₁ R)`. -/
theorem exists_action : ∃ φ : 𝓡.EllipticDouble →ₐ[k] Module.End k (completion 𝓡),
    ∀ (W : Hopf.FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ (EllipticDouble.matB 𝓡 W hW) =
        leftMul k W.V _ (monodromyMatrix 𝓡 W hW) := by
  exact (isTranslation_translation 𝓡).exists_action swap_upper_lower_yangBaxter
    (fun V W hV hW => (secondLeg_translation_mul V W hW _).trans
      (congrArg (leftMul k (V.V ⊗[k] W.V) (completion 𝓡) · * _) (insertLeg_lower V W hV hW)))
    (isFusionFamily_monodromyMatrix 𝓡)

variable (𝓡) in
/-- The action of `U` on the modules of the class. -/
def ofAlgebra : U →ₐ[k] completion 𝓡 :=
  AlgHom.codRestrict (AlgHom.pi fun Z : Subtype 𝓡.category => Z.1.ρ) _ fun x _ _ _ hf => hf x

variable (𝓡) in
theorem ofAlgebra_injective (h : 𝓡.HasEnoughModules) : Function.Injective (ofAlgebra 𝓡) :=
  (injective_iff_map_eq_zero _).2 fun x hx =>
    h x fun W hW => congrFun (congrArg Subtype.val hx) ⟨W, hW⟩

/-- Rosso's map, seen in the completion. -/
theorem ofAlgebra_lTensor {e : 𝓡.coefficientSpace →ₗ[k] U} (he : 𝓡.IsRossoMap e) :
    (ofAlgebra 𝓡).toLinearMap.lTensor _ (e.lTensor _ (𝓡.canonicalElement W hW)) =
      monodromyMatrix 𝓡 W hW := by
  refine act_ext fun Z => Eq.trans ?_ ((he W Z.1 hW Z.2).trans (act_monodromyMatrix 𝓡 W hW Z).symm)
  generalize e.lTensor _ (𝓡.canonicalElement W hW) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul f u => rfl

/-- **The entries of the `B_W` are a copy of the image of Rosso's map.** -/
theorem eq_zero_of_matB {e : 𝓡.coefficientSpace →ₗ[k] U} (he : 𝓡.IsRossoMap e)
    (hU : 𝓡.HasEnoughModules) {f : 𝓡.coefficientSpace →ₗ[k] 𝓡.EllipticDouble}
    (hf : ∀ W hW, f.lTensor _ (𝓡.canonicalElement W hW) = EllipticDouble.matB 𝓡 W hW)
    {c : 𝓡.coefficientSpace} (hc : f c = 0) : e c = 0 := by
  obtain ⟨φ, hφ⟩ := exists_action 𝓡
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  have h₁ : φ (f (𝓡.coefficient W hW ω)) =
      Algebra.lmul k _ (ofAlgebra 𝓡 (e (𝓡.coefficient W hW ω))) := by
    have h := congrArg (fun t => TensorProduct.lid k _ (ω.rTensor _ t)) (hφ W hW)
    have e₁ := lid_rTensor_canonicalElement 𝓡 (Y := Module.End k (completion 𝓡))
      (φ.toLinearMap ∘ₗ f) W hW ω
    have e₂ := lid_rTensor_canonicalElement 𝓡 (Y := Module.End k (completion 𝓡))
      ((Algebra.lmul k (completion 𝓡)).toLinearMap ∘ₗ (ofAlgebra 𝓡).toLinearMap ∘ₗ e) W hW ω
    rw [LinearMap.lTensor_comp_apply] at e₁ e₂
    rw [LinearMap.lTensor_comp_apply, ofAlgebra_lTensor W hW he] at e₂
    rw [hf] at e₁
    refine e₁.symm.trans (Eq.trans ?_ e₂)
    rw [map_id_eq_lTensor, leftMul, map_id_eq_lTensor] at h
    exact h
  rw [hc, map_zero] at h₁
  refine ofAlgebra_injective 𝓡 hU ?_
  have h₂ := LinearMap.congr_fun h₁ 1
  rw [map_zero]
  simpa using h₂.symm

end FurtherNotions.QuantumDModule

end
