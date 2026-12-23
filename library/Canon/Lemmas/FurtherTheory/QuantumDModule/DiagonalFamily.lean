/-
Fusion families from matrices that carry an action to the diagonal one.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CrossedFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleLift
import Canon.Lemmas.QuantumGroup.QuantumDModule.Intertwines
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators

/-!
# Diagonal families

Let `σ : U → X` be a homomorphism of algebras, `L_W ∈ End W ⊗ X` the L-operator of a module `W`.
A natural family `P_W ∈ End W ⊗ X` with `P₁ P₂ = R P_{V ⊗ W}` and `L₁ R P₂ = P₂ L₁` gives the
fusion family `P_W L_W` (`IsDiagonalFamily.isFusionFamily`), and two of them with
`P₂ P'₁ = R₂₁ P'₁ P₂ R₂₁` give a crossed pair (`IsDiagonalFamily.isCrossed`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

noncomputable section

namespace FurtherTheory

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {X : Type*} [Ring X] [Algebra k X]

section Flip

variable (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- The flip takes `R₂₁` to `R`. -/
theorem conj_comm_rMatrixSwap :
    (TensorProduct.comm k W.V V.V).conj (𝓡.rMatrixSwap W V hW hV).val = (𝓡.rMatrix V W hV hW).val :=
  TensorProduct.ext' fun x y => by
    simp [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]

/-- A natural family at `V ⊗ W` and at `W ⊗ V`: they differ by the flip and `R`. -/
theorem rMatrix_mul_of_natural {a : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}
    (ha : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V),
      IsRepHom V.ρ W.ρ f → Intertwines f (a V hV) (a W hW)) :
    (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] (1 : X) * a (V.tensor W) (𝓡.tensor_mem V W hV hW) =
      conjLeg X (TensorProduct.comm k W.V V.V) (a (W.tensor V) (𝓡.tensor_mem W V hW hV)) *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 :=
  rMatrix_mul_of_intertwines V W hV hW (ha (V.tensor W) (W.tensor V) (𝓡.tensor_mem V W hV hW)
    (𝓡.tensor_mem W V hW hV) _ (𝓡.isRepHom_braidingEquiv V W hV hW))

end Flip

variable [𝓡.LOperators]

/-- The L-operator `(ρ_W ⊗ σ) R` of a module over `X`. -/
abbrev lPlusOver (σ : U →ₐ[k] X) (W : Hopf.FDRep k U) (hW : 𝓡.category W) :
    (Module.End k W.V ⊗[k] X)ˣ :=
  Units.map (Algebra.TensorProduct.map (AlgHom.id k _) σ).toMonoidHom (𝓡.lPlus W hW)

/-- A natural family that carries the action of `U` through `σ` to the diagonal one, seen at the
L-operators, with `P₁ P₂ = R P_{V ⊗ W}`. -/
structure IsDiagonalFamily (σ : U →ₐ[k] X)
    (P : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X) : Prop where
  /-- The matrix of the trivial module is `1`. -/
  trivial : P (FDRep.trivial k U) 𝓡.trivial_mem = 1
  /-- The family is natural. -/
  natural : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W) (f : V.V →ₗ[k] W.V),
    IsRepHom V.ρ W.ρ f → Intertwines f (P V hV) (P W hW)
  /-- The product `P₁ P₂ = R P_{V ⊗ W}`. -/
  tensor : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
    firstLeg k V.V W.V X (P V hV) * secondLeg k V.V W.V X (P W hW) =
      (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * P (V.tensor W) (𝓡.tensor_mem V W hV hW)
  /-- The L-operator of another module passes to the diagonal action: `L₁ R P₂ = P₂ L₁`. -/
  move : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
    firstLeg k V.V W.V X (lPlusOver 𝓡 σ V hV).val * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V X (P W hW) =
      secondLeg k V.V W.V X (P W hW) * firstLeg k V.V W.V X (lPlusOver 𝓡 σ V hV).val

variable {𝓡} {σ : U →ₐ[k] X} {P Q : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

/-- Intertwined matrices stay so after a linear map of the entries. -/
theorem intertwines_lTensor {V W Y : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [Ring Y] [Algebra k Y] (φ : Y →ₗ[k] X) {f : V →ₗ[k] W}
    {s : Module.End k V ⊗[k] Y} {t : Module.End k W ⊗[k] Y} (h : Intertwines f s t) :
    Intertwines f (φ.lTensor _ s) (φ.lTensor _ t) := by
  have h' := congrArg (φ.lTensor (V →ₗ[k] W)) h
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    ← LinearMap.rTensor_comp_lTensor] at h'

/-- The L-operators over `X` are natural. -/
theorem intertwines_lPlusOver {V W : Hopf.FDRep k U} (hV : 𝓡.category V) (hW : 𝓡.category W)
    {f : V.V →ₗ[k] W.V} (hf : IsRepHom V.ρ W.ρ f) :
    Intertwines f (lPlusOver 𝓡 σ V hV).val (lPlusOver 𝓡 σ W hW).val := by
  have h := intertwines_lTensor σ.toLinearMap (𝓡.lPlus_natural V W hV hW f hf :)
  rwa [← map_id_eq_lTensor, ← map_id_eq_lTensor] at h

/-- The L-operator at a tensor product. -/
theorem lPlusOver_tensor (V W : Hopf.FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (lPlusOver 𝓡 σ (V.tensor W) (𝓡.tensor_mem V W hV hW)).val =
      firstLeg k V.V W.V X (lPlusOver 𝓡 σ V hV).val *
        secondLeg k V.V W.V X (lPlusOver 𝓡 σ W hW).val := by
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id k _) σ) (𝓡.lPlus_tensor V W hV hW)
  rwa [map_mul, map_id_firstLeg, map_id_secondLeg] at h

/-- `p L₁ R P₂ L₂ = p P₂ L₁ L₂` in a monoid. -/
private theorem fusion_aux {M : Type*} [Monoid M] {r l₁ l₂ p p₂ : M}
    (hl : l₁ * r * p₂ = p₂ * l₁) : p * l₁ * r * (p₂ * l₂) = p * p₂ * (l₁ * l₂) := by
  calc p * l₁ * r * (p₂ * l₂) = p * (l₁ * r * p₂) * l₂ := by simp only [mul_assoc]
    _ = _ := by rw [hl]; simp only [mul_assoc]

/-- `R₂₁ P'₁ L₁ R P₂ L₂ = P₂ L₂ R₂₁ P'₁ L₁ R₂₁⁻¹` in a monoid. -/
private theorem cross_aux {M : Type*} [Monoid M] {r s s' l₁ l₂ p₁ p₂ : M} (hs : s * s' = 1)
    (h₁ : l₁ * r * p₂ = p₂ * l₁) (h₂ : l₂ * s * p₁ = p₁ * l₂) (hp : p₂ * p₁ = s * p₁ * p₂ * s)
    (hl : s * (l₂ * l₁) = l₁ * l₂ * s) :
    s * (p₁ * l₁) * r * (p₂ * l₂) = p₂ * l₂ * s * (p₁ * l₁) * s' := by
  calc s * (p₁ * l₁) * r * (p₂ * l₂) = s * p₁ * (l₁ * r * p₂) * l₂ := by simp only [mul_assoc]
    _ = s * p₁ * p₂ * (l₁ * l₂) * (s * s') := by rw [h₁, hs, mul_one]; simp only [mul_assoc]
    _ = s * p₁ * p₂ * (l₁ * l₂ * s) * s' := by simp only [mul_assoc]
    _ = s * p₁ * p₂ * s * l₂ * l₁ * s' := by rw [← hl]; simp only [mul_assoc]
    _ = p₂ * (p₁ * l₂) * l₁ * s' := by rw [← hp]; simp only [mul_assoc]
    _ = _ := by rw [← h₂]; simp only [mul_assoc]

namespace IsDiagonalFamily

/-- A matrix times the L-operator, `R` and a diagonal family times the L-operators: the L-operators
come together on the right. -/
theorem mul_lPlusOver (hP : IsDiagonalFamily 𝓡 σ P) (V W : Hopf.FDRep k U) (hV : 𝓡.category V)
    (hW : 𝓡.category W) (p : Module.End k V.V ⊗[k] X) :
    firstLeg k V.V W.V X (p * (lPlusOver 𝓡 σ V hV).val) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V X (P W hW * (lPlusOver 𝓡 σ W hW).val) =
      firstLeg k V.V W.V X p * secondLeg k V.V W.V X (P W hW) *
        (lPlusOver 𝓡 σ (V.tensor W) (𝓡.tensor_mem V W hV hW)).val := by
  rw [map_mul, map_mul, lPlusOver_tensor V W hV hW]
  exact fusion_aux (hP.move V W hV hW)

/-- **A diagonal family times the L-operators is a fusion family.** -/
theorem isFusionFamily (hP : IsDiagonalFamily 𝓡 σ P) :
    𝓡.IsFusionFamily fun W hW => P W hW * (lPlusOver 𝓡 σ W hW).val where
  trivial := by
    have h : lPlusOver 𝓡 σ (FDRep.trivial k U) 𝓡.trivial_mem = 1 := Units.ext <|
      (congrArg (Algebra.TensorProduct.map (AlgHom.id k _) σ)
        (𝓡.lPlus_trivial 𝓡.trivial_mem)).trans (map_one _)
    rw [hP.trivial, h, Units.val_one, one_mul]
  natural V W hV hW f hf := (hP.natural V W hV hW f hf).mul (intertwines_lPlusOver hV hW hf)
  fusion V W hV hW := by
    rw [hP.mul_lPlusOver V W hV hW, hP.tensor V W hV hW]
    exact mul_assoc _ _ _

/-- **Two diagonal families with `P₂ P'₁ = R₂₁ P'₁ P₂ R₂₁` give a crossed pair.** -/
theorem isCrossed (hP : IsDiagonalFamily 𝓡 σ P) (hQ : IsDiagonalFamily 𝓡 σ Q)
    (h : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
      secondLeg k V.V W.V X (P W hW) * firstLeg k V.V W.V X (Q V hV) =
        (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 * firstLeg k V.V W.V X (Q V hV) *
          secondLeg k V.V W.V X (P W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1) :
    𝓡.IsCrossed (fun W hW => P W hW * (lPlusOver 𝓡 σ W hW).val)
      fun W hW => Q W hW * (lPlusOver 𝓡 σ W hW).val := by
  intro V W hV hW
  rw [map_mul, map_mul]
  refine cross_aux ?_ (hP.move V W hV hW) ?_ (h V W hV hW) ?_
  · rw [Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul]
    rfl
  · have e := congrArg (conjLeg X (TensorProduct.comm k W.V V.V)) (hQ.move W V hW hV)
    simp only [map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg] at e
    exact e
  · have e := congrArg (conjLeg X (TensorProduct.comm k W.V V.V))
      (rMatrix_mul_of_natural 𝓡 W V hW hV fun V W hV hW f hf =>
        intertwines_lPlusOver (σ := σ) hV hW hf)
    rw [lPlusOver_tensor W V hW hV, lPlusOver_tensor V W hV hW] at e
    simp only [map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg] at e
    exact e

end IsDiagonalFamily

end FurtherTheory

end
