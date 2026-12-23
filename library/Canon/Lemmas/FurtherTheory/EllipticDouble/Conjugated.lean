/-
The canonical matrices of the algebra of quantum differential operators are acted on by conjugation.
-/
import Canon.Lemmas.FurtherTheory.EllipticDouble.Action
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleFamily
import Canon.QuantumGroup.QuantumDModule.Operators

/-!
# Conjugated matrices over `D_q(U)`

`U` acts on a matrix `t` over a module algebra by conjugation if `x ▷ t = S(x₁) t x₂`.  Products and
inverses of such matrices are again such (`IsConjugated.mul`, `IsConjugated.inverse`).  Over
`D_q(U)` the canonical matrices `A_W`, `B_W` and the moment matrices are so (`isConjugated_matA`,
`isConjugated_matB`, `isConjugated_momentMatrix`).
-/

open TensorProduct Coalgebra Hopf Hopf.RibbonCompletion QuantumGroup.QuiverFrobenius
open Hopf.RibbonCompletion.EllipticDouble

universe u v w

noncomputable section

namespace FurtherTheory

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

section Conjugated

variable {D E : Type*} [Ring D] [Algebra k D] [Ring E] [Algebra k E] {ρ : U →ₐ[k] E}

/-- A module algebra acts on the entries of a matrix. -/
theorem entrywise_actionHom (M : Bialgebra.ModuleAlgebra k U D) (t : E ⊗[k] D) (x : U) :
    (entrywise E (actionHom M) t).ofConv x = (M.act x).lTensor E t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e d => simp [entrywise_tmul]
  | add s t hs ht => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, hs, ht]

variable {θ : D →ₐ[k] WithConv (U →ₗ[k] D)} {s t : E ⊗[k] D}

/-- A matrix on which `U` acts by conjugation, in terms of the constants. -/
theorem isConjugated_iff : IsConjugated θ (AlgHom.id k D) ρ t ↔ entrywise E θ t =
    (unitOver D ρ)⁻¹.val * constHom t * (unitOver D ρ).val := by
  rw [IsConjugated, show Algebra.TensorProduct.map (AlgHom.id k E) (AlgHom.id k D) = AlgHom.id k _
    from Algebra.TensorProduct.map_id]
  rfl

/-- Products of conjugated matrices are conjugated. -/
theorem IsConjugated.mul (hs : IsConjugated θ (AlgHom.id k D) ρ s)
    (ht : IsConjugated θ (AlgHom.id k D) ρ t) : IsConjugated θ (AlgHom.id k D) ρ (s * t) := by
  rw [isConjugated_iff] at hs ht ⊢
  rw [map_mul, map_mul, hs, ht]
  simp only [mul_assoc, Units.mul_inv_cancel_left]

/-- Inverses of conjugated matrices are conjugated. -/
theorem IsConjugated.inverse (ht : IsConjugated θ (AlgHom.id k D) ρ t) (h : IsUnit t) :
    IsConjugated θ (AlgHom.id k D) ρ (Ring.inverse t) := by
  obtain ⟨t, rfl⟩ := h
  rw [isConjugated_iff] at ht ⊢
  rw [Ring.inverse_unit]
  have e : Units.map (entrywise E θ).toMonoidHom t = (unitOver D ρ)⁻¹ *
      Units.map (constHom (k := k) (H := U) (A := E ⊗[k] D)).toMonoidHom t * unitOver D ρ :=
    Units.ext ht
  have e' := congrArg (·⁻¹) e
  rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc] at e'
  exact congrArg Units.val e'

/-- A matrix of scalars that commutes with `U` is conjugated. -/
theorem isConjugated_tmul_one {r : E} (hr : ∀ x, Commute r (ρ x)) :
    IsConjugated θ (AlgHom.id k D) ρ (r ⊗ₜ[k] 1) := by
  have h : Commute (constHom (r ⊗ₜ[k] (1 : D))) (unitOver D ρ).val := commute_constHom fun x => by
    simp [convUnit, Commute, SemiconjBy, (hr x).eq]
  rw [isConjugated_iff, entrywise_tmul_one, mul_assoc, h.eq, Units.inv_mul_cancel_left]

end Conjugated

namespace EllipticAction

variable {𝓡 : RibbonCompletion k U} (W : Hopf.FDRep k U) (hW : 𝓡.category W)

private theorem isConjugated_proj (b : Bool) :
    IsConjugated (actionHom 𝓡.EllipticDouble.2.1) (AlgHom.id k 𝓡.EllipticDouble) W.ρ
      ((proj 𝓡).toLinearMap.lTensor _ (generatorMatrix 𝓡 b W hW)) := by
  rw [isConjugated_iff]
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  rw [entrywise_actionHom, act_generatorMatrix, conj_convUnit_apply, ← (ℛ k x).eq, map_sum]
  rfl

/-- `U` acts on `A_W` by `x ▷ A_W = S(x₁) A_W x₂`. -/
theorem isConjugated_matA :
    IsConjugated (actionHom 𝓡.EllipticDouble.2.1) (AlgHom.id k 𝓡.EllipticDouble) W.ρ
      (matA 𝓡 W hW) :=
  isConjugated_proj W hW false

/-- `U` acts on `B_W` by `x ▷ B_W = S(x₁) B_W x₂`. -/
theorem isConjugated_matB :
    IsConjugated (actionHom 𝓡.EllipticDouble.2.1) (AlgHom.id k 𝓡.EllipticDouble) W.ρ
      (matB 𝓡 W hW) :=
  isConjugated_proj W hW true

/-- `U` acts on the moment matrices of `D_q(U)` by `x ▷ μ_W = S(x₁) μ_W x₂`. -/
theorem isConjugated_momentMatrix :
    IsConjugated (actionHom 𝓡.EllipticDouble.2.1) (AlgHom.id k 𝓡.EllipticDouble) W.ρ
      (𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW)) := by
  have hA := isConjugated_matA W hW
  have hB := isConjugated_matB W hW
  have hν : ∀ x, Commute ((𝓡.ribbon W hW : Module.End k W.V) *
      (𝓡.ribbon W hW : Module.End k W.V)) (W.ρ x) := fun x =>
    have h : Commute (𝓡.ribbon W hW : Module.End k W.V) (W.ρ x) := 𝓡.ribbon_isRepHom W hW x
    h.mul_left h
  exact (isConjugated_tmul_one hν).mul (((hB.mul (hA.inverse
    ((isFusionFamily_matA 𝓡).isUnit W hW))).mul (hB.inverse
      ((isFusionFamily_matB 𝓡).isUnit W hW))).mul hA)

/-- The action of `U` on the moment matrices as a linear map of the coproduct. -/
theorem act_momentMatrix (x : U) :
    (𝓡.EllipticDouble.2.1.act x).lTensor _ (𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW)) =
      sandwich W (𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW)) (comul x) := by
  rw [← entrywise_actionHom, isConjugated_iff.1 (isConjugated_momentMatrix W hW),
    conj_convUnit_apply, ← (ℛ k x).eq, map_sum]
  rfl

end EllipticAction

end FurtherTheory
