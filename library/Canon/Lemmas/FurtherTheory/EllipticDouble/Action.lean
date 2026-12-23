/-
The action of a ribbon Hopf algebra on its algebra of quantum differential operators.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.NaturalFamily

/-!
# The action of `U` on `D_q(U)`

`U` acts on `D_q(U)` by `x ▷ A_W = S(x₁) A_W x₂` and `x ▷ B_W = S(x₁) B_W x₂` (`act_matA`,
`act_matB`). The entries of these matrices generate `D_q(U)` (`double_induction`).
-/

open TensorProduct Coalgebra Hopf Hopf.RibbonCompletion
open Hopf.RibbonCompletion.EllipticDouble

universe u v

noncomputable section

namespace FurtherTheory.EllipticAction

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- `x ▷ (c d) = (x₁ ▷ c) (x₂ ▷ d)` in a module algebra. -/
theorem act_mul {A : Type*} [Ring A] [Algebra k A] (M : Bialgebra.ModuleAlgebra k U A) (x : U)
    (c d : A) : M.act x (c * d) =
      ∑ i ∈ (ℛ k x).index, M.act ((ℛ k x).left i) c * M.act ((ℛ k x).right i) d := by
  change (QuantumGroup.QuiverFrobenius.actionHom M (c * d)).ofConv x = _
  rw [map_mul, (ℛ k x).convMul_apply]
  rfl

/-- The map `a ⊗ b ↦ S(a) c b` for a matrix `c` on a module. -/
def sandwich {D : Type*} [Ring D] [Algebra k D] (W : Hopf.FDRep k U) (c : Module.End k W.V ⊗[k] D) :
    U ⊗[k] U →ₗ[k] Module.End k W.V ⊗[k] D :=
  LinearMap.mul' k _ ∘ₗ TensorProduct.map
    (LinearMap.mulRight k c ∘ₗ (TensorProduct.mk k _ _).flip 1 ∘ₗ W.ρ.toLinearMap ∘ₗ
      HopfAlgebra.antipode k)
    ((TensorProduct.mk k _ _).flip 1 ∘ₗ W.ρ.toLinearMap)

/-- `sandwich W c` on a pure tensor. -/
theorem sandwich_tmul {D : Type*} [Ring D] [Algebra k D] (W : Hopf.FDRep k U)
    (c : Module.End k W.V ⊗[k] D) (a b : U) : sandwich W c (a ⊗ₜ[k] b) =
      W.ρ (HopfAlgebra.antipode k a) ⊗ₜ[k] 1 * c * W.ρ b ⊗ₜ[k] 1 := rfl

/-- The action on the matrices of generators. -/
theorem act_generatorMatrix (b : Bool) (W : Hopf.FDRep k U) (hW : 𝓡.category W) (x : U) :
    (𝓡.EllipticDouble.2.1.act x).lTensor _
        ((proj 𝓡).toLinearMap.lTensor _ (generatorMatrix 𝓡 b W hW)) =
      sandwich W ((proj 𝓡).toLinearMap.lTensor _ (generatorMatrix 𝓡 b W hW)) (comul x) := by
  have e₁ : ∀ t, (𝓡.EllipticDouble.2.1.act x).lTensor (Module.End k W.V)
      ((proj 𝓡).toLinearMap.lTensor _ t) =
        (entrywise (Module.End k W.V) (orbitHom (prodRep (coefficientRep 𝓡) (coefficientRep 𝓡))
          (Rel 𝓡)) t).ofConv x := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, WithConv.ofConv_zero, LinearMap.zero_apply]; rfl
    | add s t hs ht =>
      simp only [map_add, hs, ht, WithConv.ofConv_add, LinearMap.add_apply]; rfl
    | tmul f t =>
      rw [entrywise_tmul]
      exact congrArg (f ⊗ₜ[k] ·) (presentedAction_act _ (orbitHom_rel 𝓡) x t)
  have e₂ : ∀ t, Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) (proj 𝓡) t =
      (proj 𝓡).toLinearMap.lTensor _ t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f t => rfl
  rw [e₁, (isConjugated_generatorMatrix 𝓡 b W hW).apply x, ← (ℛ k x).eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun c => _ * c * _) (e₂ _)

/-- The action on the canonical matrices, `x ▷ A_W = S(x₁) A_W x₂`. -/
theorem act_matA (W : Hopf.FDRep k U) (hW : 𝓡.category W) (x : U) :
    (𝓡.EllipticDouble.2.1.act x).lTensor _ (matA 𝓡 W hW) = sandwich W (matA 𝓡 W hW) (comul x) :=
  act_generatorMatrix 𝓡 false W hW x

/-- The action on the canonical matrices, `x ▷ B_W = S(x₁) B_W x₂`. -/
theorem act_matB (W : Hopf.FDRep k U) (hW : 𝓡.category W) (x : U) :
    (𝓡.EllipticDouble.2.1.act x).lTensor _ (matB 𝓡 W hW) = sandwich W (matB 𝓡 W hW) (comul x) :=
  act_generatorMatrix 𝓡 true W hW x

/-- The entries of the canonical matrices are the generators. -/
theorem entry_proj (b : Bool) (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) :
    entry _ ω ((proj 𝓡).toLinearMap.lTensor _ (generatorMatrix 𝓡 b W hW)) =
      proj 𝓡 (generator 𝓡 b (𝓡.coefficient W hW ω)) :=
  (lid_rTensor_lTensor ω _ _).trans
    (congrArg (proj 𝓡) (𝓡.lid_rTensor_canonicalElement (generator 𝓡 b) W hW ω))

/-- A property of the elements of `D_q(U)` that holds for the entries of the canonical matrices
and passes to sums and products holds for all. -/
theorem double_induction {P : 𝓡.EllipticDouble → Prop}
    (hA : ∀ W hW ω, P (entry _ ω (matA 𝓡 W hW))) (hB : ∀ W hW ω, P (entry _ ω (matB 𝓡 W hW)))
    (hs : ∀ c : k, P (algebraMap k _ c)) (hadd : ∀ c d, P c → P d → P (c + d))
    (hmul : ∀ c d, P c → P d → P (c * d)) (d : 𝓡.EllipticDouble) : P d := by
  obtain ⟨t, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel 𝓡) d
  induction t using TensorAlgebra.induction with
  | algebraMap c => exact (AlgHom.commutes (RingQuot.mkAlgHom k (Rel 𝓡)) c).symm ▸ hs c
  | ι m =>
    obtain ⟨c, d⟩ := m
    obtain ⟨V, hV, ω, rfl⟩ := exists_coefficient c
    obtain ⟨W, hW, φ, rfl⟩ := exists_coefficient d
    have h₁ := entry_proj 𝓡 false V hV ω ▸ hA V hV ω
    have h₂ := entry_proj 𝓡 true W hW φ ▸ hB W hW φ
    have h := hadd _ _ h₁ h₂
    rw [← map_add] at h
    have e : TensorAlgebra.ι k (𝓡.coefficient V hV ω, 𝓡.coefficient W hW φ) =
        generator 𝓡 false (𝓡.coefficient V hV ω) + generator 𝓡 true (𝓡.coefficient W hW φ) := by
      simp [generator, ← map_add]
    rw [e]
    exact h
  | mul c d hc hd => exact (map_mul (RingQuot.mkAlgHom k (Rel 𝓡)) c d).symm ▸ hmul _ _ hc hd
  | add c d hc hd => exact (map_add (RingQuot.mkAlgHom k (Rel 𝓡)) c d).symm ▸ hadd _ _ hc hd

end FurtherTheory.EllipticAction
