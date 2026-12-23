/-
A quantum moment map turns equivariant matrices into operators that commute with the action.
-/
import Canon.FurtherTheory.QuantumDModule.MomentMap
import Canon.Lemmas.FurtherTheory.QuantumDModule.EntrywiseAction

/-!
# Quantum moment maps and equivariant matrices

Let `μ : U' → D` be a quantum moment map into a module algebra `D` over a Hopf algebra `U`, so that
`μ(x) d = (x₁ ▷ d) μ(x₂)`, let `ρ : U → E` be a homomorphism of algebras and `t` a matrix in
`E ⊗ D` on whose entries `U` acts by conjugation, `x ▷ t = S(x₁) t x₂`.  Then `t` commutes with
`x₁ ⊗ μ(x₂)` for every `x` in `U'` (`commute_map_coact`).
-/

open TensorProduct WithConv Coalgebra QuantumGroup.QuiverFrobenius FurtherTheory

noncomputable section

namespace FurtherNotions.QuantumDModule

variable {k U U' D E : Type*} [Field k] [Ring U] [HopfAlgebra k U] [Ring U'] [Algebra k U']
  [Ring D] [Algebra k D] [Ring E] [Algebra k E]

/-- The moment map equation for a matrix: `μ(x) t = (x₁ ▷ t) μ(x₂)`, where `U` acts on the
entries of `t`. -/
theorem one_tmul_mul (M : Bialgebra.ModuleAlgebra k U D) (δ : U' →ₐ[k] U ⊗[k] U')
    (μ : U' →ₐ[k] D)
    (hμ : ∀ x a, μ x * a = LinearMap.mul' k D
      (TensorProduct.map (M.act.toLinearMap.flip a) μ.toLinearMap (δ x)))
    (x : U') (t : E ⊗[k] D) :
    (1 ⊗ₜ[k] μ x) * t = LinearMap.mul' k (E ⊗[k] D)
      (TensorProduct.map (entrywise E (actionHom M) t).ofConv
        ((Algebra.TensorProduct.includeRight : D →ₐ[k] E ⊗[k] D).comp μ).toLinearMap (δ x)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    rw [mul_add, hs, ht, map_add, ofConv_add, TensorProduct.map_add_left, LinearMap.add_apply,
      map_add]
  | tmul e d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hμ]
    generalize δ x = s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, tmul_add, hs, ht]
    | tmul a y => simp [entrywise_tmul]

/-- Conjugation of the entries of a matrix `t` read without the antipode:
`x₁ (x₂ ▷ t) = t x`. -/
theorem mul_entrywise_comul (M : Bialgebra.ModuleAlgebra k U D) (ρ : U →ₐ[k] E) {t : E ⊗[k] D}
    (ht : IsConjugated (actionHom M) (AlgHom.id k D) ρ t) (u : U) :
    LinearMap.mul' k (E ⊗[k] D) (TensorProduct.map
        ((Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] D).comp ρ).toLinearMap
        (entrywise E (actionHom M) t).ofConv (comul u)) = t * ρ u ⊗ₜ[k] 1 := by
  have e : Algebra.TensorProduct.map (AlgHom.id k E) (AlgHom.id k D) t = t :=
    congrArg (fun f : E ⊗[k] D →ₐ[k] E ⊗[k] D => f t) Algebra.TensorProduct.map_id
  have h : (unitOver D ρ).val * entrywise E (actionHom M) t = constHom t * (unitOver D ρ).val := by
    rw [ht, e, mul_assoc, Units.mul_inv_cancel_left]
  have h' := LinearMap.congr_fun (congrArg WithConv.ofConv h) u
  rw [constHom_mul_apply, LinearMap.convMul_apply] at h'
  exact h'

/-- **Equivariant matrices commute with the action through a quantum moment map.** -/
theorem commute_map_coact (M : Bialgebra.ModuleAlgebra k U D) (δ : Bialgebra.ComoduleAlgebra k U U')
    (μ : U' →ₐ[k] D)
    (hμ : ∀ x a, μ x * a = LinearMap.mul' k D
      (TensorProduct.map (M.act.toLinearMap.flip a) μ.toLinearMap (δ.coact x)))
    (ρ : U →ₐ[k] E) {t : E ⊗[k] D} (ht : IsConjugated (actionHom M) (AlgHom.id k D) ρ t) (x : U') :
    Commute (Algebra.TensorProduct.map ρ μ (δ.coact x)) t := by
  let p : U →ₐ[k] E ⊗[k] D := (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] D).comp ρ
  let q : U' →ₐ[k] E ⊗[k] D := (Algebra.TensorProduct.includeRight : D →ₐ[k] E ⊗[k] D).comp μ
  let s : U →ₗ[k] E ⊗[k] D := (entrywise E (actionHom M) t).ofConv
  have hpq : ∀ a y, p a * q y = ρ a ⊗ₜ[k] μ y := fun a y => by
    change (ρ a ⊗ₜ[k] (1 : D)) * ((1 : E) ⊗ₜ[k] μ y) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let G : U ⊗[k] (U ⊗[k] U') →ₗ[k] E ⊗[k] D := LinearMap.mul' k _ ∘ₗ
    TensorProduct.map p.toLinearMap (LinearMap.mul' k _ ∘ₗ TensorProduct.map s q.toLinearMap)
  have h₁ : ∀ z : U ⊗[k] U', G (δ.coact.toLinearMap.lTensor U z) =
      Algebra.TensorProduct.map ρ μ z * t := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, add_mul, hz, hw]
    | tmul a y =>
      refine (congrArg (p a * ·) (one_tmul_mul (E := E) M δ.coact μ hμ y t).symm).trans ?_
      rw [← mul_assoc, Algebra.TensorProduct.map_tmul, ← hpq]
      rfl
  have h₂ : ∀ z : U ⊗[k] U',
      G (TensorProduct.assoc k U U U' ((comul (R := k) (A := U)).rTensor U' z)) =
        t * Algebra.TensorProduct.map ρ μ z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, mul_add, hz, hw]
    | tmul a y =>
      have e : ∀ w : U ⊗[k] U, G (TensorProduct.assoc k U U U' (w ⊗ₜ[k] y)) =
          LinearMap.mul' k _ (TensorProduct.map p.toLinearMap s w) * q y := fun w => by
        induction w using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp only [map_add, add_tmul, add_mul, hz, hw]
        | tmul b c => simp [G, mul_assoc]
      rw [LinearMap.rTensor_tmul, e, mul_entrywise_comul M ρ ht, mul_assoc,
        Algebra.TensorProduct.map_tmul, ← hpq]
      rfl
  have h := LinearMap.congr_fun δ.coassoc x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply] at h
  exact (h₁ (δ.coact x)).symm.trans ((congrArg G h.symm).trans (h₂ (δ.coact x)))

end FurtherNotions.QuantumDModule

end
