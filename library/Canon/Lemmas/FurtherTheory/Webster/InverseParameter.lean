import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid

/-!
# The coproduct of the quantum group for the inverse parameter

On a module of the quantum group for `q` the operators `K_i⁻¹`, `E_i K_i⁻¹` and `K_i F_i` act as
`K_i`, `E_i` and `F_i` for `q⁻¹`. On a tensor product they act by the coproduct with
`Δ E_i = E_i ⊗ 1 + K_i ⊗ E_i` and `Δ F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, the opposite of that with
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` and `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`.

## Main results

* `FurtherTheory.WebsterCompletion.coproduct_inverse`
-/

universe u

open CategoryTheory MonoidalCategory QuantumGroup

open scoped TensorProduct

namespace FurtherTheory.WebsterCompletion

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-- **The coproduct for the inverse parameter.** -/
theorem coproduct_inverse (X Y : LusztigRep G k q) (i : I) (v : X.V) (w : Y.V) :
    let a := G.latticeDatum.root i
    let K := fun (Z : LusztigRep G k q) b => Z.ρ (RestrictedUq.K G.latticeDatum k q b)
    let E := fun Z : LusztigRep G k q => Z.ρ (RestrictedUq.E G.latticeDatum k q i 1) ∘ₗ K Z (-a)
    let F := fun Z : LusztigRep G k q => K Z a ∘ₗ Z.ρ (RestrictedUq.F G.latticeDatum k q i 1)
    (∀ x, v ∈ X.weight x → K X (-a) v = ((q⁻¹ ^ a x : kˣ) : k) • v) ∧
      E (X ⊗ Y) (v ⊗ₜ[k] w) = E X v ⊗ₜ[k] w + K X (-a) v ⊗ₜ[k] E Y w ∧
      F (X ⊗ Y) (v ⊗ₜ[k] w) = F X v ⊗ₜ[k] K Y a w + v ⊗ₜ[k] F Y w := by
  intro a K E F
  have hK : ∀ b v w, K (X ⊗ Y) b (v ⊗ₜ[k] w) = K X b v ⊗ₜ[k] K Y b w := fun b v w =>
    LinearMap.congr_fun (RestrictedUq.tensorRep_K G.isFiniteType X.ρ Y.ρ b) (v ⊗ₜ[k] w)
  have hinv : ∀ (Z : LusztigRep G k q) v, K Z a (K Z (-a) v) = v := fun Z v => by
    have h := LinearMap.congr_fun (map_mul Z.ρ (RestrictedUq.K G.latticeDatum k q a)
      (RestrictedUq.K G.latticeDatum k q (-a))) v
    rw [RestrictedUq.K_mul_K, add_neg_cancel, RestrictedUq.K_zero, map_one] at h
    exact h.symm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · refine (X.K_apply _ x v hx).trans ?_
    rw [inv_zpow', AddMonoidHom.neg_apply]
  · refine (congrArg ((X ⊗ Y).ρ (RestrictedUq.E G.latticeDatum k q i 1)) (hK (-a) v w)).trans ?_
    refine (LusztigRep.tensor_E_one_apply_tmul X Y i _ _).trans ((add_comm _ _).trans ?_)
    exact congrArg (fun z => E X v ⊗ₜ[k] z + K X (-a) v ⊗ₜ[k] E Y w) (hinv Y w)
  · refine (congrArg (K (X ⊗ Y) a) (LusztigRep.tensor_F_one_apply_tmul X Y i v w)).trans ?_
    refine (map_add _ _ _).trans ((congrArg₂ (· + ·) (hK _ _ _) (hK _ _ _)).trans
      ((add_comm _ _).trans ?_))
    exact congrArg (fun z => F X v ⊗ₜ[k] K Y a w + z ⊗ₜ[k] F Y w) (hinv X v)

end FurtherTheory.WebsterCompletion
