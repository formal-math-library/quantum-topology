/-
Invariant pairings of representations of a Hopf algebra.
-/
import Canon.Hopf.FDRep.LeftDual

/-!
# Invariant pairings and duals

A pairing of two representations of a Hopf algebra is invariant exactly when the action of `a` on
the one is adjoint to the action of the antipode of `a` on the other.  So the two dual
representations of a finite-dimensional representation are the only actions on the dual space for
which the evaluations are morphisms.

## Main results

* `Hopf.isRepHom_lift_iff`: invariant pairings.
* `Hopf.FDRep.isRepHom_evaluation_iff`: the actions on the dual space.
-/

open TensorProduct Coalgebra HopfAlgebra

namespace Hopf

section Pairing

variable {R A V W : Type*} [CommRing R] [Ring A] [HopfAlgebra R A] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- A pairing of two representations is invariant exactly when every `a` acts on the one by the
adjoint of the action of its antipode on the other. -/
theorem isRepHom_lift_iff (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (B : V →ₗ[R] W →ₗ[R] R) :
    IsRepHom (tensorRep ρ σ) (trivialRep R A) (TensorProduct.lift B) ↔
      ∀ a v w, B (ρ a v) w = B v (σ (antipode R a) w) := by
  have h : IsRepHom (tensorRep ρ σ) (trivialRep R A) (TensorProduct.lift B) ↔
      ∀ a v w, ∑ i ∈ (ℛ R a).index, B (ρ ((ℛ R a).left i) v) (σ ((ℛ R a).right i) w) =
        counit (R := R) a * B v w := by
    refine forall_congr' fun a => ⟨fun h v w => ?_, fun h => TensorProduct.ext' fun v w => ?_⟩
    · have := LinearMap.congr_fun h (v ⊗ₜ w)
      simpa [tensorRep_eq_sum, LinearMap.sum_apply, trivialRep_apply] using this
    · simpa [tensorRep_eq_sum, LinearMap.sum_apply, trivialRep_apply] using h v w
  rw [h]
  refine ⟨fun h a v w => ?_, fun h a v w => ?_⟩
  · let T : A ⊗[R] (A ⊗[R] A) →ₗ[R] R := TensorProduct.lift B ∘ₗ TensorProduct.map
      (ρ.toLinearMap.flip v)
      (σ.toLinearMap.flip w ∘ₗ LinearMap.mul' R A ∘ₗ (antipode R).lTensor A)
    have hT : ∀ x y z, T (x ⊗ₜ (y ⊗ₜ z)) = B (ρ x v) (σ y (σ (antipode R z) w)) := fun x y z => by
      simp [T]
    have e := congrArg T (sum_tmul_tmul_eq (ℛ R a) (fun i => ℛ R _) fun i => ℛ R _)
    have e₁ := congrArg (fun x => B v (σ (antipode R x) w)) (sum_counit_smul (ℛ R a))
    have e₂ : ∀ x, ∑ j ∈ (ℛ R x).index, σ ((ℛ R x).left j) (σ (antipode R ((ℛ R x).right j)) w) =
        counit (R := R) x • w := fun x => by
      simpa [LinearMap.sum_apply] using congrArg (fun x => σ x w) (sum_mul_antipode_eq_smul (ℛ R x))
    have e₃ : ∑ i ∈ (ℛ R a).index, counit (R := R) ((ℛ R a).right i) • (ℛ R a).left i = a := by
      simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
        congrArg (TensorProduct.rid R A) (sum_tmul_counit_eq (ℛ R a))
    have e₄ := congrArg (fun x => B (ρ x v) w) e₃
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at e₁ e₄
    simp only [map_sum, hT, h] at e
    rw [← e₁, e, ← e₄]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_sum, e₂, map_smul, smul_eq_mul]
  · have e := congrArg (fun x => B v (σ x w)) (sum_antipode_mul_eq_smul (ℛ R a))
    simp only [map_sum, map_mul, map_smul, map_one, LinearMap.sum_apply, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul] at e
    rw [← e]
    exact Finset.sum_congr rfl fun i _ => h _ _ _

end Pairing

namespace FDRep

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]
  [Fact (Function.Bijective (antipode k (A := A)))]

/-- **The two dual representations.**  The evaluation `φ ⊗ m ↦ φ m` on `M* ⊗ M` is a morphism to the
unit for one action on the dual space alone, that of the dual `M*`, where `a` acts as the transpose
of `S a`.  The evaluation `m ⊗ φ ↦ φ m` on `M ⊗ M°` is one for one action alone, that of the dual
`M°`, where `S a` acts as the transpose of `a`. -/
theorem isRepHom_evaluation_iff (M : FDRep k A) :
    (∀ σ : A →ₐ[k] Module.End k (Module.Dual k M.V),
      (IsRepHom (tensorRep σ M.ρ) (trivialRep k A) (TensorProduct.lift LinearMap.id) ↔
        σ = (rigidCategory.rightDual M).rightDual.ρ) ∧
      (IsRepHom (tensorRep M.ρ σ) (trivialRep k A) (TensorProduct.lift LinearMap.id.flip) ↔
        σ = (rigidCategory.leftDual M).leftDual.ρ)) ∧
    ∀ (a : A) (φ : Module.Dual k M.V),
      (rigidCategory.rightDual M).rightDual.ρ a φ = φ ∘ₗ M.ρ (antipode k a) ∧
        (rigidCategory.leftDual M).leftDual.ρ (antipode k a) φ = φ ∘ₗ M.ρ a := by
  have h : ∀ (a : A) (φ : Module.Dual k M.V),
      (rigidCategory.leftDual M).leftDual.ρ (antipode k a) φ = φ ∘ₗ M.ρ a := fun a φ =>
    congrArg (fun x => φ ∘ₗ M.ρ x) (antipodeEquiv.symm_apply_apply a)
  refine ⟨fun σ => ⟨(isRepHom_lift_iff _ _ _).trans ⟨fun e => ?_, ?_⟩,
    (isRepHom_lift_iff _ _ _).trans ⟨fun e => ?_, ?_⟩⟩, fun a φ => ⟨rfl, h a φ⟩⟩
  · exact AlgHom.ext fun a => LinearMap.ext fun φ => LinearMap.ext fun m => e a φ m
  · rintro rfl a φ m
    rfl
  · refine AlgHom.ext fun a => LinearMap.ext fun φ => LinearMap.ext fun m => ?_
    obtain ⟨b, rfl⟩ := (Fact.out : Function.Bijective (antipode k (A := A))).2 a
    exact (e b m φ).symm.trans (LinearMap.congr_fun (h b φ) m).symm
  · rintro rfl a m φ
    exact (LinearMap.congr_fun (h a φ) m).symm

end FDRep

end Hopf
