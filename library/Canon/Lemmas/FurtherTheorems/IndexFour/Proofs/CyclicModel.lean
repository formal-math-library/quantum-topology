import Canon.Lemmas.FurtherTheorems.IndexFour.Pair
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Entries
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Existence

/-!
# The subfactors of index four of an automorphism

Every root of unity is the obstruction of an automorphism `θ` of a hyperfinite factor `P` of type
II₁, and the matrices `x ⊕ θ x` form a subfactor of index four of the `2 × 2` matrices over `P`.

## Main results

* `FurtherTheorems.IndexFour.exists_isCyclicPair_of_pow_eq_one`
-/

open MatrixAmplification

namespace FurtherTheorems.IndexFour

/-- **Existence.** For `n ≥ 1` every `n`-th root of unity is the obstruction of an automorphism `θ`
of outer period `n` of a hyperfinite factor of type II₁ for which there is a subfactor `{x ⊕ θ x}`
of index four of a hyperfinite factor. -/
theorem exists_isCyclicPair_of_pow_eq_one {n : ℕ} (hn : 0 < n) {γ : ℂ} (hγ : γ ^ n = 1) :
    ∃ (H K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P : VonNeumannAlgebra H) (θ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
      (u : P.toStarSubalgebra) (N M : VonNeumannAlgebra K), P.IsIIOneFactor ∧ P.IsHyperfiniteB ∧
        IsTwist θ n u γ ∧ N ≤ M ∧ N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
        VonNeumannAlgebra.jonesIndex N M = 4 ∧ IsCyclicPair θ N M := by
  obtain ⟨H, _, _, _, P, θ, u, U, hP, hP', h, hU⟩ := exists_isTwist hn hγ
  have hv := isIsometryFamily_summand (Fin 2) H
  have hv' := isIsometryFamily_twist hv hU.star_mul_self hU.mul_star_self fun i => (i : ℕ)
  have hle := diagonal_le_matrices_twist hv hU.star_mul_self hU.mul_star_self
    (fun x hx => hU.mul_mul_star_mem hx) fun i => (i : ℕ)
  refine ⟨H, PiLp 2 fun _ : Fin 2 => H, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, P, θ, u, diagonal (summand (Fin 2) H) P,
    matrices (twist (summand (Fin 2) H) U fun i => (i : ℕ)) P, hP, hP', h, hle,
    isIIOneFactor_diagonal hv hP, isIIOneFactor_matrices hv' hP, isHyperfinite_matrices hv' hP',
    ?_, ?_⟩
  · rw [jonesIndex_diagonal_matrices_twist hv hU.star_mul_self hU.mul_star_self
      (fun x hx => hU.mul_mul_star_mem hx) (fun x hx => hU.star_mul_mul_mem hx) _ hP.2.2,
      Fintype.card_fin]
    norm_num
  · obtain ⟨Ψ, hΨ⟩ := exists_matrices_starAlgEquiv hv' P
    have key : ∀ a : P.toStarSubalgebra,
        Ψ ⟨diag (summand (Fin 2) H) a, hle ((mem_diagonal_iff hv).2 ⟨a, a.2, rfl⟩)⟩ =
          Matrix.diagonal ![a, θ a] := fun a => by
      refine Matrix.ext fun i j => Subtype.ext ?_
      rw [hΨ, entry_twist, entry_diag hv]
      fin_cases i <;> fin_cases j <;> simp [hU.coe_apply]
    refine ⟨Ψ, fun x => ?_⟩
    rw [mem_diagonal_iff hv]
    constructor
    · rintro ⟨a, ha, hx⟩
      exact ⟨⟨a, ha⟩, by rw [← key]; exact congrArg Ψ (Subtype.ext hx)⟩
    · rintro ⟨a, ha⟩
      rw [← key] at ha
      exact ⟨a, a.2, congrArg Subtype.val (Ψ.injective ha)⟩

end FurtherTheorems.IndexFour
