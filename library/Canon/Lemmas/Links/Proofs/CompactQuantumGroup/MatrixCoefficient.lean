import Canon.Lemmas.QuantumGroup.Corep.Coefficient

/-!
# Matrix coefficients as a relation and as a function

A multiplier `v` of `K(H) ⊗ A` and two vectors `ξ`, `η` of the Hilbert space `H` have a matrix
coefficient `⟪ξ, v η⟫` in `A`. `CompactMatrixQuantumGroup.IsMatrixCoefficient` is the relation that
an element of `A` is the coefficient. `QuantumCorep.coeff` is a function of `ξ` and `η`, computed
with a vector `e`. Its value is the coefficient when `e` is a unit vector, and in general `‖e‖ ^ 6`
times the coefficient.

## Main results

* `Published.Links.MatrixCoefficient.isMatrixCoefficient_iff`: for a unit vector `e` the value of
  the function is the only element with the relation.
* `Published.Links.MatrixCoefficient.coeff_eq_smul`: the value for any vector `e`.
* `Published.Links.MatrixCoefficient.existsUnique_isMatrixCoefficient`: the coefficient exists on
  every Hilbert space.
-/

open CompactMatrixQuantumGroup CStarMinTensor InnerProductSpace MultiplierAlgebra QuantumCorep

universe u

namespace Published.Links.MatrixCoefficient

variable {A H : Type u} [CStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- **Matrix coefficients.** For a unit vector `e` of `H` the element `c` of `A` is the matrix
coefficient of `v` at `ξ` and `η` in the sense of `CompactMatrixQuantumGroup.IsMatrixCoefficient`
exactly when it is the value of `QuantumCorep.coeff` there. -/
theorem isMatrixCoefficient_iff {e : H} (he : ‖e‖ = 1) (v : 𝓜(ℂ, compactTensor H A)) (ξ η : H)
    (c : A) : IsMatrixCoefficient v ξ η c ↔ c = coeff e v ξ η :=
  ⟨eq_coeff_of_isMatrixCoefficient he, fun h => h ▸ isMatrixCoefficient_coeff he ξ η⟩

/-- For any vector `e` of `H`, a unit vector or not, the value of `QuantumCorep.coeff` is `‖e‖ ^ 6`
times the matrix coefficient in the sense of `CompactMatrixQuantumGroup.IsMatrixCoefficient`. -/
theorem coeff_eq_smul {v : 𝓜(ℂ, compactTensor H A)} {ξ η : H} {c : A}
    (h : IsMatrixCoefficient v ξ η c) (e : H) : coeff e v ξ η = (‖e‖ : ℂ) ^ 6 • c := by
  have h' := congrArg (fun Z : compactTensor H A => (Z : CStarMinTensor (H →L[ℂ] H) A)) (h.1 e)
  simp only [NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul] at h'
  rw [coeff_apply, entry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    h', tmul_mul_tmul, vectorSlice_tmul]
  simp only [ContinuousLinearMap.mul_def, inner_smul_right, StarAlgHom.coe_id, id_eq, mul_one,
    ContinuousLinearMap.comp_apply, rankOne_apply, map_smul, inner_self_eq_norm_sq_to_K]
  congr 1
  simp only [Complex.coe_algebraMap]
  ring

/-- There is exactly one matrix coefficient in the sense of
`CompactMatrixQuantumGroup.IsMatrixCoefficient` at any two vectors, even if there is no unit vector
`e` because the Hilbert space is zero. -/
theorem existsUnique_isMatrixCoefficient (v : 𝓜(ℂ, compactTensor H A)) (ξ η : H) :
    ∃! c : A, IsMatrixCoefficient v ξ η c := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have h (x y : H) (a : A) : rankOneTmul x y a = 0 := Subtype.ext <| by
      rw [coe_rankOneTmul, Subsingleton.elim x 0]
      simp [tmul]
    exact ⟨0, ⟨fun e => by rw [h e ξ, h e e, zero_mul], fun _ => rfl⟩,
      fun c hc => hc.2 (Subsingleton.elim ξ 0)⟩
  · obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    exact ⟨coeff e v ξ η, isMatrixCoefficient_coeff he ξ η,
      fun c hc => eq_coeff_of_isMatrixCoefficient he hc⟩

end Published.Links.MatrixCoefficient
