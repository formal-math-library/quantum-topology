import Canon.Lemmas.FoundationalLemmas.Hopkins.OrbitSpace

/-!
# The map `headMap` and composition with it
-/

universe u

open CoordinateFree FoundationalLemmas.Hopkins WithLp

noncomputable section

namespace AdditionalLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {n : ℕ}

/-- The isometry `1 ⊕ t : Uⁿ⁺¹ → U²`. -/
def headMap (t : (PiLp 2 fun _ : Fin n => U) →ₗᵢ[ℝ] U) :
    (PiLp 2 fun _ : Fin (n + 1) => U) →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 2 => U where
  toFun z := toLp 2 ![z 0, t (toLp 2 fun i => z i.succ)]
  map_add' x y := PiLp.ext fun i => by
    fin_cases i
    · rfl
    · exact t.map_add (toLp 2 fun i => x i.succ) (toLp 2 fun i => y i.succ)
  map_smul' c x := PiLp.ext fun i => by
    fin_cases i
    · rfl
    · exact t.map_smul c (toLp 2 fun i => x i.succ)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_succ]
    refine congrArg (‖x 0‖ ^ 2 + ·) ?_
    exact (congrArg (· ^ 2) (t.norm_map _)).trans (PiLp.norm_sq_eq_of_L2 _ _)

/-- Every isometry `Uⁿ⁺¹ → U` factors through `1 ⊕ τ : Uⁿ⁺¹ ≅ U²`, for an isometry `τ : Uⁿ ≅ U`. -/
theorem exists_comp_headMap (τ : (PiLp 2 fun _ : Fin n => U) ≃ₗᵢ[ℝ] U)
    (g : (PiLp 2 fun _ : Fin (n + 1) => U) →ₗᵢ[ℝ] U) :
    ∃ g₂ : (PiLp 2 fun _ : Fin 2 => U) →ₗᵢ[ℝ] U, g₂.comp (headMap τ.toLinearIsometry) = g := by
  let e := LinearIsometryEquiv.ofSurjective (headMap τ.toLinearIsometry) fun y => by
    refine ⟨toLp 2 (Fin.cons (y 0) (τ.symm (y 1)).ofLp), PiLp.ext fun i => ?_⟩
    fin_cases i
    · rfl
    · exact τ.apply_symm_apply (y 1)
  exact ⟨g.comp e.symm.toLinearIsometry, LinearIsometry.ext fun x =>
    congrArg g (e.symm_apply_apply x)⟩

end AdditionalLemmas
