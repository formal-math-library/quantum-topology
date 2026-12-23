/-
Vogel's parameters of `sl(2)` with its trace form.
-/
import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.Ladder.SpecialLinear
import Canon.Lemmas.LieSuper.SpecialLinear
import Canon.Lemmas.LieSuper.SupertraceForm

/-!
# Vogel's parameters of `sl(2)`

The Lie algebra `sl(2)`, as the Lie superalgebra `sl(2|0)` of matrices of supertrace zero, is simple
and metrized by the trace form, for which its Vogel parameters are `-2`, `2` and `2`.

* `Published3.Jacobi.exists_isSl_two_hasVogelParameters`: there is such a Lie superalgebra.
-/

noncomputable section

namespace Published3.Jacobi

open LieSuper LieSuper.GlTensor LieSuperalgebraB Matrix

variable (K : Type*) [Field K] [CharZero K]

/-- A simple metrized Lie superalgebra `sl(2)` with the Vogel parameters `-2`, `2`, `2`. -/
theorem exists_isSl_two_hasVogelParameters :
    ∃ (L : Submodule K (Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) K)) (g : LieSuperalgebraB K L)
      (B : LinearMap.BilinForm K L), g.IsSl 2 0 ∧ g.IsSimple ∧ g.IsMetrized B ∧
        g.HasVogelParameters B (-2) 2 2 := by
  let p := blockParity (Fin 2) (Fin 0)
  let g := ofSubmodule (parityPart (R := K) p) (kerStr K p) (ker_supertrace_closed p)
    (ker_supertrace_graded p)
  have htr : ∀ X : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) K, supertrace p X = Matrix.trace X := by
    intro X
    simp [Matrix.supertrace_apply, Matrix.trace, p, blockParity]
  have h1 : supertrace (R := K) p 1 = 2 := by
    rw [htr, Matrix.trace_one]
    rfl
  have hsym : ∀ X Y : kerStr K p, supertraceFormOn p (kerStr K p) X Y =
      supertraceFormOn p (kerStr K p) Y X := fun X Y => by
    rw [supertraceFormOn_apply, supertraceFormOn_apply, htr, htr, Matrix.trace_mul_comm]
  have hl : ∀ X : kerStr K p, (∀ Y, supertraceFormOn p (kerStr K p) X Y = 0) → X = 0 := by
    intro X hX
    refine Subtype.ext (Matrix.ext_iff_trace_mul_right.2 fun N => ?_)
    have h2 := hX ⟨N - (Matrix.trace N / 2) • 1, LinearMap.mem_ker.2 (by
      rw [map_sub, map_smul, h1, htr, smul_eq_mul, div_mul_cancel₀ _ two_ne_zero, sub_self])⟩
    have hX0 : Matrix.trace (X : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) K) = 0 :=
      (htr _).symm.trans (LinearMap.mem_ker.1 X.2)
    rw [supertraceFormOn_apply, htr, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, hX0, smul_zero, sub_zero] at h2
    rw [h2, Submodule.coe_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hB : g.IsMetrized (supertraceFormOn p (kerStr K p)) :=
    ⟨⟨hl, fun Y hY => hl Y fun X => (hsym Y X).trans (hY X)⟩,
      ofSubmodule_isEvenForm_supertraceFormOn p _ _ _,
      ofSubmodule_isSupersymmetricForm_supertraceFormOn p _ _ _,
      ofSubmodule_isInvariantForm_supertraceFormOn p _ _ _⟩
  refine ⟨_, g, _, ofSubmodule_isSubquotientOf _ _ _ _,
    ofSubmodule_ker_supertrace_isSimple 2 0 (by decide) (by decide), hB, ?_⟩
  have hθ : supertrace p ((2 : K)⁻¹ • (1 : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) K)) = 1 := by
    rw [map_smul, h1, smul_eq_mul, inv_mul_cancel₀ two_ne_zero]
  have hv := hasVogelParameters_of_kerStr (φ := LinearMap.id) (hθ := hθ) (s := 1) hB
    Function.surjective_id (fun _ _ hx => hx) (fun _ _ _ hz => Subtype.ext hz)
    (Submodule.smul_mem _ _ (one_mem_parityPart _)) (Subtype.ext (by
      rw [LinearMap.id_apply, coe_toKer, h1, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
        sub_self]
      rfl)) (fun _ _ => (one_mul _).symm)
  rwa [h1, mul_one, mul_one] at hv

end Published3.Jacobi

end
