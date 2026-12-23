/-
From the matrix model of the orthosymplectic Lie superalgebras to every metrized copy.
-/
import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.SupertraceForm
import Canon.Lemmas.LieSuper.Ladder.Schur
import Canon.Lemmas.LieSuper.Ladder.Transport

/-!
# Vogel parameters of `osp(m|2n)`: from the matrix model to every metrized copy

The Lie superalgebra `osp(m|2n)` has a model: the matrices that preserve the standard form in
the graded sense, with the supertrace form.  A simple Lie superalgebra `g` that is `osp(m|2n)`,
metrized by any form `B`, is isomorphic to the model, and by Schur's lemma the supertrace form
of the model corresponds to a non-zero multiple of `B`.  So Vogel parameters of the model for
the supertrace form give Vogel parameters of `g` for `B`, up to a common factor.

## Main results

* `LieSuperalgebraB.IsOsp.exists_hasVogelParameters_of_model`: if the supertrace form of the
  model has zero kernel and the model has the Vogel parameters `-1`, `2`, `(m - 2 n - 4) / 2`,
  then a simple `osp(m|2n)` metrized by `B` has the Vogel parameters `-2 s`, `4 s`,
  `(m - 2 n - 4) s` for some scalar `s`.
-/

namespace LieSuperalgebraB

open Matrix

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **From the model of `osp(m|2n)` to every metrized copy.**  Suppose that the supertrace form
on the matrices that preserve the standard form of `osp(m|2n)` has zero kernel, and that this
Lie superalgebra of matrices, when it is simple and metrized by its supertrace form, has the
Vogel parameters `-1`, `2` and `(m - 2 n - 4) / 2`.  Then every simple Lie superalgebra that is
`osp(m|2n)`, metrized by a form `B`, has the Vogel parameters `-2 s`, `4 s` and
`(m - 2 n - 4) s` for some scalar `s`: the form `B` corresponds to a non-zero multiple of the
supertrace form. -/
theorem IsOsp.exists_hasVogelParameters_of_model [IsAlgClosed K] [CharZero K]
    [FiniteDimensional K L] {m n : ℕ}
    (hsep : ∀ X : ospSubmodule K m n,
      (∀ Y, supertraceFormOn (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule K m n) X Y = 0) →
        X = 0)
    (hmodel :
      (ofSubmodule (parityPart (R := K) (blockParity (Fin m) (Fin n ⊕ Fin n)))
        (ospSubmodule K m n) (ospSubmodule_closed K m n) (ospSubmodule_graded K m n)).IsSimple →
      (ofSubmodule (parityPart (R := K) (blockParity (Fin m) (Fin n ⊕ Fin n)))
        (ospSubmodule K m n) (ospSubmodule_closed K m n) (ospSubmodule_graded K m n)).IsMetrized
          (supertraceFormOn (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule K m n)) →
      (ofSubmodule (parityPart (R := K) (blockParity (Fin m) (Fin n ⊕ Fin n)))
        (ospSubmodule K m n) (ospSubmodule_closed K m n)
          (ospSubmodule_graded K m n)).HasVogelParameters
            (supertraceFormOn (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule K m n))
            (-1) 2 (((m : K) - 2 * n - 4) / 2))
    (hg : g.IsOsp m (2 * n)) (hs : g.IsSimple) (h : g.IsMetrized B) :
    ∃ s : K, g.HasVogelParameters B (-2 * s) (4 * s) (((m : K) - 2 * n - 4) * s) := by
  set M := ofSubmodule (parityPart (R := K) (blockParity (Fin m) (Fin n ⊕ Fin n)))
    (ospSubmodule K m n) (ospSubmodule_closed K m n) (ospSubmodule_graded K m n)
  set B₀ := supertraceFormOn (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule K m n)
  -- the model is isomorphic to `g`
  obtain ⟨e, hp, hb⟩ : M.IsIsomorphic g :=
    (ofSubmodule_isSubquotientOf _ _ _ _).isIsomorphic ((isOsp_two_mul_iff g m n).1 hg)
  have hp' := symm_mem_part_of_linearEquiv e hp
  have hb' := symm_bracket_of_linearEquiv e hb
  have hMs : M.IsSimple := hs.of_isIsomorphic ⟨e.symm, hp', hb'⟩
  -- the form of `g` on the model
  set B' : LinearMap.BilinForm K (ospSubmodule K m n) :=
    B.comp (e : ospSubmodule K m n →ₗ[K] L) (e : ospSubmodule K m n →ₗ[K] L)
  have hM' : M.IsMetrized B' := by
    have := h.of_linearEquiv e.symm hp' hb'
    rwa [LinearEquiv.symm_symm] at this
  -- Schur's lemma: the supertrace form is a non-zero multiple of it
  obtain ⟨c, hc⟩ : ∃ c : K, B₀ = c • B' := hM'.exists_eq_smul_of_isSimple hMs
    (ofSubmodule_isEvenForm_supertraceFormOn _ _ _ _)
    (ofSubmodule_isInvariantForm_supertraceFormOn _ _ _ _)
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨x, y, hxy⟩ := hMs.1
    refine hxy ?_
    have hx : x = 0 := hsep x fun Y => by
      rw [hc, zero_smul, LinearMap.zero_apply, LinearMap.zero_apply]
    rw [hx, map_zero, LinearMap.zero_apply]
  have hM₀ : M.IsMetrized B₀ := by
    rw [hc]
    exact hM'.smul hc0
  have hv := (hmodel hMs hM₀).smul hM₀ (inv_ne_zero hc0)
  have hform : c⁻¹ • B₀ = B' := by
    rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  rw [hform] at hv
  refine ⟨c / 2, ?_⟩
  have e1 : -2 * (c / 2) = -1 / c⁻¹ := by field_simp
  have e2 : 4 * (c / 2) = 2 / c⁻¹ := by field_simp; ring
  have e3 : ((m : K) - 2 * n - 4) * (c / 2) = ((m : K) - 2 * n - 4) / 2 / c⁻¹ := by field_simp
  rw [e1, e2, e3]
  exact hv.of_linearEquiv e hp hb

end LieSuperalgebraB
