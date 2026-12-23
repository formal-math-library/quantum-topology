/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Spinors of a plane with trivial action

A real plane identified with `ℂ` on which a group acts trivially has spinors `ℂ²`, the vector of
coordinate `z` acting by the matrix with rows `(0, conj z)` and `(z, 0)`.

## Main definitions

* `KTheory.planeSpinors`: these spinors.
* `KTheory.zeroSpinors`: the spinors of the zero space.
-/

noncomputable section

open Matrix Filter

namespace KTheory

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V]

/-- The Clifford matrix of a complex number. -/
def planeClifford : ℂ →ₗ[ℝ] Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ where
  toFun z := !![0, starRingEnd ℂ z; z, 0]
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' c z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

/-- The spinors of a plane, given by `e` with `ℂ`, that the group fixes pointwise. -/
def planeSpinors (e : V ≃L[ℝ] ℂ) (hG : ∀ (g : G) (v : V), g • v = v) {q : V → ℝ}
    (hq : ∀ v, q v = Complex.normSq (e v)) : SpinorModule G V q where
  m := 1
  finiteDimensional := e.symm.toLinearEquiv.finiteDimensional
  finrank_eq := by rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  rep := 1
  continuous_rep := continuous_const
  rep_mem_unitary _ := Submonoid.one_mem _
  even := ![true, false]
  rep_even g i j h := by
    rw [MonoidHom.one_apply, Matrix.one_apply_ne fun hij => h (congrArg _ hij)]
  clifford := planeClifford ∘ₗ e.toLinearEquiv.toLinearMap
  continuous_clifford := continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [planeClifford] <;> fun_prop
  clifford_odd v i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [planeClifford]
  clifford_conjTranspose v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planeClifford]
  clifford_mul_self v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [planeClifford, hq, Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self,
        mul_comm]
  rep_clifford g v := by rw [hG, MonoidHom.one_apply, one_mul, mul_one]
  continuous_form := by
    rw [funext hq]
    exact Complex.continuous_normSq.comp e.continuous
  tendsto_form := by
    have h : Tendsto (fun z : ℂ => ‖z‖ ^ 2) (cocompact ℂ) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop
    rw [funext hq, funext fun v => Complex.normSq_eq_norm_sq (e v)]
    exact h.comp e.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  form_pos v hv := by
    rw [hq]
    exact Complex.normSq_pos.2 fun h => hv (e.map_eq_zero_iff.1 h)

/-- The spinors of the zero space: `ℂ`, even. -/
def zeroSpinors [Subsingleton V] {q : V → ℝ} (hq : ∀ v, q v = 0) : SpinorModule G V q where
  m := 0
  finiteDimensional := inferInstance
  finrank_eq := by rw [mul_zero]; exact Module.finrank_zero_of_subsingleton
  rep := 1
  continuous_rep := continuous_const
  rep_mem_unitary _ := Submonoid.one_mem _
  even _ := true
  rep_even _ _ _ h := absurd rfl h
  clifford := 0
  continuous_clifford := continuous_const
  clifford_odd _ _ _ _ := rfl
  clifford_conjTranspose _ := Matrix.conjTranspose_zero
  clifford_mul_self v := by simp [hq]
  rep_clifford _ _ := by simp
  continuous_form := continuous_of_discreteTopology
  tendsto_form := by
    rw [cocompact_eq_bot]
    exact tendsto_bot
  form_pos v hv := absurd (Subsingleton.elim v 0) hv

end KTheory

end
