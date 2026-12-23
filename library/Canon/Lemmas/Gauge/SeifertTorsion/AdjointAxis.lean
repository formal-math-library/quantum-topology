/-
The common axes of adjoint rotations of SU(2).
-/
import Canon.Lemmas.Gauge.Holonomy.AdjointTrace

/-!
# Axes of adjoint rotations

Two elements of `SU(2)` whose adjoint rotations have a common fixed vector other than zero
commute.

* `Gauge.commute_of_adjointMatrix_mulVec`: elements with a common fixed vector commute.
-/

open Matrix
open Matrix (specialUnitaryGroup)
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

open IsReidemeisterTorsion

/-- **Elements with a common fixed vector commute.** -/
theorem commute_of_adjointMatrix_mulVec {a b : specialUnitaryGroup (Fin 2) ℂ} {v : Fin 3 → ℝ}
    (hv : v ≠ 0) (ha : adjointMatrix a *ᵥ v = v) (hb : adjointMatrix b *ᵥ v = v) :
    Commute a b := by
  set Y := ∑ i, v i • suTwoFrame i with hYdef
  have hY : Y ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (suTwoFrame_mem_lieAlgebra i))
  have hcoord : ∀ i, traceForm 2 (suTwoFrame i) Y = v i := by
    intro i
    have h := fun j => suTwoFrame_orthonormal i j
    simp only [Y, map_sum, map_smul, smul_eq_mul, traceForm_apply, ← Complex.neg_re, h]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  have hfixed : ∀ c : specialUnitaryGroup (Fin 2) ℂ, adjointMatrix c *ᵥ v = v →
      (c : Matrix (Fin 2) (Fin 2) ℂ) * Y = Y * (c : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro c hc
    have hu := (Matrix.mem_specialUnitaryGroup_iff.1 c.2).1
    have hmem : (c : Matrix (Fin 2) (Fin 2) ℂ) * Y * star (c : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)) := by
      simp only [Y, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (conj_suTwoFrame_mem_span c i)
    have h : (c : Matrix (Fin 2) (Fin 2) ℂ) * Y * star (c : Matrix (Fin 2) (Fin 2) ℂ) = Y := by
      rw [← sum_traceForm_suTwoFrame_smul hmem, hYdef]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hYdef, traceForm_suTwoFrame_conj _ hY]
      simp only [hcoord]
      rw [show ∑ k, adjointMatrix (c : Matrix (Fin 2) (Fin 2) ℂ) i k * v k =
        (adjointMatrix (c : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) i from rfl, hc]
    calc (c : Matrix (Fin 2) (Fin 2) ℂ) * Y
        = (c : Matrix (Fin 2) (Fin 2) ℂ) * Y *
          (star (c : Matrix (Fin 2) (Fin 2) ℂ) * c) := by
          rw [Matrix.mem_unitaryGroup_iff'.1 hu, Matrix.mul_one]
      _ = Y * c := by rw [← Matrix.mul_assoc, h]
  set r := invSqrtTwo
  have hr : r ≠ 0 := by simp [r, invSqrtTwo]
  set y₀ : ℂ := (v 0 : ℂ) * Complex.I
  set y₁ : ℂ := (v 1 : ℂ) + (v 2 : ℂ) * Complex.I
  have hYform : Y = r • !![y₀, y₁; -star y₁, -y₀] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, Fin.sum_univ_three, suTwoFrame, y₀, y₁, r, Matrix.smul_apply] <;> ring
  have hy : y₀ ≠ 0 ∨ y₁ ≠ 0 := by
    by_contra! h
    refine hv (funext fun i => ?_)
    have h1 := congrArg Complex.re h.2
    have h2 := congrArg Complex.im h.2
    have h0 := congrArg Complex.im h.1
    simp [y₀, y₁] at h0 h1 h2
    fin_cases i
    exacts [h0, h1, h2]
  have hcom : ∀ c : specialUnitaryGroup (Fin 2) ℂ, adjointMatrix c *ᵥ v = v →
      ∃ s t : ℂ, (c : Matrix (Fin 2) (Fin 2) ℂ) = s • 1 + t • !![y₀, y₁; -star y₁, -y₀] := by
    intro c hc
    have h := hfixed c hc
    rw [hYform, Matrix.mul_smul, Matrix.smul_mul] at h
    replace h := smul_right_injective _ hr h
    generalize (c : Matrix (Fin 2) (Fin 2) ℂ) = C at h
    have e00 := congrFun (congrFun h 0) 0
    have e01 := congrFun (congrFun h 0) 1
    have e10 := congrFun (congrFun h 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10
    rcases hy with h0 | h1
    · refine ⟨(C 0 0 + C 1 1) / 2, (C 0 0 - C 1 1) / (2 * y₀), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
      · ring
      · linear_combination -e01
      · linear_combination e10
      · ring
    · refine ⟨C 0 0 - C 0 1 / y₁ * y₀, C 0 1 / y₁, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
      · linear_combination -e00
      · linear_combination -e01
  obtain ⟨s, t, hs⟩ := hcom a ha
  obtain ⟨s', t', hs'⟩ := hcom b hb
  refine Subtype.ext ?_
  show (a : Matrix (Fin 2) (Fin 2) ℂ) * b = b * a
  rw [hs, hs']
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]
  module

end Gauge
