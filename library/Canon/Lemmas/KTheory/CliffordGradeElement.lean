/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Algebra.Superalgebra.CentralSimple
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct

/-!
# The grade involution as an element of a Clifford algebra

An element `ω` of the complexified Clifford algebra of a real quadratic form implements the grade
involution if `ω ^ 2 = 1` and `ω` anticommutes with the vectors.

## Main results

* `KTheory.AlgebraTwist.eq_or_eq_neg_of_mul`: such an element is unique up to sign.
* `KTheory.AlgebraTwist.map_reflection_eq_neg`: a reflection changes its sign.
-/

noncomputable section

open CliffordAlgebra TensorProduct

namespace KTheory.AlgebraTwist

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}

/-- An element that intertwines two homomorphisms on the vectors intertwines them. -/
theorem mul_eq_mul_of_vector {B : Type*} [Ring B] [Algebra ℂ B]
    {f g : CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ] B} {u : B}
    (h : ∀ v, f (ι _ (1 ⊗ₜ v)) * u = u * g (ι _ (1 ⊗ₜ v))) (x : CliffordAlgebra (Q.baseChange ℂ)) :
    f x * u = u * g x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | ι x =>
    have h' : (LinearMap.mulRight ℂ u).comp (f.toLinearMap.comp (ι _)) =
        (LinearMap.mulLeft ℂ u).comp (g.toLinearMap.comp (ι _)) := by
      ext v
      exact h v
    exact LinearMap.congr_fun h' x
  | mul a b ha hb => rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, map_add, add_mul, mul_add, ha, hb]

theorem ne_neg_of_mul_self {ω : CliffordAlgebra (Q.baseChange ℂ)} (h : ω * ω = 1) : ω ≠ -ω := by
  intro h'
  have h0 : (2 : ℂ) • ω = 0 := by rw [two_smul, ← add_eq_zero_iff_eq_neg.2 h']
  rw [(smul_eq_zero.1 h0).resolve_left two_ne_zero, mul_zero] at h
  exact zero_ne_one h

/-- An element that implements the grade involution is even. -/
theorem involute_eq_self {ω : CliffordAlgebra (Q.baseChange ℂ)} (h₁ : ω * ω = 1)
    (h : ∀ v, ω * ι _ (1 ⊗ₜ v) = -(ι _ (1 ⊗ₜ v) * ω)) : involute ω = ω := by
  have hω : involute ω * ω = ω * ω :=
    mul_eq_mul_of_vector (f := involute) (g := .id ℂ _) (fun v => by simp [h]) ω
  simpa [mul_assoc, h₁] using congrArg (· * ω) hω

/-- An element that implements the grade involution is unique up to sign. -/
theorem eq_or_eq_neg_of_mul (hQ : BrauerWall.IsCentralSimple (evenOdd (Q.baseChange ℂ)))
    {ω ω' : CliffordAlgebra (Q.baseChange ℂ)} (h₁ : ω * ω = 1) (h₁' : ω' * ω' = 1)
    (h : ∀ v, ω * ι _ (1 ⊗ₜ v) = -(ι _ (1 ⊗ₜ v) * ω))
    (h' : ∀ v, ω' * ι _ (1 ⊗ₜ v) = -(ι _ (1 ⊗ₜ v) * ω')) : ω' = ω ∨ ω' = -ω := by
  have hc (x : CliffordAlgebra (Q.baseChange ℂ)) : x * (ω' * ω) = ω' * ω * x :=
    mul_eq_mul_of_vector (f := .id ℂ _) (g := .id ℂ _) (fun v => by
      rw [AlgHom.id_apply, mul_assoc, h, mul_neg, ← mul_assoc, ← mul_assoc, h', neg_mul, neg_neg]) x
  have he : ω' * ω ∈ evenOdd (Q.baseChange ℂ) 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
      ((evenOdd_isCompl (Q.baseChange ℂ)).sup_eq_top ▸ Submodule.mem_top (x := ω' * ω))
    have hi : involute (ω' * ω) = ω' * ω := by
      rw [map_mul, involute_eq_self h₁ h, involute_eq_self h₁' h']
    rw [← hab, map_add, involute_eq_of_mem_even ha, involute_eq_of_mem_odd hb] at hi
    have hb0 : b = 0 := by
      have : (2 : ℂ) • b = 0 := by
        rw [two_smul]
        exact neg_eq_iff_add_eq_zero.1 (add_left_cancel hi)
      simpa using this
    rwa [← hab, hb0, add_zero]
  obtain ⟨r, hr⟩ := hQ.2.2.2 0 _ he fun j a _ => by simp [hc]
  obtain rfl : r • ω = ω' := by rw [Algebra.smul_def, hr, mul_assoc, h₁, mul_one]
  have := hQ.1
  rw [smul_mul_smul_comm, h₁, ← Algebra.algebraMap_eq_smul_one,
    FaithfulSMul.algebraMap_eq_one_iff, mul_self_eq_one_iff] at h₁'
  rcases h₁' with rfl | rfl
  · exact .inl (one_smul ℂ ω)
  · exact .inr (neg_one_smul ℂ ω)

/-- **A reflection changes the sign of an element that implements the grade involution.** -/
theorem map_reflection_eq_neg {ω : CliffordAlgebra (Q.baseChange ℂ)} (h₁ : ω * ω = 1)
    (h : ∀ v, ω * ι _ (1 ⊗ₜ v) = -(ι _ (1 ⊗ₜ v) * ω)) {e : V} (he : Q e = 1)
    (s : CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ] CliffordAlgebra (Q.baseChange ℂ))
    (hs : ∀ v, s (ι _ (1 ⊗ₜ v)) = ι _ (1 ⊗ₜ (v - QuadraticMap.polar Q v e • e))) : s ω = -ω := by
  have hE : ι (Q.baseChange ℂ) (1 ⊗ₜ e) * ι (Q.baseChange ℂ) (1 ⊗ₜ e) = 1 := by simp [he]
  have h₂ := mul_eq_mul_of_vector (f := s) (g := involute) (u := ι _ (1 ⊗ₜ e)) (fun v => by
    have h₃ : QuadraticMap.polar (Q.baseChange ℂ) (1 ⊗ₜ v) (1 ⊗ₜ e) = QuadraticMap.polar Q v e := by
      simp [QuadraticMap.polar, ← TensorProduct.tmul_add]
    have h₄ := ι_mul_ι_add_swap (Q := Q.baseChange ℂ) (1 ⊗ₜ v) (1 ⊗ₜ e)
    have h₅ (r : ℝ) :
        ι (Q.baseChange ℂ) (1 ⊗ₜ (r • e)) = (r : ℂ) • ι (Q.baseChange ℂ) (1 ⊗ₜ e) := by
      rw [← map_smul, smul_tmul', ← smul_tmul, Complex.real_smul, smul_eq_mul]
    rw [hs, tmul_sub, map_sub, sub_mul, h₅, smul_mul_assoc, hE, ← Algebra.algebraMap_eq_smul_one,
      ← h₃, ← h₄, involute_ι, mul_neg, sub_add_cancel_left]) ω
  rw [involute_eq_self h₁ h, ← neg_eq_iff_eq_neg.2 (h e)] at h₂
  simpa [mul_assoc, hE] using congrArg (· * ι (Q.baseChange ℂ) (1 ⊗ₜ e)) h₂

end KTheory.AlgebraTwist

end
