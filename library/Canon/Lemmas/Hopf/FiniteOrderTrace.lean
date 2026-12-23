import Canon.Hopf.QuantumTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.Analysis.Complex.Order

/-!
# Quantum traces at group-like elements of finite order

A group-like element of a finite-dimensional Hopf algebra has finite order, its powers being
linearly independent when distinct. Over the complex numbers a linear map of finite order
preserves a positive Hermitian form, so the trace of its inverse is the conjugate of its trace.

* `Hopf.exists_pow_eq_one_of_isGroupLikeElem`: group-like elements have finite order.
* `Hopf.trace_eq_star_trace_of_pow_eq_one`: the trace of the inverse of a map of finite order.
* `Hopf.quantumTraceB_one_eq_zero_iff`: the two quantum dimensions vanish together.
-/

open Matrix
open scoped ComplexOrder

namespace Hopf

universe u v

/-- A group-like element of a finite-dimensional Hopf algebra over a field has finite order. -/
theorem exists_pow_eq_one_of_isGroupLikeElem {k : Type u} [Field k] {A : Type v} [Ring A]
    [HopfAlgebra k A] [Module.Finite k A] {g : A} (hg : IsGroupLikeElem k g) :
    ∃ n : ℕ, 0 < n ∧ g ^ n = 1 := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hinj : Function.Injective fun n : ℕ => g ^ n := by
    intro a b hab
    wlog hle : a ≤ b generalizing a b
    · exact (this hab.symm (le_of_not_ge hle)).symm
    by_contra hne
    have h1 : g ^ a * g ^ (b - a) = g ^ a * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]
      exact hab.symm
    exact hcon (b - a) (by omega) ((hg.isUnit.pow a).mul_left_cancel h1)
  have hli : LinearIndependent k fun n : ℕ => g ^ n :=
    linearIndepOn_isGroupLikeElem.comp (fun n => ⟨g ^ n, hg.pow⟩)
      fun a b h => hinj (congrArg Subtype.val h)
  have := hli.finite
  exact not_finite ℕ

/-- The trace of the inverse `N` of a complex matrix `M` of finite order is the conjugate of the
trace of `M`. -/
theorem trace_eq_star_trace_of_pow_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    {M N : Matrix m m ℂ} (h : M * N = 1) {n : ℕ} (hn : 0 < n) (hM : M ^ n = 1) :
    N.trace = star M.trace := by
  obtain ⟨n, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  set P : Matrix m m ℂ := ∑ j ∈ Finset.range (n + 1), (M ^ j)ᴴ * M ^ j with hP
  have hinv : Mᴴ * P * M = P := by
    have e : ∀ j, Mᴴ * ((M ^ j)ᴴ * M ^ j) * M = (M ^ (j + 1))ᴴ * M ^ (j + 1) := fun j => by
      rw [pow_succ, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hP, Finset.mul_sum, Finset.sum_mul]
    simp only [e]
    have h1 := Finset.sum_range_succ' (fun j => (M ^ j)ᴴ * M ^ j) n
    rw [h1, Finset.sum_range_succ, hM]
    simp
  have hpos : P.PosDef := by
    rw [hP, Finset.sum_range_succ', pow_zero, conjTranspose_one, Matrix.one_mul]
    exact PosDef.posSemidef_add
      (Matrix.posSemidef_sum _ fun j _ => posSemidef_conjTranspose_mul_self _) PosDef.one
  have hu : IsUnit P.det := (P.isUnit_iff_isUnit_det).1 hpos.isUnit
  have h2 : Mᴴ * P = P * N := by
    calc Mᴴ * P = Mᴴ * P * (M * N) := by rw [h, Matrix.mul_one]
      _ = P * N := by rw [← Matrix.mul_assoc, hinv]
  have h3 : N = P⁻¹ * (Mᴴ * P) := by rw [h2, nonsing_inv_mul_cancel_left _ _ hu]
  rw [h3, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one,
    trace_conjTranspose]

/-- For a group-like element `g` of a finite-dimensional complex Hopf algebra the quantum
dimension of a representation at `g` vanishes exactly when the one at the inverse of `g`
does. -/
theorem quantumTraceB_one_eq_zero_iff {A : Type v} [Ring A] [HopfAlgebra ℂ A]
    [Module.Finite ℂ A] {g : A} (hg : IsGroupLikeElem ℂ g) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Module.Free ℂ V] [Module.Finite ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V) :
    quantumTraceB ρ (HopfAlgebra.antipode ℂ g) LinearMap.id = 0 ↔
      quantumTraceB ρ g LinearMap.id = 0 := by
  classical
  obtain ⟨n, hn, hgn⟩ := exists_pow_eq_one_of_isGroupLikeElem hg
  let b := Module.Free.chooseBasis ℂ V
  let φ : A →ₐ[ℂ] Matrix _ _ ℂ := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ
  have h : φ g * φ (HopfAlgebra.antipode ℂ g) = 1 := by
    rw [← map_mul, hg.mul_antipode_cancel, map_one]
  have hpow : φ g ^ n = 1 := by rw [← map_pow, hgn, map_one]
  have key : ∀ x : A, quantumTraceB ρ x LinearMap.id = (φ x).trace := fun x => by
    rw [quantumTraceB, LinearMap.comp_id, LinearMap.trace_eq_matrix_trace ℂ b]
    rfl
  rw [key, key, trace_eq_star_trace_of_pow_eq_one h hn hpow, star_eq_zero]

end Hopf
