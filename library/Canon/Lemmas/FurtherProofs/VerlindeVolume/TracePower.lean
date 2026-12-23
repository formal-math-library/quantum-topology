/-
Representations of a group of unitary matrices with a peaked character.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Powers of a peaked character

For a group `K` of unitary matrices of size `n` the function `|1 + tr g| ^ 2` is the character of
the product of `1 ⊕ ℂⁿ` with its conjugate, so its powers are characters.

## Main results

* `FurtherProofs.VerlindeVolume.exists_trace_eq_normSq_pow`
-/

open Matrix
open scoped Kronecker

namespace FurtherProofs.VerlindeVolume

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- The product of two continuous matrix representations is one, with the product of the
traces. -/
theorem exists_trace_eq_mul {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m']
    [DecidableEq m'] {θ : K →* Matrix m m ℂ} {θ' : K →* Matrix m' m' ℂ} (hθ : Continuous θ)
    (hθ' : Continuous θ') :
    ∃ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ ∧
      ∀ g, (τ g).trace = (θ g).trace * (θ' g).trace := by
  let e : m × m' ≃ Fin (Fintype.card (m × m')) := Fintype.equivFin _
  let σ : K →* Matrix (m × m') (m × m') ℂ :=
    { toFun := fun g => θ g ⊗ₖ θ' g
      map_one' := by rw [map_one, map_one, one_kronecker_one]
      map_mul' := fun g h => by rw [map_mul, map_mul, mul_kronecker_mul] }
  refine ⟨_, (reindexAlgEquiv ℂ ℂ e).toAlgHom.toRingHom.toMonoidHom.comp σ, ?_, fun g => ?_⟩
  · refine continuous_matrix fun i j => ?_
    exact (hθ.matrix_elem _ _).mul (hθ'.matrix_elem _ _)
  · rw [← trace_kronecker]
    exact e.symm.sum_comp fun i => (θ g ⊗ₖ θ' g) i i

/-- The powers of a character are characters. -/
theorem exists_trace_eq_pow {d : ℕ} {θ : K →* Matrix (Fin d) (Fin d) ℂ} (hθ : Continuous θ)
    (s : ℕ) : ∃ (d' : ℕ) (τ : K →* Matrix (Fin d') (Fin d') ℂ), Continuous τ ∧
      ∀ g, (τ g).trace = (θ g).trace ^ s := by
  induction s with
  | zero => exact ⟨1, 1, continuous_const, fun g => by simp⟩
  | succ s ih =>
    obtain ⟨d', τ, hτ, h⟩ := ih
    obtain ⟨d'', τ', hτ', h'⟩ := exists_trace_eq_mul hτ hθ
    exact ⟨d'', τ', hτ', fun g => by rw [h', h, pow_succ]⟩

/-- **The powers of `|1 + tr g| ^ 2` are characters.** -/
theorem exists_trace_eq_normSq_pow {n : Type*} [Fintype n] [DecidableEq n]
    {θ : K →* Matrix n n ℂ} (hθ : Continuous θ) (s : ℕ) :
    ∃ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ ∧
      ∀ g, (τ g).trace = (Complex.normSq (1 + (θ g).trace) : ℂ) ^ s := by
  let σ : K →* Matrix (Unit ⊕ n) (Unit ⊕ n) ℂ :=
    { toFun := fun g => fromBlocks 1 0 0 (θ g)
      map_one' := by rw [map_one, fromBlocks_one]
      map_mul' := fun g h => by simp [map_mul, fromBlocks_multiply] }
  have hσ : Continuous σ :=
    (continuous_const.matrix_fromBlocks continuous_const continuous_const hθ)
  let σ' : K →* Matrix (Unit ⊕ n) (Unit ⊕ n) ℂ :=
    (starRingEnd ℂ).mapMatrix.toMonoidHom.comp σ
  have hσ' : Continuous σ' := hσ.matrix_map Complex.continuous_conj
  obtain ⟨d, τ, hτ, h⟩ := exists_trace_eq_mul hσ hσ'
  obtain ⟨d', τ', hτ', h'⟩ := exists_trace_eq_pow hτ s
  refine ⟨d', τ', hτ', fun g => ?_⟩
  have h1 : (σ g).trace = 1 + (θ g).trace := by
    simp [σ, Matrix.trace, Fintype.sum_sum_type]
  have h2 : (σ' g).trace = starRingEnd ℂ (1 + (θ g).trace) := by
    rw [← h1]
    exact (AddMonoidHom.map_trace (starRingEnd ℂ).toAddMonoidHom (σ g)).symm
  rw [h', h, h1, h2, Complex.mul_conj]

end FurtherProofs.VerlindeVolume
