/-
The half trace of the transport along the core of a solid torus of Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.CoreTransport
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The half trace along the cores

If a transport in `SU(2)` is `(-1) ^ m` along the fibre and has the half trace
`cos (π v α / β)` around an end, with `v` of the parity of `m`, then along the core of that solid
torus it has the half trace `cos (π v / β)`.

* `Matrix.trace_zpow_of_trace_eq`: the traces of the powers of an element of `SU(2)`.
* `Manifold3.SeifertBlocks.trace_toFun_coreLoop`: the half trace along the core.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open Real

noncomputable section

namespace Matrix

/-- An element of `SU(2)` plus its inverse is its trace. -/
theorem coe_add_coe_inv_eq_trace_smul (g : specialUnitaryGroup (Fin 2) ℂ) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) + ((g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) • 1 := by
  have h : (g : Matrix (Fin 2) (Fin 2) ℂ) * ((g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  have h' : ((g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine left_inv_eq_right_inv (by rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]) ?_
    rw [Matrix.mul_adjugate, (Matrix.mem_specialUnitaryGroup_iff.1 g.2).2, one_smul]
  rw [h', Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two, add_comm]

/-- An element of `SU(2)` with trace `2 cos θ` has powers with trace `2 cos (n θ)`. -/
theorem trace_zpow_of_trace_eq {g : specialUnitaryGroup (Fin 2) ℂ} {θ : ℝ}
    (hg : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) = (2 * cos θ : ℝ)) (n : ℤ) :
    Matrix.trace ((g ^ n : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * cos (n * θ) : ℝ) := by
  have hstep : ∀ n : ℤ,
      Matrix.trace ((g ^ (n + 1) : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) +
        Matrix.trace ((g ^ (n - 1) : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * cos θ : ℝ) *
        Matrix.trace ((g ^ n : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro n
    rw [_root_.zpow_add_one, _root_.zpow_sub_one, Submonoid.coe_mul, Submonoid.coe_mul,
        ← Matrix.trace_add,
      ← mul_add, coe_add_coe_inv_eq_trace_smul, mul_smul_comm, mul_one, Matrix.trace_smul, hg,
      smul_eq_mul]
  have hcos : ∀ n : ℤ, ((2 * cos ((n + 1 : ℤ) * θ) : ℝ) : ℂ) + (2 * cos ((n - 1 : ℤ) * θ) : ℝ) =
      (2 * cos θ : ℝ) * (2 * cos (n * θ) : ℝ) := by
    intro n
    norm_cast
    push_cast
    rw [add_mul, sub_mul, one_mul, cos_add, cos_sub]
    ring
  have key : ∀ k : ℤ,
      Matrix.trace ((g ^ k : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          (2 * cos (k * θ) : ℝ) ∧
        Matrix.trace ((g ^ (k + 1) : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
          (2 * cos ((k + 1 : ℤ) * θ) : ℝ) := by
    intro k
    induction k using Int.induction_on with
    | zero => exact ⟨by simp [Matrix.trace_one], by simpa using hg⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h := hstep ((k : ℤ) + 1)
      have h' := hcos ((k : ℤ) + 1)
      rw [add_sub_cancel_right, ih.1, ih.2] at h
      rw [add_sub_cancel_right] at h'
      exact add_right_cancel (h.trans h'.symm)
    | pred k ih =>
      refine ⟨?_, by simpa using ih.1⟩
      have h := hstep (-(k : ℤ))
      have h' := hcos (-(k : ℤ))
      rw [ih.1, ih.2] at h
      exact add_left_cancel (h.trans h'.symm)
  exact (key n).1

end Matrix

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- With the sign `(-1) ^ m` along the fibre and the half trace `cos (π v (-α) / β)` around the
`i`-th end, for `v` of the parity of `m`, the half trace along the core is `cos (π v / β)`. -/
theorem trace_toFun_coreLoop (B : SeifertBlocks o α β a b)
    (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)) (i : Fin 3) (hβ : 0 < β i) {m v : ℕ}
    (hmv : v % 2 = m % 2)
    (hfib : (τ.toFun (B.fibreLoop (ring_mem_domain i 0 0)) : Matrix (Fin 2) (Fin 2) ℂ) = (-1) ^ m)
    (hring : Matrix.trace (τ.toFun (B.ringLoop i) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * cos (π * v * (-α i : ℤ) / (β i : ℝ)) : ℝ)) :
    Matrix.trace (τ.toFun (B.coreLoop i) : Matrix (Fin 2) (Fin 2) ℂ) =
      (2 * cos (π * v / (β i : ℝ)) : ℝ) := by
  set θ := π * v * (-α i : ℤ) / (β i : ℝ) with hθ
  set H := τ.toFun (B.fibreLoop (ring_mem_domain i 0 0)) with hH
  have hHa : ((H ^ a i : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((-1) ^ ((m : ℤ) * a i) : ℂ) • 1 := by
    have h1 : (H : Matrix (Fin 2) (Fin 2) ℂ) = ((-1 : ℂ) ^ m) • 1 := by
      rw [hfib, ← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one]
    have hHH : H * H = 1 := Subtype.ext (by
      rw [Submonoid.coe_mul, hfib, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rfl)
    rcases Int.even_or_odd (a i) with ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [hc, zpow_add, ← (Commute.refl H).mul_zpow, hHH, one_zpow, Submonoid.coe_one,
        (Even.mul_left ⟨c, rfl⟩ _).neg_one_zpow, one_smul]
    · rw [hc, zpow_add_one, two_mul, zpow_add, ← (Commute.refl H).mul_zpow, hHH, one_zpow, one_mul,
        h1, mul_add,
        mul_one, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
            (Even.mul_left ⟨c, by ring⟩ _).neg_one_zpow,
        one_mul, zpow_natCast]
  rw [B.toFun_coreLoop τ i, Submonoid.coe_mul, hHa, mul_smul_comm, mul_one, Matrix.trace_smul,
    Matrix.trace_zpow_of_trace_eq hring, smul_eq_mul]
  have hdet : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
  have hb : (b i : ℝ) * θ = -(π * v / β i) - (((v : ℤ) * a i : ℤ) : ℝ) * π := by
    have h0 : (β i : ℝ) ≠ 0 := by exact_mod_cast hβ.ne'
    rw [hθ]
    push_cast
    field_simp
    linear_combination -(v : ℝ) * hdet
  rw [hb, cos_sub_int_mul_pi, cos_neg]
  have hpar : (-1 : ℝ) ^ ((v : ℤ) * a i) = (-1) ^ ((m : ℤ) * a i) := by
    have h1 : ∀ n : ℤ, (-1 : ℝ) ^ n = if Even n then 1 else -1 := fun n => by
      rcases Int.even_or_odd n with h | h
      · rw [h.neg_one_zpow, if_pos h]
      · rw [h.neg_one_zpow, if_neg (Int.not_even_iff_odd.2 h)]
    rw [h1, h1]
    refine if_congr ?_ rfl rfl
    simp only [Int.even_mul, Int.even_coe_nat, Nat.even_iff, hmv]
  rw [show ((-1 : ℂ) ^ ((m : ℤ) * a i)) = (((-1 : ℝ) ^ ((m : ℤ) * a i) : ℝ) : ℂ) by push_cast; rfl,
    ← hpar, ← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, ← mul_assoc ((-1 : ℝ) ^ _),
      ← zpow_add₀ (by norm_num),
    ← two_mul, (even_two_mul _).neg_one_zpow, one_mul]

end Manifold3.SeifertBlocks
