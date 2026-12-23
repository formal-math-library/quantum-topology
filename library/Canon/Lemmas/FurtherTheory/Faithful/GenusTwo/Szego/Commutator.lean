/-
Infinitesimal rotations of pairs of matrices of order two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Intertwiner

/-!
# Infinitesimal rotations of pairs of matrices

If the squares and the anticommutator of two matrices of order two without trace do not change to
first order, then the change is the commutator with one matrix.

## Main results

* `FurtherTheory.Faithful.Szego.exists_commutator`.
-/

open Matrix

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {x y u v : Matrix (Fin 2) (Fin 2) ℂ}

/-- A matrix orthogonal to two matrices that do not commute is a multiple of their commutator. -/
private theorem exists_smul_commutator (hx : x 1 1 = -x 0 0) (hy : y 1 1 = -y 0 0)
    (hu : u 1 1 = -u 0 0) (hxy : x * y - y * x ≠ 0) (h1 : Matrix.trace (x * u) = 0)
    (h2 : Matrix.trace (y * u) = 0) : ∃ b : ℂ, u = b • (x * y - y * x) := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, hu] at h1 h2
  set N := x * y - y * x with hN
  have h00 : N 0 0 = x 0 1 * y 1 0 - x 1 0 * y 0 1 := by
    simp [hN, Matrix.mul_apply]
    ring
  have h01 : N 0 1 = 2 * (x 0 0 * y 0 1 - x 0 1 * y 0 0) := by
    simp [hN, Matrix.mul_apply, hx, hy]
    ring
  have h10 : N 1 0 = 2 * (x 1 0 * y 0 0 - x 0 0 * y 1 0) := by
    simp [hN, Matrix.mul_apply, hx, hy]
    ring
  have h11 : N 1 1 = -N 0 0 := by
    simp [hN, Matrix.mul_apply, hx, hy]
    ring
  have e1 : u 0 0 * N 0 1 = u 0 1 * N 0 0 := by
    rw [h00, h01]
    linear_combination y 0 1 * h1 - x 0 1 * h2
  have e2 : u 0 0 * N 1 0 = u 1 0 * N 0 0 := by
    rw [h00, h10]
    linear_combination x 1 0 * h2 - y 1 0 * h1
  have e3 : u 0 1 * N 1 0 = u 1 0 * N 0 1 := by
    rw [h01, h10]
    linear_combination 2 * y 0 0 * h1 - 2 * x 0 0 * h2
  have key : ∀ b : ℂ, u 0 0 = b * N 0 0 → u 0 1 = b * N 0 1 → u 1 0 = b * N 1 0 →
      ∃ b : ℂ, u = b • N := fun b h1 h2 h3 => ⟨b, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, hu, h11]⟩
  by_cases n1 : N 0 0 = 0
  · by_cases n2 : N 0 1 = 0
    · by_cases n3 : N 1 0 = 0
      · exact absurd (by ext i j; fin_cases i <;> fin_cases j <;> simp [n1, n2, n3, h11]) hxy
      · refine key (u 1 0 / N 1 0) ?_ ?_ ?_ <;> field_simp
        exacts [e2, e3]
    · refine key (u 0 1 / N 0 1) ?_ ?_ ?_ <;> field_simp
      exacts [e1, e3.symm]
  · refine key (u 0 0 / N 0 0) ?_ ?_ ?_ <;> field_simp
    exacts [e1.symm, e2.symm]

/-- **A change of two matrices without trace that keeps their squares and their anticommutator is an
infinitesimal conjugation.** -/
theorem exists_commutator (hx : x 1 1 = -x 0 0) (hy : y 1 1 = -y 0 0) (hu : u 1 1 = -u 0 0)
    (hv : v 1 1 = -v 0 0) (hxy : x * y - y * x ≠ 0) (h1 : Matrix.trace (x * u) = 0)
    (h2 : Matrix.trace (y * v) = 0) (h3 : Matrix.trace (x * v) + Matrix.trace (y * u) = 0) :
    ∃ a, a * x - x * a = u ∧ a * y - y * a = v := by
  obtain ⟨c, hc⟩ : ∃ c, Matrix.trace (c * (x * y - y * x)) = 1 := by
    obtain ⟨i, j, hij⟩ : ∃ i j, (x * y - y * x) i j ≠ 0 := by
      by_contra! h
      exact hxy (Matrix.ext h)
    refine ⟨Matrix.single j i ((x * y - y * x) i j)⁻¹, ?_⟩
    rw [Matrix.trace_single_mul, smul_eq_mul, inv_mul_cancel₀ hij]
  obtain ⟨g, hg⟩ : ∃ g, g = Matrix.trace (y * u) := ⟨_, rfl⟩
  rw [← hg] at h3
  have ht : ∀ M z : Matrix (Fin 2) (Fin 2) ℂ, M 1 1 = -M 0 0 →
      (M - g • (c * z - z * c)) 1 1 = -(M - g • (c * z - z * c)) 0 0 := fun M z hM => by
    simp [Matrix.mul_apply, hM]
    ring
  have hc1 : ∀ M z w, Matrix.trace (w * (M - g • (c * z - z * c))) =
      Matrix.trace (w * M) - g * Matrix.trace (c * (z * w - w * z)) := fun M z w => by
    simp [Matrix.trace_fin_two, Matrix.mul_apply]
    ring
  obtain ⟨b, hb⟩ := exists_smul_commutator hx hy (ht u x hu) hxy (by simp [hc1, h1])
    (by rw [hc1, hc, ← hg, mul_one, sub_self])
  obtain ⟨d, hd⟩ := exists_smul_commutator hx hy (ht v y hv) hxy
    (by rw [hc1, ← neg_sub (x * y), mul_neg, Matrix.trace_neg, hc, mul_neg_one, sub_neg_eq_add, h3])
    (by simp [hc1, h2])
  refine ⟨d • x - b • y + g • c, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add.1 hb]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  · rw [sub_eq_iff_eq_add.1 hd]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel

end FurtherTheory.Faithful.Szego
