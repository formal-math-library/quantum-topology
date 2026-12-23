/-
Unit quaternions which nearly anticommute.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Unit quaternions which nearly anticommute

## Main results

* `FurtherProofs.PropertyP.IsTwist.anticommute`: three quaternions of a twist which anticommute.
* `FurtherProofs.PropertyP.linearIndependent_im_of_anticommutator`: the imaginary parts of three
  unit quaternions which nearly anticommute are linearly independent.
-/

open scoped Quaternion Manifold

namespace FurtherProofs.PropertyP

/-- If the quaternions of two elements of the group of a twist anticommute, they anticommute with
the quaternion of the product. -/
theorem IsTwist.anticommute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
    {q : G → ℍ[ℝ]} (ht : IsTwist e q) {a b : G} (hab : q a * q b = -(q b * q a)) (i j : Fin 3)
    (hij : i ≠ j) : q (![a, b, a * b] i) * q (![a, b, a * b] j) =
      -(q (![a, b, a * b] j) * q (![a, b, a * b] i)) := by
  have h1 : q a * q (a * b) = -(q (a * b) * q a) ∧ q b * q (a * b) = -(q (a * b) * q b) := by
    have h2 : q b * q a = -(q a * q b) := by rw [hab, neg_neg]
    have h3 : q a * (q a * q b) = -(q a * q b * q a) := by rw [mul_assoc, h2, mul_neg, neg_neg]
    have h4 : q b * (q a * q b) = -(q a * q b * q b) := by rw [← mul_assoc, h2, neg_mul]
    rcases ht.mul a b with h | h
    · rw [h]
      exact ⟨h3, h4⟩
    · rw [h, mul_neg, mul_neg, neg_mul, neg_mul, h3, h4]
      exact ⟨rfl, rfl⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hab
  · exact h1.1
  · exact (neg_eq_iff_eq_neg.2 hab).symm
  · exact absurd rfl hij
  · exact h1.2
  · exact (neg_eq_iff_eq_neg.2 h1.1).symm
  · exact (neg_eq_iff_eq_neg.2 h1.2).symm
  · exact absurd rfl hij

/-- The anticommutator of two unit quaternions measures their real parts and the inner product of
their imaginary parts. -/
theorem norm_anticommutator_sq {c d : ℍ[ℝ]} (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    ‖c * d + d * c‖ ^ 2 = 4 * ((c.imI * d.imI + c.imJ * d.imJ + c.imK * d.imK) ^ 2 + c.re ^ 2 +
      d.re ^ 2 - c.re ^ 2 * d.re ^ 2) := by
  have h1 : ∀ z : ℍ[ℝ], ‖z‖ ^ 2 = z.re ^ 2 + z.imI ^ 2 + z.imJ ^ 2 + z.imK ^ 2 := fun z => by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have h2 := h1 c
  have h3 := h1 d
  rw [hc, one_pow] at h2
  rw [hd, one_pow] at h3
  rw [h1]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  have h4 : c.imI ^ 2 + c.imJ ^ 2 + c.imK ^ 2 = 1 - c.re ^ 2 := by linarith
  have h5 : d.imI ^ 2 + d.imJ ^ 2 + d.imK ^ 2 = 1 - d.re ^ 2 := by linarith
  linear_combination 4 * d.re ^ 2 * h4 + 4 * c.re ^ 2 * h5

/-- **Three unit quaternions which nearly anticommute** have linearly independent imaginary
parts. -/
theorem linearIndependent_im_of_anticommutator {c : Fin 3 → ℍ[ℝ]} (hc : ∀ i, ‖c i‖ = 1)
    (h : ∀ i j, i ≠ j → ‖c i * c j + c j * c i‖ ≤ 1 / 2) :
    LinearIndependent ℝ fun i => (c i).im := by
  have h1 : ∀ z : ℍ[ℝ], ‖z‖ ^ 2 = z.re ^ 2 + z.imI ^ 2 + z.imJ ^ 2 + z.imK ^ 2 := fun z => by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have hn : ∀ i, (c i).re ^ 2 + (c i).imI ^ 2 + (c i).imJ ^ 2 + (c i).imK ^ 2 = 1 := fun i => by
    rw [← h1, hc, one_pow]
  have hr : ∀ i, (c i).re ^ 2 ≤ 1 := fun i => by
    nlinarith [hn i, sq_nonneg (c i).imI, sq_nonneg (c i).imJ, sq_nonneg (c i).imK]
  have key : ∀ i j, i ≠ j →
      ((c i).imI * (c j).imI + (c i).imJ * (c j).imJ + (c i).imK * (c j).imK) ^ 2 ≤ (1 / 4) ^ 2 ∧
        (c i).re ^ 2 ≤ 1 / 16 := fun i j hij => by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (h i j hij) 2
    rw [norm_anticommutator_sq (hc i) (hc j)] at h2
    have h3 : (c i).re ^ 2 * (c j).re ^ 2 ≤ (c j).re ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (hr i)
    have h4 := sq_nonneg ((c i).imI * (c j).imI + (c i).imJ * (c j).imJ + (c i).imK * (c j).imK)
    have h5 := sq_nonneg (c i).re
    constructor <;> nlinarith
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have hI : g 0 * (c 0).imI + g 1 * (c 1).imI + g 2 * (c 2).imI = 0 := by
    simpa using congrArg (fun z : ℍ[ℝ] => z.imI) hg
  have hJ : g 0 * (c 0).imJ + g 1 * (c 1).imJ + g 2 * (c 2).imJ = 0 := by
    simpa using congrArg (fun z : ℍ[ℝ] => z.imJ) hg
  have hK : g 0 * (c 0).imK + g 1 * (c 1).imK + g 2 * (c 2).imK = 0 := by
    simpa using congrArg (fun z : ℍ[ℝ] => z.imK) hg
  have hD : ∀ i j, i ≠ j → -(g i ^ 2 + g j ^ 2) / 4 ≤ 2 * (g i * g j *
      ((c i).imI * (c j).imI + (c i).imJ * (c j).imJ + (c i).imK * (c j).imK)) := fun i j hij => by
    have h2 := abs_le_of_sq_le_sq' (key i j hij).1 (by norm_num)
    set D := (c i).imI * (c j).imI + (c i).imJ * (c j).imJ + (c i).imK * (c j).imK
    nlinarith [sq_nonneg (g i + g j), sq_nonneg (g i - g j)]
  have h3 : ∀ i j, i ≠ j → g i ^ 2 * (15 / 16) ≤
      g i ^ 2 * ((c i).imI ^ 2 + (c i).imJ ^ 2 + (c i).imK ^ 2) := fun i j hij =>
    mul_le_mul_of_nonneg_left (by linarith [hn i, (key i j hij).2]) (sq_nonneg _)
  have h4 : g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 ≤ 0 := by
    have e1 := hD 0 1 (by decide)
    have e2 := hD 0 2 (by decide)
    have e3 := hD 1 2 (by decide)
    have e4 := h3 0 1 (by decide)
    have e5 := h3 1 2 (by decide)
    have e6 := h3 2 0 (by decide)
    have e7 : g 0 ^ 2 * ((c 0).imI ^ 2 + (c 0).imJ ^ 2 + (c 0).imK ^ 2) +
        g 1 ^ 2 * ((c 1).imI ^ 2 + (c 1).imJ ^ 2 + (c 1).imK ^ 2) +
        g 2 ^ 2 * ((c 2).imI ^ 2 + (c 2).imJ ^ 2 + (c 2).imK ^ 2) +
        2 * (g 0 * g 1 * ((c 0).imI * (c 1).imI + (c 0).imJ * (c 1).imJ + (c 0).imK * (c 1).imK)) +
        2 * (g 0 * g 2 * ((c 0).imI * (c 2).imI + (c 0).imJ * (c 2).imJ + (c 0).imK * (c 2).imK)) +
        2 * (g 1 * g 2 * ((c 1).imI * (c 2).imI + (c 1).imJ * (c 2).imJ + (c 1).imK * (c 2).imK)) =
        0 := by
      linear_combination (g 0 * (c 0).imI + g 1 * (c 1).imI + g 2 * (c 2).imI) * hI +
        (g 0 * (c 0).imJ + g 1 * (c 1).imJ + g 2 * (c 2).imJ) * hJ +
        (g 0 * (c 0).imK + g 1 * (c 1).imK + g 2 * (c 2).imK) * hK
    linarith
  intro i
  have h5 : g i ^ 2 ≤ 0 := by
    refine le_trans ?_ h4
    rw [← Fin.sum_univ_three fun i => g i ^ 2]
    exact Finset.single_le_sum (f := fun i => g i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))

end FurtherProofs.PropertyP
