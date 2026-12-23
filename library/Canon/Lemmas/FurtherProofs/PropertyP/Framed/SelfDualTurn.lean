/-
Self-dual two-forms in dimension four under a rotation of the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Rotation

/-!
# Self-dual forms under rotations

A rotation `R` of the frame of a four-dimensional space acts on the self-dual parts of two-forms by
a rotation of three-dimensional space.

## Main definitions

* `FurtherProofs.PropertyP.selfDualTurn R`: this rotation.

## Main results

* `FurtherProofs.PropertyP.selfDual_rotated_eq`: the self-dual part in the turned frame.
-/

open scoped Matrix Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Matrix (Fin 4) (Fin 4) ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V]
  {F : Fin 4 → Fin 4 → V}

/-- A two-form in the turned frame in terms of the minors of the rotation. -/
theorem rotated_eq_sum_minor (R : Matrix (Fin 4) (Fin 4) ℝ) (hF : ∀ i j, F i j = -F j i)
    (a b : Fin 4) : rotated R F a b = ∑ j : Fin 3, (minor (R a) (R b) 0 j.succ • F 0 j.succ +
      minor (R a) (R b) (j + 1).succ (j + 2).succ • F (j + 1).succ (j + 2).succ) := by
  have f0 (k) : F k k = 0 := by
    have h4 : (2 : ℝ) • F k k = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (hF k k)
    exact (smul_eq_zero_iff_right two_ne_zero).1 h4
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have e4 : (1 : Fin 3) + 1 = 2 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (1 : Fin 3) + 2 = 0 := rfl
  have e7 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, zero_add, e1, e2, e3, e4, e5, e6, e7, rotated, Fin.sum_univ_four,
    f0, hF 1 0, hF 2 0, hF 3 0, hF 2 1, hF 1 3, hF 3 2, minor]
  module

/-- The minors of a rotation in the rows and columns of an anti-self-dual form. -/
private theorem minor_add_minor_eq (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (i j : Fin 3) :
    minor (R 0) (R i.succ) 0 j.succ + minor (R (i + 1).succ) (R (i + 2).succ) 0 j.succ =
      minor (R 0) (R i.succ) (j + 1).succ (j + 2).succ +
        minor (R (i + 1).succ) (R (i + 2).succ) (j + 1).succ (j + 2).succ := by
  let v : Fin 3 → ℝ := Pi.single j 1
  let F : Fin 4 → Fin 4 → ℝ := ![![0, v 0, v 1, v 2], ![-v 0, 0, -v 2, v 1],
    ![-v 1, v 2, 0, -v 0], ![-v 2, -v 1, v 0, 0]]
  have hF (k l) : F k l = -F l k := by fin_cases k <;> fin_cases l <;> simp [F]
  have h1 (k : Fin 3) : F 0 k.succ = v k ∧ F (k + 1).succ (k + 2).succ = -v k := by
    fin_cases k <;> exact ⟨rfl, rfl⟩
  have h2 := selfDual_rotated hR hF
    (fun k => by rw [selfDual, (h1 k).1, (h1 k).2, add_neg_cancel]) i
  simp only [selfDual, rotated_eq_sum_minor R hF, h1, v, smul_eq_mul, mul_neg,
    ← Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero] at h2
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)] at h2
  simp only [if_true] at h2
  linarith

/-- **Complementary minors** of a rotation agree. -/
theorem minor_complement (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (i j : Fin 3) :
    minor (R (i + 1).succ) (R (i + 2).succ) 0 j.succ =
        minor (R 0) (R i.succ) (j + 1).succ (j + 2).succ ∧
      minor (R (i + 1).succ) (R (i + 2).succ) (j + 1).succ (j + 2).succ =
        minor (R 0) (R i.succ) 0 j.succ := by
  have hT : Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hR ⊢
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.det_transpose, Matrix.transpose_transpose]
    exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hR.1, hR.2⟩
  have h1 := minor_add_minor_eq hR i j
  have h2 := minor_add_minor_eq hT j i
  have h3 (a b k l) : minor (Rᵀ a) (Rᵀ b) k l = minor (R k) (R l) a b := by
    simp only [minor, Matrix.transpose_apply]
    ring
  rw [h3, h3, h3, h3] at h2
  constructor <;> linarith

/-- The rotation of three-dimensional space by which the rotation `R` acts on self-dual parts. -/
def selfDualTurn (R : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => minor (R 0) (R i.succ) 0 j.succ +
    minor (R 0) (R i.succ) (j + 1).succ (j + 2).succ

/-- **The self-dual part of a two-form in the turned frame.** -/
theorem selfDual_rotated_eq (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hF : ∀ i j, F i j = -F j i) (i : Fin 3) :
    selfDual (rotated R F) i = ∑ j, selfDualTurn R i j • selfDual F j := by
  simp only [selfDual, rotated_eq_sum_minor R hF, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(minor_complement hR i j).1, (minor_complement hR i j).2, selfDualTurn, Matrix.of_apply]
  module

end FurtherProofs.PropertyP
