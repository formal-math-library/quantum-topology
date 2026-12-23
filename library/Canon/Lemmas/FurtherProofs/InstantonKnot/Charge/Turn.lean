/-
Four-forms with values in the quaternions under linear substitutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Transgression
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The charge density and the transgression field in a turned frame

A linear substitution multiplies four-forms by its determinant.

## Main results

* `FurtherProofs.InstantonKnot.sum_mul_wedgeField_turn`: the four-form `c ∧ ⟨a ∧ F⟩`.
* `FurtherProofs.InstantonKnot.wedgeField_turn`: the three-form `⟨a ∧ F⟩` under a rotation.
* `FurtherProofs.InstantonKnot.sum_inner_turn`: the four-form `⟨F ∧ F⟩`.
-/

open scoped Quaternion RealInnerProductSpace
open FurtherProofs.PropertyP

namespace FurtherProofs.InstantonKnot

private theorem wedgeField_apply_zero (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]) :
    wedgeField a F 0 = -(⟪a 1, F 2 3⟫ + ⟪a 2, F 3 1⟫ + ⟪a 3, F 1 2⟫) := by
  simp only [wedgeField, Fin.cons_zero, Fin.sum_univ_three]
  rfl

private theorem wedgeField_apply_one (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]) :
    wedgeField a F 1 = ⟪a 0, F 2 3⟫ - ⟪a 2, F 0 3⟫ + ⟪a 3, F 0 2⟫ := rfl

private theorem wedgeField_apply_two (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]) :
    wedgeField a F 2 = ⟪a 0, F 3 1⟫ - ⟪a 3, F 0 1⟫ + ⟪a 1, F 0 3⟫ := rfl

private theorem wedgeField_apply_three (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]) :
    wedgeField a F 3 = ⟪a 0, F 1 2⟫ - ⟪a 1, F 0 2⟫ + ⟪a 2, F 0 1⟫ := rfl

/-- The form `⟨a ∧ F⟩` is linear in `a`. -/
theorem wedgeField_sum_smul (c : Fin 4 → ℝ) (a F : Fin 4 → Fin 4 → ℍ[ℝ]) (l : Fin 4) :
    wedgeField (fun j => ∑ k, c k • a k j) F l = ∑ k, c k * wedgeField (a k) F l := by
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wedgeField_apply_zero,
      wedgeField_apply_one, wedgeField_apply_two, wedgeField_apply_three, Fin.sum_univ_four,
      inner_add_left, real_inner_smul_left] <;>
    ring

variable (R : Matrix (Fin 4) (Fin 4) ℝ)

/-- The pairing of turned values. -/
private theorem inner_turn (a : Fin 4 → ℍ[ℝ]) (F : Fin 4 → Fin 4 → ℍ[ℝ]) (i j k : Fin 4) :
    ⟪∑ m, R i m • a m, ∑ p, ∑ q, (R j p * R k q) • F p q⟫ =
      ∑ m, ∑ p, ∑ q, R i m * (R j p * R k q) * ⟪a m, F p q⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc (R i m)]

/-- The coefficients of `c ∧ ⟨a ∧ F⟩`. -/
private def volume (v x y z : Fin 4 → ℝ) : ℝ :=
  v 0 * -(x 1 * (y 2 * z 3) + x 2 * (y 3 * z 1) + x 3 * (y 1 * z 2)) +
    v 1 * (x 0 * (y 2 * z 3) - x 2 * (y 0 * z 3) + x 3 * (y 0 * z 2)) +
    v 2 * (x 0 * (y 3 * z 1) - x 3 * (y 0 * z 1) + x 1 * (y 0 * z 3)) +
    v 3 * (x 0 * (y 1 * z 2) - x 1 * (y 0 * z 2) + x 2 * (y 0 * z 1))

private theorem volume_sub_volume (v x y z : Fin 4 → ℝ) :
    volume v x y z - volume v x z y = -(Matrix.of ![v, x, y, z]).det := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp only [volume, Fin.isValue, neg_add_rev, Nat.succ_eq_add_one, Nat.reduceAdd,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, one_mul, Fin.succ_zero_eq_one, Fin.succAbove,
    Fin.castSucc_zero, lt_self_iff_false, ↓reduceIte, Matrix.cons_val_one, Fin.succ_one_eq_two,
    Fin.castSucc_one, not_lt_zero, Matrix.cons_val, Fin.reduceSucc, Fin.reduceCastSucc,
    Nat.one_mod, pow_one, neg_mul, zero_lt_one, Fin.lt_one_iff, Fin.reduceEq, Nat.reduceMod,
    even_two, Even.neg_pow, one_pow, Fin.reduceLT, Nat.mod_succ, neg_neg]
  ring

private theorem det_rows_turn (c : Fin 4 → ℝ) (m p q : Fin 4) :
    (Matrix.of ![fun l => ∑ i, R l i * c i, fun l => R l m, fun l => R l p, fun l => R l q]).det =
      R.det * (Matrix.of ![c, fun l => (1 : Matrix (Fin 4) (Fin 4) ℝ) l m,
        fun l => (1 : Matrix (Fin 4) (Fin 4) ℝ) l p,
        fun l => (1 : Matrix (Fin 4) (Fin 4) ℝ) l q]).det := by
  rw [mul_comm, ← Matrix.det_transpose R, ← Matrix.det_mul]
  congr 1
  ext i l
  fin_cases i <;> simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]

private theorem sum_mul_wedgeField_eq (F : Fin 4 → Fin 4 → ℍ[ℝ]) (v : Fin 4 → ℝ)
    (a : Fin 4 → ℍ[ℝ]) :
    ∑ l, v l * wedgeField (fun i => ∑ j, R i j • a j)
        (fun i j => ∑ k, ∑ l, (R i k * R j l) • F k l) l =
      ∑ m, ∑ p, ∑ q, volume v (fun l => R l m) (fun l => R l p) (fun l => R l q) *
        ⟪a m, F p q⟫ := by
  rw [Fin.sum_univ_four, wedgeField_apply_zero, wedgeField_apply_one, wedgeField_apply_two,
    wedgeField_apply_three]
  simp only [inner_turn, volume, add_mul, sub_mul, neg_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, mul_add, mul_sub, mul_neg]

variable {F : Fin 4 → Fin 4 → ℍ[ℝ]} (hF : ∀ i j, F j i = -F i j)
include hF

private theorem two_mul_sum_mul_wedgeField (v : Fin 4 → ℝ) (a : Fin 4 → ℍ[ℝ]) :
    2 * ∑ l, v l * wedgeField (fun i => ∑ j, R i j • a j)
        (fun i j => ∑ k, ∑ l, (R i k * R j l) • F k l) l =
      ∑ m, ∑ p, ∑ q, -(Matrix.of ![v, fun l => R l m, fun l => R l p, fun l => R l q]).det *
        ⟪a m, F p q⟫ := by
  rw [sum_mul_wedgeField_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [two_mul]
  conv_lhs => enter [2]; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← volume_sub_volume, sub_mul, hF p q, inner_neg_right, mul_neg, sub_eq_add_neg]

/-- The four-form `c ∧ ⟨a ∧ F⟩` under a linear substitution. -/
theorem sum_mul_wedgeField_turn (c : Fin 4 → ℝ) (a : Fin 4 → ℍ[ℝ]) :
    ∑ l, (∑ i, R l i * c i) * wedgeField (fun i => ∑ j, R i j • a j)
        (fun i j => ∑ k, ∑ l, (R i k * R j l) • F k l) l =
      R.det * ∑ l, c l * wedgeField a F l := by
  have h1 := two_mul_sum_mul_wedgeField R hF (fun l => ∑ i, R l i * c i) a
  have h2 := two_mul_sum_mul_wedgeField 1 hF c a
  have h3 : (fun i => ∑ j, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j • a j) = a := funext fun i => by
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
  have h4 : (fun i j => ∑ k, ∑ l, ((1 : Matrix (Fin 4) (Fin 4) ℝ) i k *
      (1 : Matrix (Fin 4) (Fin 4) ℝ) j l) • F k l) = F := funext fun i => funext fun j => by
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero, Finset.sum_ite_irrel]
  rw [h3, h4] at h2
  refine mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  rw [h1, mul_left_comm, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, mul_neg, det_rows_turn]

/-- The form `⟨a ∧ F⟩` under a rotation. -/
theorem wedgeField_turn (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (a : Fin 4 → ℍ[ℝ])
    (l : Fin 4) : wedgeField (fun i => ∑ j, R i j • a j)
        (fun i j => ∑ k, ∑ l, (R i k * R j l) • F k l) l =
      ∑ m, R l m * wedgeField a F m := by
  have hR' := Matrix.mem_specialOrthogonalGroup_iff.1 hR
  have h := sum_mul_wedgeField_turn R hF (R l) a
  have h1 : ∀ i, ∑ m, R i m * R l m = (1 : Matrix (Fin 4) (Fin 4) ℝ) i l := fun i =>
    congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).1 hR'.1) i) l
  simpa [h1, hR'.2, Matrix.one_apply] using h

/-- The four-form `⟨F ∧ F⟩` by the forms `⟨a ∧ F⟩`. -/
theorem sum_wedgeField_self :
    ∑ i, wedgeField (F i) F i = -4 * ∑ i : Fin 3, ⟪F 0 i.succ, F (i + 1).succ (i + 2).succ⟫ := by
  have s0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have s1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have s2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (1 : Fin 3) + 2 = 0 := rfl
  have a3 : (2 : Fin 3) + 1 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, wedgeField_apply_zero, wedgeField_apply_one,
    wedgeField_apply_two, wedgeField_apply_three, s0, s1, s2, a1, a2, a3, a4, zero_add, hF 0 1,
    hF 0 2, hF 0 3, hF 1 2, hF 1 3, hF 2 3, inner_neg_left, inner_neg_right]
  simp only [real_inner_comm (F 0 1), real_inner_comm (F 0 2), real_inner_comm (F 0 3)]
  ring

/-- The four-form `⟨F ∧ F⟩` under a linear substitution. -/
theorem sum_inner_turn {G : Fin 4 → Fin 4 → ℍ[ℝ]}
    (hG : ∀ i j, G i j = ∑ k, ∑ l, (R i k * R j l) • F k l) :
    ∑ i : Fin 3, ⟪G 0 i.succ, G (i + 1).succ (i + 2).succ⟫ =
      R.det * ∑ i : Fin 3, ⟪F 0 i.succ, F (i + 1).succ (i + 2).succ⟫ := by
  have hG' : ∀ i j, G j i = -G i j := fun i j => by
    rw [hG, hG, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hF k l, smul_neg, mul_comm]
  have h1 : ∑ i, wedgeField (G i) G i = R.det * ∑ i, wedgeField (F i) F i := by
    have h2 : ∀ i, G i = fun j => ∑ k, R i k • ∑ l, R j l • F k l := fun i => funext fun j => by
      simp only [hG, Finset.smul_sum, smul_smul]
    have h3 := fun k => sum_mul_wedgeField_turn R hF (Pi.single k 1) (F k)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ite_mul, one_mul, zero_mul] at h3
    have h4 : (fun i j => ∑ k, ∑ l, (R i k * R j l) • F k l) = G :=
      funext fun i => funext fun j => (hG i j).symm
    rw [h4] at h3
    conv_lhs => enter [2, i]; rw [h2 i, wedgeField_sum_smul]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => h3 k
  rw [sum_wedgeField_self hF, sum_wedgeField_self hG'] at h1
  linarith

end FurtherProofs.InstantonKnot
