import Canon.Lemmas.GarsideBaxter.UpperTriangular
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Limits of triangular matrices up to scalars of the columns

An upper triangular matrix is recorded, up to scaling, by the ratios of its diagonal entries and by
its columns divided by their diagonal entries.  When these tend to limits along a filter for two
families, so they do for the product, and a factor whose ratios tend to zero hides all that stands
to its right.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.HasTriangularLimit`: the two limits exist and are given.
* `GarsideBaxter.DonaldsonThomas.unitUpper`: the unitriangular matrix of given entries.

## Main statements

* `GarsideBaxter.DonaldsonThomas.HasTriangularLimit.mul`: the product.
* `GarsideBaxter.DonaldsonThomas.HasTriangularLimit.mul_of_ratio_eq_zero`: a factor with vanishing
  ratios hides the following ones.
* `GarsideBaxter.DonaldsonThomas.hasTriangularLimit_mul_diagonal`: unitriangular times diagonal.
* `GarsideBaxter.DonaldsonThomas.hasTriangularLimit_inv`: the inverse, from the rows.
-/

open Filter Topology Matrix

namespace GarsideBaxter.DonaldsonThomas

variable {α : Type*} {l : Filter α} {m : ℕ}

/-- The matrices `M a` are upper triangular with non-zero diagonal, and for `i < j` the ratio
`M a i i / M a j j` tends to `r i j` and the normalised entry `M a i j / M a j j` to `U i j`. -/
structure HasTriangularLimit (l : Filter α) (M : α → Matrix (Fin m) (Fin m) ℝ)
    (r U : Matrix (Fin m) (Fin m) ℝ) : Prop where
  /-- The matrices are upper triangular. -/
  blockTriangular : ∀ᶠ a in l, (M a).BlockTriangular id
  /-- The diagonal entries are not zero. -/
  diag_ne : ∀ᶠ a in l, ∀ i, M a i i ≠ 0
  /-- The ratios of the diagonal entries. -/
  ratio : ∀ i j, i < j → Tendsto (fun a => M a i i / M a j j) l (𝓝 (r i j))
  /-- The normalised entries. -/
  normal : ∀ i j, i < j → Tendsto (fun a => M a i j / M a j j) l (𝓝 (U i j))

/-- The upper unitriangular matrix with the entries of `U` above the diagonal. -/
def unitUpper (U : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if i = j then 1 else if i < j then U i j else 0

/-- With no entries above the diagonal it is the identity. -/
theorem unitUpper_zero : unitUpper (0 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j
  rcases eq_or_ne i j with h | h <;> simp [unitUpper, h, Matrix.one_apply]

/-- A unitriangular matrix has determinant `1`. -/
theorem det_unitUpper (U : Matrix (Fin m) (Fin m) ℝ) : (unitUpper U).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular fun i j (h : j < i) => by
    simp [unitUpper, h.ne', h.not_gt]]
  simp [unitUpper]

namespace HasTriangularLimit

variable {A B : α → Matrix (Fin m) (Fin m) ℝ} {r U s V : Matrix (Fin m) (Fin m) ℝ}

/-- **The product.** -/
theorem mul (hA : HasTriangularLimit l A r U) (hB : HasTriangularLimit l B s V) :
    HasTriangularLimit l (fun a => A a * B a) (Matrix.of fun i j => r i j * s i j)
      (Matrix.of fun i j => U i j + r i j * V i j +
        ∑ k ∈ Finset.Ioo i j, U i k * r k j * V k j) := by
  refine ⟨?_, ?_, fun i j h => ?_, fun i j h => ?_⟩
  · filter_upwards [hA.blockTriangular, hB.blockTriangular] with a ha hb using ha.mul hb
  · filter_upwards [hA.blockTriangular, hB.blockTriangular, hA.diag_ne, hB.diag_ne]
      with a ha hb ha' hb' i
    rw [mul_apply_self_of_isUpperTriangular ha hb]
    exact mul_ne_zero (ha' i) (hb' i)
  · refine ((hA.ratio i j h).mul (hB.ratio i j h)).congr' ?_
    filter_upwards [hA.blockTriangular, hB.blockTriangular] with a ha hb
    rw [mul_apply_self_of_isUpperTriangular ha hb, mul_apply_self_of_isUpperTriangular ha hb,
      div_mul_div_comm]
  · refine Tendsto.congr' ?_ (((hA.normal i j h).add ((hA.ratio i j h).mul (hB.normal i j h))).add
      (tendsto_finsetSum (Finset.Ioo i j) fun k hk =>
        ((hA.normal i k (Finset.mem_Ioo.1 hk).1).mul (hA.ratio k j (Finset.mem_Ioo.1 hk).2)).mul
          (hB.normal k j (Finset.mem_Ioo.1 hk).2)))
    filter_upwards [hA.blockTriangular, hB.blockTriangular, hA.diag_ne, hB.diag_ne]
      with a ha hb ha' hb'
    rw [mul_apply_self_of_isUpperTriangular ha hb, Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ (Finset.Icc i j)) fun k _ hk => ?_]
    · rw [Finset.Icc_eq_cons_Ioc h.le, Finset.sum_cons, Finset.Ioc_eq_cons_Ioo h, Finset.sum_cons,
        add_div, add_div, Finset.sum_div]
      have e : ∀ k, A a i k / A a k k * (A a k k / A a j j) * (B a k j / B a j j) =
          A a i k * B a k j / (A a j j * B a j j) := fun k => by
        have := ha' k
        field_simp
      rw [Finset.sum_congr rfl fun k _ => e k]
      have := ha' j
      have := hb' j
      field_simp
      ring
    · rcases lt_or_ge k i with hki | hki
      · rw [ha hki, zero_mul]
      · rw [hb (lt_of_not_ge fun hkj => hk (Finset.mem_Icc.2 ⟨hki, hkj⟩) :
          (id j : Fin m) < id k), mul_zero]

/-- Limits are read from the entries above the diagonal only. -/
theorem congr (hA : HasTriangularLimit l A r U) (hr : ∀ i j, i < j → r i j = s i j)
    (hU : ∀ i j, i < j → U i j = V i j) : HasTriangularLimit l A s V :=
  ⟨hA.blockTriangular, hA.diag_ne, fun i j h => hr i j h ▸ hA.ratio i j h,
    fun i j h => hU i j h ▸ hA.normal i j h⟩

/-- Only the germs of the matrices matter. -/
theorem congr_family (hA : HasTriangularLimit l A r U) (h : ∀ᶠ a in l, A a = B a) :
    HasTriangularLimit l B r U := by
  refine ⟨?_, ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · filter_upwards [hA.blockTriangular, h] with a ha e using e ▸ ha
  · filter_upwards [hA.diag_ne, h] with a ha e using e ▸ ha
  · exact (hA.ratio i j hij).congr' (h.mono fun a e => by simp only [e])
  · exact (hA.normal i j hij).congr' (h.mono fun a e => by simp only [e])

/-- **A factor whose ratios tend to zero hides what follows.** -/
theorem mul_of_ratio_eq_zero (hA : HasTriangularLimit l A 0 U) (hB : HasTriangularLimit l B s V) :
    HasTriangularLimit l (fun a => A a * B a) 0 U :=
  (hA.mul hB).congr (fun i j _ => by simp) fun i j _ => by simp

/-- The normalised matrix tends to the unitriangular matrix of the limits. -/
theorem tendsto_normalized (hA : HasTriangularLimit l A r U) :
    Tendsto (fun a => A a * Matrix.diagonal fun j => (A a j j)⁻¹) l
      (𝓝 (unitUpper U)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [unitUpper, Matrix.mul_diagonal, Matrix.of_apply, ← div_eq_mul_inv]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, if_pos h]
    exact hA.normal i j h
  · rw [if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hA.diag_ne] with a ha using (div_self (ha i)).symm
  · rw [if_neg h.ne', if_neg h.not_gt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hA.blockTriangular] with a ha
    rw [ha (show (id j : Fin m) < id i from h), zero_div]

end HasTriangularLimit

/-- A unitriangular family times a diagonal one. -/
theorem hasTriangularLimit_mul_diagonal {N : α → Matrix (Fin m) (Fin m) ℝ} {δ : α → Fin m → ℝ}
    {r U : Matrix (Fin m) (Fin m) ℝ} (hN : ∀ᶠ a in l, (N a).BlockTriangular id ∧ ∀ i, N a i i = 1)
    (hδ : ∀ᶠ a in l, ∀ i, δ a i ≠ 0)
    (hU : ∀ i j, i < j → Tendsto (fun a => N a i j) l (𝓝 (U i j)))
    (hr : ∀ i j, i < j → Tendsto (fun a => δ a i / δ a j) l (𝓝 (r i j))) :
    HasTriangularLimit l (fun a => N a * Matrix.diagonal (δ a)) r U := by
  refine ⟨?_, ?_, fun i j h => ?_, fun i j h => ?_⟩
  · filter_upwards [hN] with a ha
    exact ha.1.mul (Matrix.blockTriangular_diagonal _)
  · filter_upwards [hN, hδ] with a ha hd i
    rw [Matrix.mul_diagonal, ha.2, one_mul]
    exact hd i
  · refine (hr i j h).congr' ?_
    filter_upwards [hN] with a ha
    simp [Matrix.mul_diagonal, ha.2]
  · refine (hU i j h).congr' ?_
    filter_upwards [hN, hδ] with a ha hd
    simp [Matrix.mul_diagonal, ha.2, hd j]

/-- The inverse, from the rows divided by their diagonal entries. -/
theorem hasTriangularLimit_inv {A : α → Matrix (Fin m) (Fin m) ℝ}
    {r N : Matrix (Fin m) (Fin m) ℝ} (hA : ∀ᶠ a in l, (A a).BlockTriangular id)
    (hne : ∀ᶠ a in l, ∀ i, A a i i ≠ 0)
    (hr : ∀ i j, i < j → Tendsto (fun a => A a j j / A a i i) l (𝓝 (r i j)))
    (hN : ∀ i j, i < j → Tendsto (fun a => A a i j / A a i i) l (𝓝 (N i j))) :
    HasTriangularLimit l (fun a => (A a)⁻¹) r (unitUpper N)⁻¹ := by
  set D := fun a => Matrix.diagonal fun i : Fin m => (A a i i)⁻¹
  have hlim : Tendsto (fun a => D a * A a) l (𝓝 (unitUpper N)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    simp only [D, unitUpper, Matrix.diagonal_mul, Matrix.of_apply, ← div_eq_inv_mul]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [if_neg h.ne, if_pos h]
      exact hN i j h
    · rw [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hne] with a ha using (div_self (ha i)).symm
    · rw [if_neg h.ne', if_neg h.not_gt]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hA] with a ha
      rw [ha (show (id j : Fin m) < id i from h), zero_div]
  have hunit : ∀ᶠ a in l, (D a * A a).BlockTriangular id ∧ ∀ i, (D a * A a) i i = 1 := by
    filter_upwards [hA, hne] with a ha hd
    refine ⟨(Matrix.blockTriangular_diagonal _).mul ha, fun i => ?_⟩
    simp [D, Matrix.diagonal_mul, hd i]
  have hinv : ∀ᶠ a in l, (D a * A a)⁻¹.BlockTriangular id ∧ ∀ i, (D a * A a)⁻¹ i i = 1 := by
    filter_upwards [hunit] with a ha
    have hdet : IsUnit (D a * A a).det := by
      rw [Matrix.det_of_isUpperTriangular ha.1, Finset.prod_eq_one fun i _ => ha.2 i]
      exact isUnit_one
    have := (D a * A a).invertibleOfIsUnitDet hdet
    have hb := Matrix.blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨hb, fun i => ?_⟩
    have h := congrFun₂ (Matrix.nonsing_inv_mul _ hdet) i i
    rwa [mul_apply_self_of_isUpperTriangular hb ha.1, ha.2, mul_one, Matrix.one_apply_eq] at h
  have hlim' : Tendsto (fun a => (D a * A a)⁻¹) l (𝓝 (unitUpper N)⁻¹) := by
    refine (continuousAt_matrix_inv _ ?_).tendsto.comp hlim
    rw [det_unitUpper, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have h := hasTriangularLimit_mul_diagonal (r := r) (δ := fun a i => (A a i i)⁻¹) hinv
    (hne.mono fun a ha i => inv_ne_zero (ha i))
    (fun i j _ => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim' i) j)
    fun i j hij => (hr i j hij).congr fun a => by rw [inv_div_inv]
  have e : ∀ᶠ a in l, (D a * A a)⁻¹ * D a = (A a)⁻¹ := by
    filter_upwards [hne] with a ha
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul, Matrix.mul_one]
    simp [D, Matrix.det_diagonal, Finset.prod_eq_zero_iff, ha]
  exact h.congr_family e

end GarsideBaxter.DonaldsonThomas
