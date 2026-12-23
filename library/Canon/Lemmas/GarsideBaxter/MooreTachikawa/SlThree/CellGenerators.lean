/-
The cell coordinates generate the functions on the trinion of SL₃ where the corner is invertible.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PairGenerators
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The quadrics on the cell of the trinion of `SL₃`

Where the entry `t` at `(0, 0, 0)` of the tensor is invertible the quadrics express every other
coordinate, one linear step each, by `t⁻¹` and the twenty-two coordinates of the cell.

## Main definitions

* `SlThree.Triple.IsCellData`: the coordinates of the cell, with the corners of all three moments,
  lie in a subalgebra.

## Main results

* `SlThree.Triple.IsCellData.mem`: then all coordinates lie in it.
-/

open Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

namespace Triple

variable {B : Type*} [CommRing B]

/-- The sign of the cofactor of an entry of a square of size two. -/
def cofactorSign (i : Fin 2) : B :=
  if i = 0 then 1 else -1

namespace Relations

variable {x : Triple B}

/-- The moments of two legs act alike on the tensor. -/
theorem sum_moment_mul_tensor (hx : x.Relations) (i j k : Fin 3) :
    ∑ m, x.moment 0 i m * x.tensor m j k = ∑ m, x.moment 2 k m * x.tensor i j m := by
  have h := congrFun (congrFun (hx.moment_mul_slice (Pi.single k 1)) i) j
  simp only [mul_apply, slice, of_apply, dotProduct_single, mul_one] at h
  rw [h]
  simp only [mulVec_single_one, col_apply, transpose_apply, dotProduct]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- The tensor and the cotensor joined at the middle leg. -/
theorem sum_tensor_mul_cotensor (hx : x.Relations) (i i' k k' : Fin 3) :
    2 * ∑ j, x.tensor i j k * x.cotensor i' j k' =
      (if k = k' ∧ i = i' then (x.moment 0 * x.moment 0).trace else 0) -
        2 * ((if k = k' then (x.moment 0 * x.moment 0) i i' else 0) +
          x.moment 2 k k' * x.moment 0 i i' +
          if i = i' then (x.moment 2 * x.moment 2) k k' else 0) := by
  have h := congrFun (congrFun (hx.slice_mul_coslice (Pi.single k 1) (Pi.single k' 1)) i) i'
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, mul_apply, transpose_apply,
    slice, of_apply, dotProduct_single, mul_one, smul_eq_mul, mulVec_mulVec] at h
  rw [h]
  clear h
  simp only [mulVec_single_one, Pi.single_apply, one_apply, mul_apply]
  split_ifs <;> simp_all [mul_apply]

/-- A cofactor of a slice of the tensor. -/
theorem slice_cofactor (hx : x.Relations) (α : Fin 3 → B) (i j : Fin 2) :
    slice x.tensor α 0 0 * slice x.tensor α i.succ j.succ -
        slice x.tensor α 0 j.succ * slice x.tensor α i.succ 0 =
      cofactorSign i * cofactorSign j *
        slice x.cotensor (α ⨯₃ ((x.moment 2)ᵀ *ᵥ α)) i.rev.succ j.rev.succ := by
  rw [← hx.adjugate_slice α, adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp [cofactorSign, transpose_apply] <;> ring

/-- The determinant of a slice of the cotensor away from the index `0`. -/
theorem coslice_cofactor (hx : x.Relations) (v : Fin 3 → B) :
    slice x.cotensor v 1 1 * slice x.cotensor v 2 2 -
        slice x.cotensor v 1 2 * slice x.cotensor v 2 1 =
      x.tensor 0 0 ⬝ᵥ (v ⨯₃ (x.moment 2 *ᵥ v)) := by
  have h := congrFun (congrFun (hx.adjugate_coslice v) 0) 0
  simp only [slice, adjugate_fin_three, transpose_apply, of_apply, cons_val_zero] at h
  simpa [slice] using h

end Relations

/-- The coordinates of the cell, and the corners of the three moments, lie in the subalgebra. -/
structure IsCellData [Algebra ℂ B] (S : Subalgebra ℂ B) (x : Triple B) : Prop where
  /-- The corner of the tensor. -/
  corner : x.tensor 0 0 0 ∈ S
  /-- An entry next to it in the first leg. -/
  first : ∀ i : Fin 2, x.tensor i.succ 0 0 ∈ S
  /-- An entry next to it in the second leg. -/
  second : ∀ i : Fin 2, x.tensor 0 i.succ 0 ∈ S
  /-- An entry next to it in the third leg. -/
  third : ∀ i : Fin 2, x.tensor 0 0 i.succ ∈ S
  /-- The first rows of the moments. -/
  row : ∀ l i, x.moment l 0 i ∈ S
  /-- The cotensor away from the index `0`. -/
  inner : ∀ i j k : Fin 2, x.cotensor i.succ j.succ k.succ ∈ S

namespace IsCellData

variable [Algebra ℂ B] {S : Subalgebra ℂ B} {x : Triple B} {r : B}

/-- The data of the triple with the first leg moved last. -/
theorem rotLast (hd : IsCellData S x) : IsCellData S x.rotLast where
  corner := hd.corner
  first := hd.second
  second := hd.third
  third := hd.first
  row l i := by fin_cases l <;> exact hd.row _ i
  inner i j k := hd.inner k i j

variable (hr : r * x.tensor 0 0 0 = 1) (hrS : r ∈ S)
include hr hrS

/-- The corner of the moment of the third leg, from that of the first. -/
theorem corner_moment_mem (hx : x.Relations) (ht : x.tensor 0 0 0 ∈ S)
    (h₁ : ∀ i : Fin 2, x.tensor i.succ 0 0 ∈ S) (h₃ : ∀ i : Fin 2, x.tensor 0 0 i.succ ∈ S)
    (hu : ∀ l (i : Fin 2), x.moment l 0 i.succ ∈ S) (h0 : x.moment 0 0 0 ∈ S) :
    x.moment 2 0 0 ∈ S := by
  refine mem_of_mul_mem hr hrS ?_
  have h := hx.sum_moment_mul_tensor 0 0 0
  simp only [Fin.sum_univ_three] at h
  rw [show x.tensor 0 0 0 * x.moment 2 0 0 = x.moment 0 0 0 * x.tensor 0 0 0 +
    x.moment 0 0 1 * x.tensor 1 0 0 + x.moment 0 0 2 * x.tensor 2 0 0 -
      x.moment 2 0 1 * x.tensor 0 0 1 - x.moment 2 0 2 * x.tensor 0 0 2 by linear_combination -h]
  exact sub_mem (sub_mem (add_mem (add_mem (mul_mem h0 ht) (mul_mem (hu 0 0) (h₁ 0)))
    (mul_mem (hu 0 1) (h₁ 1))) (mul_mem (hu 2 0) (h₃ 0))) (mul_mem (hu 2 1) (h₃ 1))

/-- The moment of the third leg away from its first row and column. -/
theorem block_mem (hx : x.Relations) (hd : IsCellData S x) (i j : Fin 2) :
    x.moment 2 i.succ j.succ ∈ S := by
  have hz : ∀ (i j : Fin 2) (k : Fin 2), x.cotensor i.succ j.succ k.succ ∈ S := hd.inner
  have hP : ∀ v : Fin 3 → B, v 0 = 0 → (∀ k, v k ∈ S) →
      x.tensor 0 0 ⬝ᵥ (v ⨯₃ (x.moment 2 *ᵥ v)) ∈ S := fun v hv0 hv ↦ by
    rw [← hx.coslice_cofactor v]
    simp only [slice, of_apply, dotProduct, Fin.sum_univ_three, hv0, mul_zero, zero_add]
    exact sub_mem (mul_mem (add_mem (mul_mem (hz 0 0 0) (hv 1)) (mul_mem (hz 0 0 1) (hv 2)))
        (add_mem (mul_mem (hz 1 1 0) (hv 1)) (mul_mem (hz 1 1 1) (hv 2))))
      (mul_mem (add_mem (mul_mem (hz 0 1 0) (hv 1)) (mul_mem (hz 0 1 1) (hv 2)))
        (add_mem (mul_mem (hz 1 0 0) (hv 1)) (mul_mem (hz 1 0 1) (hv 2))))
  have h1 := hP ![0, 1, 0] rfl (by intro k; fin_cases k <;> simp)
  have h2 := hP ![0, 0, 1] rfl (by intro k; fin_cases k <;> simp)
  have h3 := hP ![0, 1, 1] rfl (by intro k; fin_cases k <;> simp)
  simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three] at h1 h2 h3
  have q1 : x.tensor 0 0 1 ∈ S := hd.third 0
  have q2 : x.tensor 0 0 2 ∈ S := hd.third 1
  have u1 : x.moment 2 0 1 ∈ S := hd.row 2 1
  have u2 : x.moment 2 0 2 ∈ S := hd.row 2 2
  have hc21 : x.moment 2 2 1 ∈ S := mem_of_mul_mem hr hrS <| by
    convert add_mem h1 (mul_mem q2 u1) using 1; ring
  have hc12 : x.moment 2 1 2 ∈ S := mem_of_mul_mem hr hrS <| by
    convert sub_mem (mul_mem q1 u2) h2 using 1; ring
  have hdiff : x.moment 2 2 2 - x.moment 2 1 1 ∈ S := mem_of_mul_mem hr hrS <| by
    convert sub_mem (add_mem (sub_mem (sub_mem h3 h1) h2) (mul_mem q2 u2))
      (mul_mem q1 u1) using 1; ring
  have hsum : x.moment 2 1 1 + x.moment 2 2 2 ∈ S := by
    have h := hx.trace_moment 2
    rw [trace_fin_three] at h
    rw [show x.moment 2 1 1 + x.moment 2 2 2 = -x.moment 2 0 0 by linear_combination h]
    exact neg_mem (hd.row 2 0)
  fin_cases i <;> fin_cases j
  · exact mem_of_two_mul (by convert sub_mem hsum hdiff using 1; simp; ring)
  · exact hc12
  · exact hc21
  · exact mem_of_two_mul (by convert add_mem hsum hdiff using 1; simp; ring)

/-- The first column of the moment of the first leg. -/
theorem column_mem (hx : x.Relations) (hd : IsCellData S x)
    (hblock : ∀ i j : Fin 2, x.moment 0 i.succ j.succ ∈ S)
    (hQ : ∀ i k : Fin 2, x.tensor i.succ 0 k.succ ∈ S) (i : Fin 2) :
    x.moment 0 i.succ 0 ∈ S := by
  refine mem_of_mul_mem hr hrS ?_
  have h := hx.sum_moment_mul_tensor i.succ 0 0
  simp only [Fin.sum_univ_three] at h
  rw [show x.tensor 0 0 0 * x.moment 0 i.succ 0 = x.moment 2 0 0 * x.tensor i.succ 0 0 +
    x.moment 2 0 1 * x.tensor i.succ 0 1 + x.moment 2 0 2 * x.tensor i.succ 0 2 -
      x.moment 0 i.succ 1 * x.tensor 1 0 0 - x.moment 0 i.succ 2 * x.tensor 2 0 0 by
    linear_combination h]
  exact sub_mem (sub_mem (add_mem (add_mem (mul_mem (hd.row 2 0) (hd.first i))
    (mul_mem (hd.row 2 1) (hQ i 0))) (mul_mem (hd.row 2 2) (hQ i 1)))
    (mul_mem (hblock i 0) (hd.first 0))) (mul_mem (hblock i 1) (hd.first 1))

/-- The entries of the tensor whose third index is `0`. -/
theorem tensor_zero_mem (hx : x.Relations) (hd : IsCellData S x) (i j : Fin 2) :
    x.tensor i.succ j.succ 0 ∈ S := by
  refine mem_of_mul_mem hr hrS ?_
  have h := hx.slice_cofactor (Pi.single 0 1) i j
  simp [slice, cross_apply, dotProduct, Fin.sum_univ_three, Pi.single_apply] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  refine add_mem (mul_mem ?_ ?_) (mul_mem (hd.second j) (hd.first i))
  · unfold cofactorSign; split_ifs <;>
      first
        | exact mul_mem (one_mem S) (one_mem S)
        | exact mul_mem (one_mem S) (neg_mem (one_mem S))
        | exact mul_mem (neg_mem (one_mem S)) (one_mem S)
        | exact mul_mem (neg_mem (one_mem S)) (neg_mem (one_mem S))
  · exact add_mem (neg_mem (mul_mem (hd.inner _ _ 0) (hd.row 2 2)))
      (mul_mem (hd.inner _ _ 1) (hd.row 2 1))

/-- The entries of the cotensor whose middle index is `0`. -/
theorem cotensor_middle_mem (hx : x.Relations) (hd : IsCellData S x) (i k : Fin 2) :
    x.cotensor i.succ 0 k.succ ∈ S := by
  refine mem_of_mul_mem hr hrS (mem_of_two_mul ?_)
  have h := hx.sum_tensor_mul_cotensor 0 i.succ 0 k.succ
  simp only [(Fin.succ_ne_zero i).symm, (Fin.succ_ne_zero k).symm, and_self, if_false,
    Fin.sum_univ_three, zero_add, add_zero, zero_sub] at h
  rw [show 2 * (x.tensor 0 0 0 * x.cotensor i.succ 0 k.succ) = -(2 * (x.moment 2 0 k.succ *
    x.moment 0 0 i.succ + x.tensor 0 1 0 * x.cotensor i.succ 1 k.succ +
      x.tensor 0 2 0 * x.cotensor i.succ 2 k.succ)) by linear_combination h]
  rw [two_mul]
  have : x.moment 2 0 k.succ * x.moment 0 0 i.succ + x.tensor 0 1 0 * x.cotensor i.succ 1 k.succ +
      x.tensor 0 2 0 * x.cotensor i.succ 2 k.succ ∈ S :=
    add_mem (add_mem (mul_mem (hd.row 2 _) (hd.row 0 _))
      (mul_mem (hd.second 0) (hd.inner i 0 k))) (mul_mem (hd.second 1) (hd.inner i 1 k))
  exact neg_mem (add_mem this this)

/-- The entries of the cotensor with two indices `0`, the first one not, and its corner. -/
theorem cotensor_outer_mem (hx : x.Relations) (hd : IsCellData S x)
    (hm : ∀ l i j, x.moment l i j ∈ S)
    (hP : ∀ i j : Fin 2, x.cotensor i.succ j.succ 0 ∈ S) (i : Fin 2) :
    x.cotensor i.succ 0 0 ∈ S := by
  refine mem_of_mul_mem hr hrS (mem_of_two_mul ?_)
  have h := hx.sum_tensor_mul_cotensor 0 i.succ 0 0
  simp only [(Fin.succ_ne_zero i).symm, and_false, if_false, if_true, Fin.sum_univ_three,
    add_zero, zero_sub, mul_apply] at h
  rw [show 2 * (x.tensor 0 0 0 * x.cotensor i.succ 0 0) = -(2 * (x.moment 0 0 0 *
    x.moment 0 0 i.succ + x.moment 0 0 1 * x.moment 0 1 i.succ + x.moment 0 0 2 *
    x.moment 0 2 i.succ + x.moment 2 0 0 * x.moment 0 0 i.succ +
      x.tensor 0 1 0 * x.cotensor i.succ 1 0 + x.tensor 0 2 0 * x.cotensor i.succ 2 0)) by
    linear_combination h]
  rw [two_mul]
  have : x.moment 0 0 0 * x.moment 0 0 i.succ + x.moment 0 0 1 * x.moment 0 1 i.succ +
      x.moment 0 0 2 * x.moment 0 2 i.succ + x.moment 2 0 0 * x.moment 0 0 i.succ +
      x.tensor 0 1 0 * x.cotensor i.succ 1 0 + x.tensor 0 2 0 * x.cotensor i.succ 2 0 ∈ S :=
    add_mem (add_mem (add_mem (add_mem (add_mem (mul_mem (hm ..) (hm ..))
      (mul_mem (hm ..) (hm ..))) (mul_mem (hm ..) (hm ..))) (mul_mem (hm ..) (hm ..)))
      (mul_mem (hd.second 0) (hP i 0))) (mul_mem (hd.second 1) (hP i 1))
  exact neg_mem (add_mem this this)

/-- The corner of the cotensor. -/
theorem cotensor_corner_mem (hx : x.Relations) (hd : IsCellData S x)
    (hm : ∀ l i j, x.moment l i j ∈ S) (hP : ∀ j : Fin 2, x.cotensor 0 j.succ 0 ∈ S) :
    x.cotensor 0 0 0 ∈ S := by
  refine mem_of_mul_mem hr hrS (mem_of_two_mul ?_)
  have h := hx.sum_tensor_mul_cotensor 0 0 0 0
  simp only [and_self, if_true] at h
  rw [show 2 * (x.tensor 0 0 0 * x.cotensor 0 0 0) = (x.moment 0 * x.moment 0).trace -
    2 * ((x.moment 0 * x.moment 0) 0 0 + x.moment 2 0 0 * x.moment 0 0 0 +
      (x.moment 2 * x.moment 2) 0 0 + x.tensor 0 1 0 * x.cotensor 0 1 0 +
      x.tensor 0 2 0 * x.cotensor 0 2 0) by
    simp only [Fin.sum_univ_three] at h; linear_combination h]
  have hsq : ∀ l i j, (x.moment l * x.moment l) i j ∈ S := fun l i j ↦ by
    rw [mul_apply]; exact sum_mem fun m _ ↦ mul_mem (hm ..) (hm ..)
  rw [two_mul]
  have := add_mem (add_mem (add_mem (add_mem (hsq 0 0 0) (mul_mem (hm 2 0 0) (hm 0 0 0)))
    (hsq 2 0 0)) (mul_mem (hd.second 0) (hP 0))) (mul_mem (hd.second 1) (hP 1))
  exact sub_mem (sum_mem fun i _ ↦ hsq 0 i i) (add_mem this this)

/-- The entries of the tensor with no index `0`. -/
theorem tensor_inner_mem (hx : x.Relations) (hd : IsCellData S x)
    (hm : ∀ i j, x.moment 2 i j ∈ S)
    (hQ : ∀ i j : Fin 2, x.tensor i.succ j.succ 0 ∈ S ∧ x.tensor i.succ 0 j.succ ∈ S ∧
      x.tensor 0 i.succ j.succ ∈ S)
    (hP : ∀ i j : Fin 2, x.cotensor i.succ j.succ 0 ∈ S) (i j k : Fin 2) :
    x.tensor i.succ j.succ k.succ ∈ S := by
  refine mem_of_mul_mem hr hrS ?_
  have hw : ∀ α : Fin 3 → B, (∀ m, α m ∈ S) →
      cofactorSign i * cofactorSign j *
        slice x.cotensor (α ⨯₃ ((x.moment 2)ᵀ *ᵥ α)) i.rev.succ j.rev.succ ∈ S := fun α hα ↦ by
    have hv : ∀ m, ((x.moment 2)ᵀ *ᵥ α) m ∈ S := fun m ↦ by
      simp only [mulVec, dotProduct, transpose_apply]
      exact sum_mem fun n _ ↦ mul_mem (hm n m) (hα n)
    simp only [slice, of_apply, dotProduct]
    refine mul_mem (mul_mem ?_ ?_) (sum_mem fun m _ ↦ mul_mem ?_ ?_)
    · unfold cofactorSign; split_ifs
      exacts [one_mem S, neg_mem (one_mem S)]
    · unfold cofactorSign; split_ifs
      exacts [one_mem S, neg_mem (one_mem S)]
    · exact Fin.cases (hP _ _) (hd.inner _ _) m
    · fin_cases m <;> simp only [cross_apply, cons_val, Fin.reduceFinMk, Fin.zero_eta] <;>
        exact sub_mem (mul_mem (hα _) (hv _)) (mul_mem (hα _) (hv _))
  have hs : ∀ (c : B), c ∈ S → ∀ m, (Pi.single 0 1 + Pi.single k.succ c : Fin 3 → B) m ∈ S := by
    intro c hc m
    refine add_mem ?_ ?_ <;> rw [Pi.single_apply] <;> split_ifs <;>
      first | exact one_mem S | exact zero_mem S | exact hc
  have h1 := hw _ (hs 1 (one_mem S))
  have h2 := hw _ (hs (-1) (neg_mem (one_mem S)))
  rw [← hx.slice_cofactor] at h1 h2
  simp only [slice, of_apply, dotProduct_add, dotProduct_single, mul_one, mul_neg] at h1 h2
  refine mem_of_two_mul ?_
  convert add_mem (sub_mem h1 h2) (add_mem
    (sub_mem (add_mem (mul_mem (hd.second j) (hQ i k).2.1) (mul_mem (hQ j k).2.2 (hd.first i)))
      (mul_mem (hd.third k) (hQ i j).1))
    (sub_mem (add_mem (mul_mem (hd.second j) (hQ i k).2.1) (mul_mem (hQ j k).2.2 (hd.first i)))
      (mul_mem (hd.third k) (hQ i j).1))) using 1
  ring

omit hr hrS

/-- All coordinates lie in a subalgebra that contains those of the cell and the inverse of the
corner. -/
theorem mem (hx : x.Relations) (hx' : x.rotLast.Relations) (hx'' : x.rotLast.rotLast.Relations)
    (hr : r * x.tensor 0 0 0 = 1) (hrS : r ∈ S) (hd : IsCellData S x) :
    (∀ l i j, x.moment l i j ∈ S) ∧ (∀ i j k, x.tensor i j k ∈ S) ∧
      ∀ i j k, x.cotensor i j k ∈ S := by
  have hd' := hd.rotLast
  have hd'' := hd'.rotLast
  have hr' : r * x.rotLast.tensor 0 0 0 = 1 := hr
  have hr'' : r * x.rotLast.rotLast.tensor 0 0 0 = 1 := hr
  have hblock : ∀ l, ∀ i j : Fin 2, x.moment l i.succ j.succ ∈ S := by
    intro l
    fin_cases l
    · exact block_mem hr' hrS hx' hd'
    · exact block_mem hr'' hrS hx'' hd''
    · exact block_mem hr hrS hx hd
  have hQ : ∀ i j : Fin 2, x.tensor i.succ j.succ 0 ∈ S ∧ x.tensor i.succ 0 j.succ ∈ S ∧
      x.tensor 0 i.succ j.succ ∈ S := fun i j ↦
    ⟨tensor_zero_mem hr hrS hx hd i j, tensor_zero_mem hr'' hrS hx'' hd'' j i,
      tensor_zero_mem hr' hrS hx' hd' i j⟩
  have hm : ∀ l i j, x.moment l i j ∈ S := by
    have hcol : ∀ l, ∀ i : Fin 2, x.moment l i.succ 0 ∈ S := by
      intro l
      fin_cases l
      · exact column_mem hr hrS hx hd (hblock 0) fun i k ↦ (hQ i k).2.1
      · exact column_mem hr' hrS hx' hd' (hblock 1) fun i k ↦ (hQ k i).1
      · exact column_mem hr'' hrS hx'' hd'' (hblock 2) fun i k ↦ (hQ k i).2.2
    intro l i
    induction i using Fin.cases with
    | zero => exact hd.row l
    | succ i => intro j; exact Fin.cases (hcol l i) (hblock l i) j
  have hP : ∀ i j : Fin 2, x.cotensor i.succ j.succ 0 ∈ S ∧ x.cotensor i.succ 0 j.succ ∈ S ∧
      x.cotensor 0 i.succ j.succ ∈ S := fun i j ↦
    ⟨cotensor_middle_mem hr' hrS hx' hd' j i, cotensor_middle_mem hr hrS hx hd i j,
      cotensor_middle_mem hr'' hrS hx'' hd'' j i⟩
  have hP1 : ∀ i : Fin 2, x.cotensor i.succ 0 0 ∈ S ∧ x.cotensor 0 i.succ 0 ∈ S ∧
      x.cotensor 0 0 i.succ ∈ S := fun i ↦
    ⟨cotensor_outer_mem hr hrS hx hd hm (fun i j ↦ (hP i j).1) i,
      cotensor_outer_mem hr' hrS hx' hd' (fun l ↦ by fin_cases l <;> exact hm _)
        (fun i j ↦ (hP i j).2.2) i,
      cotensor_outer_mem hr'' hrS hx'' hd'' (fun l ↦ by fin_cases l <;> exact hm _)
        (fun i j ↦ (hP j i).2.1) i⟩
  refine ⟨hm, fun i j k ↦ ?_, fun i j k ↦ ?_⟩
  · induction i using Fin.cases <;> induction j using Fin.cases <;> induction k using Fin.cases <;>
      first
        | exact hd.corner | exact hd.first _ | exact hd.second _ | exact hd.third _
        | exact (hQ _ _).1 | exact (hQ _ _).2.1 | exact (hQ _ _).2.2
        | exact tensor_inner_mem hr hrS hx hd (hm 2) hQ (fun i j ↦ (hP i j).1) _ _ _
  · induction i using Fin.cases <;> induction j using Fin.cases <;> induction k using Fin.cases <;>
      first
        | exact cotensor_corner_mem hr hrS hx hd hm (fun j ↦ (hP1 j).2.1)
        | exact (hP1 _).1 | exact (hP1 _).2.1 | exact (hP1 _).2.2
        | exact (hP _ _).1 | exact (hP _ _).2.1 | exact (hP _ _).2.2 | exact hd.inner _ _ _

end IsCellData

end Triple

end GarsideBaxter.MooreTachikawa.SlThree
