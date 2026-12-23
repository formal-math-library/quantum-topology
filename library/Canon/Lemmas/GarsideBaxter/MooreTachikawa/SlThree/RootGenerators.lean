/-
The coordinates of the root cell generate the functions on the trinion of SL₃ where `t` is
invertible.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellGenerators

/-!
# The quadrics on the root cell of the trinion of `SL₃`

Let `t` be the entry `(0, 2)` of the third moment, `A` the slice of the tensor at the index `0`
of the third leg and `B` the slice of the cotensor at the index `2`.  The quadrics give the first
two moments by `A Bᵀ` and `Aᵀ B` and the entries `(2, 1)`, `(1, 0)` of the third by the
determinants of `A` and `B`.  So where `t` is invertible `t⁻¹` and the twenty-two coordinates of
the root cell give all coordinates.

## Main definitions

* `SlThree.Triple.IsRootData`: the coordinates of the root cell lie in a subalgebra.

## Main results

* `SlThree.Triple.IsRootData.mem`: then all coordinates lie in it.
* `SlThree.Triple.Relations.moment_eq_of_root`: the moments are determined by the products and
  determinants of the two slices.
-/

open Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree.Triple

variable {B : Type*} [CommRing B] [Algebra ℂ B] {x y : Triple B}

/-- The slice of the tensor at the index `0` of the third leg. -/
def rootSlice (x : Triple B) : Matrix (Fin 3) (Fin 3) B :=
  .of fun i j ↦ x.tensor i j 0

/-- The slice of the cotensor at the index `2` of the third leg. -/
def rootCoslice (x : Triple B) : Matrix (Fin 3) (Fin 3) B :=
  .of fun i j ↦ x.cotensor i j 2

/-- The entry of the square of the third moment at `(0, 2)`. -/
def rootSquare (x : Triple B) : B :=
  x.moment 2 0 2 * (x.moment 2 0 0 + x.moment 2 2 2) + x.moment 2 0 1 * x.moment 2 1 2

omit [Algebra ℂ B] in
/-- The slice at the first unit vector. -/
theorem slice_tensor_single_zero (x : Triple B) :
    slice x.tensor (Pi.single 0 1) = x.rootSlice := by
  ext i j; simp [slice, rootSlice]

omit [Algebra ℂ B] in
/-- The slice of the cotensor at the last unit vector. -/
theorem slice_cotensor_single_two (x : Triple B) :
    slice x.cotensor (Pi.single 2 1) = x.rootCoslice := by
  ext i j; simp [slice, rootCoslice]

omit [Algebra ℂ B] in
/-- The square of the third moment at `(0, 2)`. -/
theorem sq_moment_zero_two (x : Triple B) :
    (x.moment 2 * x.moment 2) 0 2 = x.rootSquare := by
  simp [mul_apply, Fin.sum_univ_three, rootSquare]; ring

namespace Relations

variable (hx : x.Relations)
include hx

/-- The determinant of a slice of the cotensor. -/
theorem det_coslice (v : Fin 3 → B) :
    (slice x.cotensor v).det =
      -((v ⨯₃ (x.moment 2 *ᵥ v)) ⬝ᵥ x.moment 2 *ᵥ x.moment 2 *ᵥ v) := by
  refine two_mul_cancel ?_
  set w := v ⨯₃ (x.moment 2 *ᵥ v)
  have h := hx.slice_mul_coslice w v
  rw [← hx.adjugate_coslice, ← transpose_mul, mul_adjugate] at h
  rw [show w ⬝ᵥ v = 0 by rw [dotProduct_comm]; exact dot_self_cross _ _,
    show w ⬝ᵥ x.moment 2 *ᵥ v = 0 by rw [dotProduct_comm]; exact dot_cross_self _ _] at h
  simpa using congrFun (congrFun h 0) 0

/-- The first moment by the two slices. -/
theorem rootSlice_mul_transpose :
    x.rootSlice * x.rootCosliceᵀ = -(x.rootSquare • 1 + x.moment 2 0 2 • x.moment 0) := by
  ext i i'
  refine two_mul_cancel ?_
  rw [← sq_moment_zero_two x]
  have h := hx.sum_tensor_mul_cotensor i i' 0 2
  simp only [show (0 : Fin 3) ≠ 2 by decide, false_and, if_false] at h
  simp only [mul_apply, rootSlice, rootCoslice, transpose_apply, of_apply, Matrix.neg_apply,
    Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h ⊢
  linear_combination h

omit hx in
/-- The second moment by the two slices. -/
theorem transpose_rootSlice_mul (hx'' : x.rotLast.rotLast.Relations) :
    x.rootSliceᵀ * x.rootCoslice = -(x.rootSquare • 1 + x.moment 2 0 2 • x.moment 1) := by
  ext j j'
  refine two_mul_cancel ?_
  rw [← sq_moment_zero_two x]
  have h := hx''.sum_tensor_mul_cotensor 0 2 j j'
  simp only [show (0 : Fin 3) ≠ 2 by decide, and_false, if_false, rotLast,
    cons_val] at h
  simp only [mul_apply, rootSlice, rootCoslice, transpose_apply, of_apply, Matrix.neg_apply,
    Matrix.add_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h ⊢
  linear_combination h

/-- Three times the entry `(0, 2)` of the square, by the two slices. -/
theorem three_mul_rootSquare :
    3 * x.rootSquare = -∑ i, ∑ j, x.tensor i j 0 * x.cotensor i j 2 := by
  have h := congrArg Matrix.trace hx.rootSlice_mul_transpose
  rw [trace_neg, trace_add, trace_smul, trace_smul, hx.trace_moment 0] at h
  simp [Matrix.trace, mul_apply, rootSlice, rootCoslice, Fin.sum_univ_three] at h ⊢
  linear_combination h

/-- The determinant of the slice of the tensor. -/
theorem det_rootSlice : x.rootSlice.det =
    x.moment 2 0 2 ^ 2 * x.moment 2 2 1 + x.moment 2 0 1 * x.moment 2 0 2 *
      (x.moment 2 0 0 + x.moment 2 1 1) - x.moment 2 0 1 * x.rootSquare := by
  rw [← slice_tensor_single_zero, hx.det_slice]
  simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, rootSquare, Pi.single_apply]
  ring

/-- The determinant of the slice of the cotensor. -/
theorem det_rootCoslice : x.rootCoslice.det =
    x.moment 2 1 2 * x.rootSquare - x.moment 2 0 2 ^ 2 * x.moment 2 1 0 -
      x.moment 2 0 2 * x.moment 2 1 2 * (x.moment 2 1 1 + x.moment 2 2 2) := by
  rw [← slice_cotensor_single_two, hx.det_coslice]
  simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, rootSquare, Pi.single_apply]
  ring

omit [Algebra ℂ B] in
/-- The entry `(2, 0)` of the third moment. -/
theorem two_mul_corner_mul : 2 * (x.moment 2 0 2 * x.moment 2 2 0) =
    (x.moment 0 * x.moment 0).trace - x.moment 2 0 0 ^ 2 - x.moment 2 1 1 ^ 2 -
      x.moment 2 2 2 ^ 2 - 2 * (x.moment 2 0 1 * x.moment 2 1 0) -
      2 * (x.moment 2 1 2 * x.moment 2 2 1) := by
  rw [← hx.trace_sq_moment 2]
  simp [Matrix.trace, mul_apply, Fin.sum_univ_three]
  ring

/-- The moments are determined by `t`, the other three entries and the products and
determinants of the two slices. -/
theorem moment_eq_of_root (hy : y.Relations) (hx'' : x.rotLast.rotLast.Relations)
    (hy'' : y.rotLast.rotLast.Relations) (ht : IsUnit (x.moment 2 0 2))
    (h02 : x.moment 2 0 2 = y.moment 2 0 2) (h01 : x.moment 2 0 1 = y.moment 2 0 1)
    (h12 : x.moment 2 1 2 = y.moment 2 1 2)
    (hh : x.moment 2 0 0 - x.moment 2 2 2 = y.moment 2 0 0 - y.moment 2 2 2)
    (h₀ : x.rootSlice * x.rootCosliceᵀ = y.rootSlice * y.rootCosliceᵀ)
    (h₁ : x.rootSliceᵀ * x.rootCoslice = y.rootSliceᵀ * y.rootCoslice)
    (hA : x.rootSlice.det = y.rootSlice.det) (hB : x.rootCoslice.det = y.rootCoslice.det) :
    x.moment = y.moment := by
  have h3 : IsUnit (3 : B) := by
    simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.2 (three_ne_zero (α := ℂ))).map (algebraMap ℂ B)
  have hq : x.rootSquare = y.rootSquare := h3.mul_left_cancel <| by
    have h := congrArg Matrix.trace h₀
    rw [hx.three_mul_rootSquare, hy.three_mul_rootSquare]
    simp [Matrix.trace, mul_apply, rootSlice, rootCoslice, Fin.sum_univ_three] at h ⊢
    linear_combination -h
  have hs : x.moment 2 0 0 + x.moment 2 2 2 = y.moment 2 0 0 + y.moment 2 2 2 := by
    have h := hq
    simp only [rootSquare, ← h02, ← h01, ← h12, add_left_inj] at h
    exact ht.mul_left_cancel h
  have h00 : x.moment 2 0 0 = y.moment 2 0 0 := two_mul_cancel (by linear_combination hs + hh)
  have h22 : x.moment 2 2 2 = y.moment 2 2 2 := two_mul_cancel (by linear_combination hs - hh)
  have h11 : x.moment 2 1 1 = y.moment 2 1 1 := by
    have e := hx.trace_moment 2
    have e' := hy.trace_moment 2
    rw [trace_fin_three] at e e'
    linear_combination e - e' - h00 - h22
  have hm0 : x.moment 0 = y.moment 0 := ext fun i j ↦ ht.mul_left_cancel <| by
    have h := congrFun (congrFun h₀ i) j
    rw [hx.rootSlice_mul_transpose, hy.rootSlice_mul_transpose, ← hq, ← h02] at h
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    linear_combination -h
  have hm1 : x.moment 1 = y.moment 1 := ext fun i j ↦ ht.mul_left_cancel <| by
    have h := congrFun (congrFun h₁ i) j
    rw [transpose_rootSlice_mul hx'', transpose_rootSlice_mul hy'', ← hq, ← h02] at h
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    linear_combination -h
  have h21 : x.moment 2 2 1 = y.moment 2 2 1 := (ht.pow 2).mul_left_cancel <| by
    have h := hA
    rw [hx.det_rootSlice, hy.det_rootSlice, ← hq, ← h02, ← h01, ← h00, ← h11] at h
    linear_combination h
  have h10 : x.moment 2 1 0 = y.moment 2 1 0 := (ht.pow 2).mul_left_cancel <| by
    have h := hB
    rw [hx.det_rootCoslice, hy.det_rootCoslice, ← hq, ← h02, ← h12, ← h22, ← h11] at h
    linear_combination -h
  have h20 : x.moment 2 2 0 = y.moment 2 2 0 := ht.mul_left_cancel <| two_mul_cancel <| by
    have e := hy.two_mul_corner_mul
    rw [← hm0, ← h00, ← h11, ← h22, ← h01, ← h10, ← h12, ← h21, ← h02] at e
    linear_combination hx.two_mul_corner_mul - e
  funext l
  fin_cases l
  · exact hm0
  · exact hm1
  · ext i j
    fin_cases i <;> fin_cases j <;> assumption

end Relations

/-- The coordinates of the root cell lie in the subalgebra. -/
structure IsRootData (S : Subalgebra ℂ B) (x : Triple B) : Prop where
  /-- The entry `t`. -/
  corner : x.moment 2 0 2 ∈ S
  /-- The entry before it in the row. -/
  upper : x.moment 2 0 1 ∈ S
  /-- The entry below it in the column. -/
  lower : x.moment 2 1 2 ∈ S
  /-- The difference of the diagonal entries of its row and column. -/
  diff : x.moment 2 0 0 - x.moment 2 2 2 ∈ S
  /-- The slice of the tensor. -/
  tensor : ∀ i j, x.tensor i j 0 ∈ S
  /-- The slice of the cotensor. -/
  cotensor : ∀ i j, x.cotensor i j 2 ∈ S

namespace IsRootData

variable {S : Subalgebra ℂ B} {r : B}

variable (hr : r * x.moment 2 0 2 = 1) (hrS : r ∈ S)
include hr hrS

/-- The diagonal of the third moment and the entry `(0, 2)` of its square. -/
theorem diagonal_mem (hx : x.Relations) (hd : IsRootData S x) :
    x.rootSquare ∈ S ∧ ∀ i, x.moment 2 i i ∈ S := by
  have hq : x.rootSquare ∈ S := mem_of_three_mul <| by
    rw [hx.three_mul_rootSquare]
    exact neg_mem (sum_mem fun i _ ↦ sum_mem fun j _ ↦ mul_mem (hd.tensor i j) (hd.cotensor i j))
  have hs : x.moment 2 0 0 + x.moment 2 2 2 ∈ S := mem_of_mul_mem hr hrS <| by
    convert sub_mem hq (mul_mem hd.upper hd.lower) using 1
    simp [rootSquare]
  have h00 : x.moment 2 0 0 ∈ S := mem_of_two_mul <| by
    convert add_mem hs hd.diff using 1; ring
  have h22 : x.moment 2 2 2 ∈ S := mem_of_two_mul <| by
    convert sub_mem hs hd.diff using 1; ring
  refine ⟨hq, fun i ↦ ?_⟩
  fin_cases i
  · exact h00
  · convert neg_mem hs using 1
    have e := hx.trace_moment 2
    rw [trace_fin_three] at e
    simp
    linear_combination e
  · exact h22

/-- All coordinates lie in a subalgebra that contains those of the root cell and the inverse of
`t`. -/
theorem mem (hx : x.Relations) (hx'' : x.rotLast.rotLast.Relations) (hd : IsRootData S x) :
    (∀ l i j, x.moment l i j ∈ S) ∧ (∀ i j k, x.tensor i j k ∈ S) ∧
      ∀ i j k, x.cotensor i j k ∈ S := by
  obtain ⟨hq, hdiag⟩ := diagonal_mem hr hrS hx hd
  have hA : ∀ i j, x.rootSlice i j ∈ S := hd.tensor
  have hB : ∀ i j, x.rootCoslice i j ∈ S := hd.cotensor
  have hmul : ∀ {X Y : Matrix (Fin 3) (Fin 3) B}, (∀ i j, X i j ∈ S) → (∀ i j, Y i j ∈ S) →
      ∀ i j, (X * Y) i j ∈ S := fun hX hY i j ↦ by
    rw [mul_apply]; exact sum_mem fun m _ ↦ mul_mem (hX i m) (hY m j)
  have hone : ∀ i j, (1 : Matrix (Fin 3) (Fin 3) B) i j ∈ S := fun i j ↦ by
    rw [one_apply]; split_ifs <;> simp
  have hm0 : ∀ i j, x.moment 0 i j ∈ S := fun i j ↦ mem_of_mul_mem hr hrS <| by
    have h := congrFun (congrFun hx.rootSlice_mul_transpose i) j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [show x.moment 2 0 2 * x.moment 0 i j = -(x.rootSlice * x.rootCosliceᵀ) i j -
      x.rootSquare * (1 : Matrix (Fin 3) (Fin 3) B) i j by linear_combination h]
    exact sub_mem (neg_mem (hmul hA (fun i j ↦ hB j i) i j)) (mul_mem hq (hone i j))
  have hm1 : ∀ i j, x.moment 1 i j ∈ S := fun i j ↦ mem_of_mul_mem hr hrS <| by
    have h := congrFun (congrFun (Relations.transpose_rootSlice_mul hx'') i) j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [show x.moment 2 0 2 * x.moment 1 i j = -(x.rootSliceᵀ * x.rootCoslice) i j -
      x.rootSquare * (1 : Matrix (Fin 3) (Fin 3) B) i j by linear_combination h]
    exact sub_mem (neg_mem (hmul (fun i j ↦ hA j i) hB i j)) (mul_mem hq (hone i j))
  have hdet : ∀ {X : Matrix (Fin 3) (Fin 3) B}, (∀ i j, X i j ∈ S) → X.det ∈ S := fun {X} hX ↦ by
    have h := hmul hX (adjugate_mem hX) 0 0
    rwa [mul_adjugate, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h
  have h21 : x.moment 2 2 1 ∈ S := mem_of_mul_mem hr hrS <| mem_of_mul_mem hr hrS <| by
    rw [show x.moment 2 0 2 * (x.moment 2 0 2 * x.moment 2 2 1) = x.rootSlice.det -
      x.moment 2 0 1 * x.moment 2 0 2 * (x.moment 2 0 0 + x.moment 2 1 1) +
        x.moment 2 0 1 * x.rootSquare by rw [hx.det_rootSlice]; ring]
    exact add_mem (sub_mem (hdet hA) (mul_mem (mul_mem hd.upper hd.corner)
      (add_mem (hdiag 0) (hdiag 1)))) (mul_mem hd.upper hq)
  have h10 : x.moment 2 1 0 ∈ S := mem_of_mul_mem hr hrS <| mem_of_mul_mem hr hrS <| by
    rw [show x.moment 2 0 2 * (x.moment 2 0 2 * x.moment 2 1 0) = x.moment 2 1 2 * x.rootSquare -
      x.moment 2 0 2 * x.moment 2 1 2 * (x.moment 2 1 1 + x.moment 2 2 2) - x.rootCoslice.det by
        rw [hx.det_rootCoslice]; ring]
    exact sub_mem (sub_mem (mul_mem hd.lower hq) (mul_mem (mul_mem hd.corner hd.lower)
      (add_mem (hdiag 1) (hdiag 2)))) (hdet hB)
  have hpow : ∀ i, x.moment 2 i i ^ 2 ∈ S := fun i ↦ pow_mem (hdiag i) 2
  have htwo : ∀ {z : B}, z ∈ S → 2 * z ∈ S := fun {z} h ↦ by
    rw [two_mul]; exact add_mem h h
  have h20 : x.moment 2 2 0 ∈ S := mem_of_mul_mem hr hrS <| mem_of_two_mul <| by
    rw [hx.two_mul_corner_mul]
    exact sub_mem (sub_mem (sub_mem (sub_mem (sub_mem (sum_mem fun i _ ↦ hmul hm0 hm0 i i)
      (hpow 0)) (hpow 1)) (hpow 2)) (htwo (mul_mem hd.upper h10))) (htwo (mul_mem hd.lower h21))
  have hm2 : ∀ i j, x.moment 2 i j ∈ S := fun i j ↦ by
    fin_cases i <;> fin_cases j
    exacts [hdiag 0, hd.upper, hd.corner, h10, hdiag 1, hd.lower, h20, h21, hdiag 2]
  have hQ1 : ∀ i j, x.tensor i j 1 ∈ S := fun i j ↦ mem_of_mul_mem hr hrS <| by
    have h := congrFun (congrFun (hx.adjugate_coslice (Pi.single 2 1)) i) j
    rw [slice_cotensor_single_two] at h
    simp [slice, cross_apply, dotProduct, Fin.sum_univ_three] at h
    rw [show x.moment 2 0 2 * x.tensor i j 1 = x.rootCoslice.adjugate j i +
      x.moment 2 1 2 * x.tensor i j 0 by linear_combination -h]
    exact add_mem (adjugate_mem hB j i) (mul_mem hd.lower (hd.tensor i j))
  have hQ2 : ∀ i j, x.tensor i j 2 ∈ S := fun i j ↦ mem_of_mul_mem hr hrS <| by
    have h := congrFun (congrFun (hx.moment_mul_slice (Pi.single 0 1)) i) j
    rw [slice_tensor_single_zero] at h
    simp [slice, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] at h
    rw [show x.moment 2 0 2 * x.tensor i j 2 = (x.moment 0 * x.rootSlice) i j -
      x.moment 2 0 0 * x.tensor i j 0 - x.moment 2 0 1 * x.tensor i j 1 by linear_combination -h]
    exact sub_mem (sub_mem (hmul hm0 hA i j) (mul_mem (hdiag 0) (hd.tensor i j)))
      (mul_mem hd.upper (hQ1 i j))
  have hP1 : ∀ i j, x.cotensor i j 1 ∈ S := fun i j ↦ mem_of_mul_mem hr hrS <| by
    have h := congrFun (congrFun (hx.adjugate_slice (Pi.single 0 1)) i) j
    rw [slice_tensor_single_zero] at h
    simp [slice, cross_apply, dotProduct, Fin.sum_univ_three] at h
    rw [show x.moment 2 0 2 * x.cotensor i j 1 = x.moment 2 0 1 * x.cotensor i j 2 -
      x.rootSlice.adjugate j i by linear_combination h]
    exact sub_mem (mul_mem hd.upper (hd.cotensor i j)) (adjugate_mem hA j i)
  have hP0 : ∀ i j, x.cotensor i j 0 ∈ S := fun i j ↦ mem_of_mul_mem hr hrS <| by
    have h := congrFun (congrFun (hx.moment_mul_coslice (Pi.single 2 1)) i) j
    rw [slice_cotensor_single_two] at h
    simp [slice, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply] at h
    rw [show x.moment 2 0 2 * x.cotensor i j 0 = ((x.moment 0)ᵀ * x.rootCoslice) i j -
      x.moment 2 1 2 * x.cotensor i j 1 - x.moment 2 2 2 * x.cotensor i j 2 by
        linear_combination -h]
    exact sub_mem (sub_mem (hmul (fun i j ↦ hm0 j i) hB i j) (mul_mem hd.lower (hP1 i j)))
      (mul_mem (hdiag 2) (hd.cotensor i j))
  refine ⟨fun l ↦ ?_, fun i j k ↦ ?_, fun i j k ↦ ?_⟩
  · fin_cases l
    exacts [hm0, hm1, hm2]
  · fin_cases k
    exacts [hd.tensor i j, hQ1 i j, hQ2 i j]
  · fin_cases k
    exacts [hP0 i j, hP1 i j, hd.cotensor i j]

end IsRootData

end GarsideBaxter.MooreTachikawa.SlThree.Triple
