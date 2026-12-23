/-
Generators of the line bundle on the nested Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartGrading
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Generators of the line bundle

The pairs of ideals `I ⊃ J` of colengths `d` and `d + 1` have the line bundle with the fibres
`I / J`.  It is trivial on every chart: a homogeneous generator has minors of the matrix of
`ℂ[x, y] / J → ℂ[x, y] / I` as coefficients.

## Main definitions and results

* `Supplements.HilbertKTheory.LineFrame d M`: a generator on the chart `M`.
* `Supplements.HilbertKTheory.nonempty_lineFrame`: there is one.
* `Supplements.HilbertKTheory.LineFrame.ratio L L'`: the quotient of the generators `L'` and `L`.
-/

noncomputable section

open Matrix

namespace Supplements.HilbertKTheory

open Functions

variable {M M' : Finset (Finset (ℕ × ℕ))} {d : ℕ}

/-- The determinant of a matrix of homogeneous functions is homogeneous. -/
theorem det_mem_piece {ι : Type*} [Fintype ι] [DecidableEq ι] {N : Matrix ι ι (Functions M)}
    {r k : ι → ℤ × ℤ} (h : ∀ i j, N i j ∈ piece M (r i - k j)) :
    N.det ∈ piece M (∑ i, r i - ∑ i, k i) := by
  rw [det_apply]
  refine sum_mem fun σ _ => zsmul_mem ?_ _
  have h1 := SetLike.prod_mem_graded (fun i => r (σ i) - k i) (fun i => N (σ i) i) (A := piece M)
    (F := Finset.univ) fun i _ => h (σ i) i
  rwa [Finset.sum_sub_distrib, Equiv.sum_comp σ] at h1

/-- A homogeneous **generator of the line bundle** with the fibres `I / J` on a chart, for the
ideals `I ⊃ J` of colengths `d` and `d + 1`.  The `form` has the value one at the generator and
vanishes on the basis `small` of `ℂ[x, y] / I`. -/
structure LineFrame (d : ℕ) (M : Finset (Finset (ℕ × ℕ))) where
  /-- A basis of `ℂ[x, y] / I`. -/
  small : M
  /-- A basis of `ℂ[x, y] / J`. -/
  large : M
  card_small : small.1.card = d
  card_large : large.1.card = d + 1
  /-- The degree of the generator. -/
  weight : ℤ × ℤ
  /-- The coefficients of the generator. -/
  vector : large.1 → Functions M
  /-- The values of the form. -/
  form : large.1 → Functions M
  vector_mem (c : large.1) : vector c ∈ piece M (weight - degree c)
  form_mem (c : large.1) : form c ∈ piece M (degree c - weight)
  form_mul_vector (c c' : large.1) : form c * vector c' =
    (if c = c' then 1 else 0) - ∑ b : small.1, coeff small c b * coeff large b c'

/-- The line bundle has a generator on each chart. -/
theorem exists_lineFrame {B C : M} (hB : B.1.card = d) (hC : C.1.card = d + 1) :
    ∃ L : LineFrame d M, L.small = B ∧ L.large = C ∧
      L.weight = ∑ c : C.1, degree c - ∑ b : B.1, degree b := by
  have hcard : Fintype.card (B.1 ⊕ Unit) = Fintype.card C.1 := by simp [hB, hC]
  let σ : B.1 ⊕ Unit ≃ C.1 := Fintype.equivOfCardEq hcard
  let X (c : C.1) : Matrix (B.1 ⊕ Unit) C.1 (Functions M) :=
    fromRows (of fun b c' => coeff C b c') (of fun _ c' => if c = c' then 1 else 0)
  let Y (c' : C.1) : Matrix C.1 (B.1 ⊕ Unit) (Functions M) :=
    fromCols (of fun c b => coeff B c b) (of fun c _ => if c = c' then 1 else 0)
  refine ⟨{ small := B, large := C, card_small := hB, card_large := hC, weight := _
            vector := fun c' => ((Y c').submatrix σ id).det
            form := fun c => ((X c).submatrix id σ).det
            vector_mem := fun c => ?_
            form_mem := fun c => ?_
            form_mul_vector := fun c c' => ?_ }, rfl, rfl, rfl⟩
  · have h := det_mem_piece (N := (Y c).submatrix σ id) (r := fun i => degree (σ i))
      (k := Sum.elim (fun b => degree b) fun _ => degree c) fun i j => by
        rcases j with b | _
        · exact coeff_mem_piece B _ b
        · show (if σ i = c then 1 else 0) ∈ piece M (degree (σ i) - degree c)
          split_ifs with h
          · rw [h, sub_self]
            exact one_mem_piece
          · exact zero_mem _
    rw [Equiv.sum_comp σ fun c : C.1 => degree c, Fintype.sum_sum_type] at h
    simpa [sub_sub] using h
  · have h := det_mem_piece (N := (X c).submatrix id σ)
      (r := Sum.elim (fun b => degree b) fun _ => degree c) (k := fun i => degree (σ i))
      fun i j => by
        rcases i with b | _
        · exact coeff_mem_piece C _ _
        · show (if c = σ j then 1 else 0) ∈ piece M (degree c - degree (σ j))
          split_ifs with h
          · rw [← h, sub_self]
            exact one_mem_piece
          · exact zero_mem _
    rw [Equiv.sum_comp σ fun c : C.1 => degree c, Fintype.sum_sum_type] at h
    convert h using 2
    simp
    abel
  · have h1 : (of fun (b : B.1) (c : C.1) => coeff C b c) * (of fun (c : C.1) b => coeff B c b) =
        1 := by
      ext b b'
      rw [one_apply, ← coeff_basis B b b', coeff_eq_sum C B (by lia)]
      rfl
    rw [← det_mul, submatrix_mul_equiv, submatrix_id_id, fromRows_mul_fromCols, h1,
      det_fromBlocks_one₁₁, det_unique]
    simp [Matrix.mul_apply]

namespace LineFrame

variable (L L' L'' : LineFrame d M)

theorem coeff_small (m : ℕ × ℕ) (b : L.small.1) :
    coeff L.small m b = ∑ c : L.large.1, coeff L.large m c * coeff L.small c b :=
  coeff_eq_sum L.large L.small (by rw [L.card_small, L.card_large]; exact d.le_succ) m b

/-- The form has the value one at the generator. -/
theorem sum_form_mul_vector : ∑ c, L.form c * L.vector c = 1 := by
  have h (b : L.small.1) :
      ∑ c : L.large.1, coeff L.small c b * coeff L.large b c = 1 := by
    rw [← (coeff_basis L.small b b).trans (if_pos rfl), L.coeff_small]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  simp only [L.form_mul_vector, if_true, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => h b]
  simp [L.card_small, L.card_large]

/-- The generator lies in the larger ideal. -/
theorem sum_vector_mul_coeff {B : M} (hB : B.1.card = d) (b : B.1) :
    ∑ c, L.vector c * coeff B c b = 0 := by
  have h (b : L.small.1) : ∑ c, L.vector c * coeff L.small c b = 0 := by
    have h1 (c : L.large.1) : L.form c * ∑ c', L.vector c' * coeff L.small c' b = 0 := by
      rw [Finset.mul_sum]
      simp only [← mul_assoc, L.form_mul_vector, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [mul_assoc, ← Finset.mul_sum, ← L.coeff_small, coeff_basis]
      simp
    rw [← one_mul (∑ c, _), ← L.sum_form_mul_vector, Finset.sum_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [mul_right_comm, h1, zero_mul]
  have h1 (c : L.large.1) : L.vector c * coeff B c b =
      ∑ b' : L.small.1, L.vector c * coeff L.small c b' * coeff B b' b := by
    rw [coeff_eq_sum L.small B (hB.trans L.card_small.symm).le, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b' _ => (mul_assoc _ _ _).symm
  rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
  exact Finset.sum_eq_zero fun b' _ => by rw [← Finset.sum_mul, h, zero_mul]

/-- The value of the form at a monomial. -/
def value (m : ℕ × ℕ) : Functions M := ∑ c : L.large.1, coeff L.large m c * L.form c

theorem value_mem (m : ℕ × ℕ) : L.value m ∈ piece M (degree m - L.weight) :=
  sum_mem fun c _ => by
    rw [← sub_add_sub_cancel _ (degree c)]
    exact mul_mem_piece (coeff_mem_piece _ _ _) (L.form_mem c)

theorem value_eq_sum {C : M} (hC : C.1.card = d + 1) (m : ℕ × ℕ) :
    L.value m = ∑ c : C.1, coeff C m c * L.value c := by
  simp only [value, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coeff_eq_sum C L.large (L.card_large.trans hC.symm).le, Finset.sum_mul]

theorem value_large (c : L.large.1) : L.value c = L.form c := by
  simp [value, coeff_basis]

theorem value_mul_vector (m : ℕ × ℕ) (c : L.large.1) : L.value m * L.vector c =
    coeff L.large m c - ∑ b : L.small.1, coeff L.small m b * coeff L.large b c := by
  simp only [value, Finset.sum_mul, mul_assoc, L.form_mul_vector, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, ← L.coeff_small]

/-- The quotient of the generators `L'` and `L`. -/
def ratio : Functions M := ∑ c : L'.large.1, L'.vector c * L.value c

theorem ratio_mul_vector (c : L.large.1) :
    L.ratio L' * L.vector c = ∑ c' : L'.large.1, L'.vector c' * coeff L.large c' c := by
  rw [ratio, Finset.sum_mul]
  simp only [mul_assoc, L.value_mul_vector, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [sub_eq_self, Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, L'.sum_vector_mul_coeff L.card_small, zero_mul]

theorem ratio_self : L.ratio L = 1 := by
  rw [← L.sum_form_mul_vector, ratio]
  exact Finset.sum_congr rfl fun c _ => by rw [L.value_large, mul_comm]

theorem ratio_mul_ratio : L.ratio L' * L'.ratio L'' = L.ratio L'' := by
  calc L.ratio L' * L'.ratio L''
      = ∑ c : L'.large.1, L'.ratio L'' * L'.vector c * L.value c := by
        rw [mul_comm, ratio.eq_1 L L', Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => (mul_assoc _ _ _).symm
    _ = ∑ c'' : L''.large.1, ∑ c : L'.large.1,
          L''.vector c'' * coeff L'.large c'' c * L.value c := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => by rw [ratio_mul_vector, Finset.sum_mul]
    _ = L.ratio L'' := Finset.sum_congr rfl fun c'' _ => by
        rw [L.value_eq_sum L'.card_large, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => mul_assoc _ _ _

theorem ratio_mem : L.ratio L' ∈ piece M (L'.weight - L.weight) :=
  sum_mem fun c _ => by
    rw [← sub_add_sub_cancel _ (degree c)]
    exact mul_mem_piece (L'.vector_mem c) (L.value_mem c)

/-- The generator on a smaller chart. -/
def map (h : M ⊆ M') (L : LineFrame d M) : LineFrame d M' where
  small := ⟨L.small, h L.small.2⟩
  large := ⟨L.large, h L.large.2⟩
  card_small := L.card_small
  card_large := L.card_large
  weight := L.weight
  vector c := res h (L.vector c)
  form c := res h (L.form c)
  vector_mem c := res_mem_piece h (L.vector_mem c)
  form_mem c := res_mem_piece h (L.form_mem c)
  form_mul_vector c c' := by
    rw [← map_mul, L.form_mul_vector, map_sub, map_sum, apply_ite (res h), map_one, map_zero]
    exact congrArg _ (Finset.sum_congr rfl fun b _ => by rw [map_mul, res_coeff, res_coeff])

protected theorem map_map {M'' : Finset (Finset (ℕ × ℕ))} (h : M ⊆ M') (h' : M' ⊆ M'') :
    (L.map h).map h' = L.map (h.trans h') := by
  simp only [map, res_res]

theorem map_self (h : M ⊆ M) : L.map h = L := by
  simp only [map, res_self]

theorem res_ratio (h : M ⊆ M') : res h (L.ratio L') = (L.map h).ratio (L'.map h) := by
  rw [ratio, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, value, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun c' _ => by rw [map_mul, res_coeff]; rfl)

end LineFrame

end Supplements.HilbertKTheory

end
