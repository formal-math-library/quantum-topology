/-
Sums over sets with variables of square zero.
-/
import Canon.Lemmas.Lescop.Series
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Sums over sets with variables of square zero

For elements `y i` of square zero of a commutative ring and functions `φ` of pairs `R ⊆ J` of
sets, the sum `Lescop.gen y φ R = ∑_{J ⊇ R} y^J φ J R`, the equation `d = y (E d)` which has no
solution but zero, the powers of a sum of elements of square zero, and the determinant
`det (1 - diag y · E)`.

## Main definitions

* `Lescop.gen`: the sum.
* `Lescop.linkStep`: the step of a recursion along linking numbers.
-/

namespace Lescop

open Finset

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]

omit [Fintype κ] in
theorem mul_prod_eq_zero {y : κ → R} (hy : ∀ i, y i * y i = 0) {s : Finset κ} {i : κ}
    (hi : i ∈ s) : y i * ∏ j ∈ s, y j = 0 := by
  rw [← Finset.mul_prod_erase s y hi, ← mul_assoc, hy, zero_mul]

/-- An equation `d = y (E d)` with `y` of square zero has only the solution zero. -/
theorem eq_zero_of_eq_mul_sum {y d : κ → R} (hy : ∀ i, y i * y i = 0) (E : κ → κ → R)
    (hd : ∀ i, d i = y i * ∑ j, E i j * d j) (i : κ) : d i = 0 := by
  suffices h : ∀ (k : ℕ) (s : Finset κ), Fintype.card κ - s.card ≤ k →
      ∀ i, (∏ j ∈ s, y j) * d i = 0 by
    simpa using h _ ∅ le_rfl i
  intro k
  induction k with
  | zero =>
    intro s hs i
    have : s = univ := Finset.eq_univ_of_card _ (by
      have := s.card_le_univ; omega)
    rw [hd, ← mul_assoc, mul_comm _ (y i), mul_prod_eq_zero hy (this ▸ mem_univ i), zero_mul]
  | succ k ih =>
    intro s hs i
    rw [hd, ← mul_assoc, mul_comm _ (y i)]
    by_cases hi : i ∈ s
    · rw [mul_prod_eq_zero hy hi, zero_mul]
    · rw [← Finset.prod_insert hi, Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_left_comm, ih _ (by rw [Finset.card_insert_of_notMem hi]; omega) j, mul_zero]

/-- A linear equation `d = y (l + E d)` with `y` of square zero has only one solution. -/
theorem eq_of_eq_mul_add_sum {y l d d' : κ → R} (hy : ∀ i, y i * y i = 0) (E : κ → κ → R)
    (hd : ∀ i, d i = y i * (l i + ∑ j, E i j * d j))
    (hd' : ∀ i, d' i = y i * (l i + ∑ j, E i j * d' j)) (i : κ) : d i = d' i :=
  sub_eq_zero.mp <| eq_zero_of_eq_mul_sum (d := fun i => d i - d' i) hy E (fun i => by
    rw [hd i, hd' i, ← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    simp only [mul_sub]) i

theorem sum_mul_sum_powersetCard {x : κ → R} (hx : ∀ i, x i * x i = 0) (k : ℕ) :
    (∑ i, x i) * ∑ s ∈ univ.powersetCard k, ∏ i ∈ s, x i =
      (k + 1) • ∑ s ∈ univ.powersetCard (k + 1), ∏ i ∈ s, x i := by
  rw [← sum_erase_powersetCard univ k fun s => ∏ i ∈ s, x i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_subset (Finset.powersetCard_mono (Finset.erase_subset j univ))]
  · exact Finset.sum_congr rfl fun s hs => (Finset.prod_insert fun h =>
      Finset.notMem_erase j univ ((Finset.mem_powersetCard.mp hs).1 h)).symm
  · intro s hs hs'
    refine mul_prod_eq_zero hx (not_not.mp fun h => hs' ?_)
    exact Finset.mem_powersetCard.mpr
      ⟨fun i hi => Finset.mem_erase.mpr ⟨fun hij => h (hij ▸ hi), Finset.mem_univ i⟩,
        (Finset.mem_powersetCard.mp hs).2⟩

/-- A power of a sum of elements of square zero. -/
theorem sum_pow_eq {x : κ → R} (hx : ∀ i, x i * x i = 0) (k : ℕ) :
    (∑ i, x i) ^ k = k.factorial • ∑ s ∈ univ.powersetCard k, ∏ i ∈ s, x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, mul_smul_comm, sum_mul_sum_powersetCard hx, smul_smul, Nat.factorial_succ,
      mul_comm]

theorem sum_pow_card_add_one_eq_zero {x : κ → R} (hx : ∀ i, x i * x i = 0) :
    (∑ i, x i) ^ (Fintype.card κ + 1) = 0 := by
  rw [sum_pow_eq hx, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, smul_zero]

/-- The two geometric series in a sum `x` of elements of square zero. -/
theorem one_sub_mul_sum_powerset {x : κ → R} (hx : ∀ i, x i * x i = 0) (c : R) :
    (1 - c * ∑ i, x i) *
        ∑ s : Finset κ, c ^ s.card * (s.card.factorial • ∏ i ∈ s, x i) = 1 ∧
      (1 - c * ∑ i, x i) ^ 2 *
        ∑ s : Finset κ, c ^ s.card * ((s.card + 1).factorial • ∏ i ∈ s, x i) = 1 := by
  set z := c * ∑ i, x i with hz
  have hzn : z ^ (Fintype.card κ + 1) = 0 := by
    rw [hz, mul_pow, sum_pow_card_add_one_eq_zero hx, mul_zero]
  have key : ∀ f : ℕ → ℕ, ∑ s : Finset κ, c ^ s.card * ((f s.card * s.card.factorial) •
      ∏ i ∈ s, x i) = ∑ k ∈ range (Fintype.card κ + 1), f k • z ^ k := by
    intro f
    rw [← Finset.powerset_univ, Finset.sum_powerset, Finset.card_univ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hz, mul_pow, sum_pow_eq hx, ← mul_smul_comm, smul_smul, Finset.smul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]
  have k1 := key fun _ => 1
  have k2 := key fun k => k + 1
  simp only [one_mul, one_smul] at k1
  simp only [← Nat.factorial_succ] at k2
  constructor
  · rw [k1, mul_neg_geom_sum, hzn, sub_zero]
  · rw [k2]
    have aux : ∀ m : ℕ, (1 - z) ^ 2 * ∑ k ∈ range m, (k + 1) • z ^ k =
        1 - (m + 1 : ℕ) * z ^ m + (m : ℕ) * z ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, nsmul_eq_mul]
        push_cast
        ring
    rw [aux, pow_succ z (Fintype.card κ + 1), hzn]
    simp

theorem det_one_sub_mul_eq_sum (y : κ → R) (E : Matrix κ κ R) :
    (1 - Matrix.diagonal y * E).det =
      ∑ s : Finset κ, ((-1) ^ s.card * ∏ i ∈ s, y i) *
        (E.submatrix (Subtype.val : s → κ) Subtype.val).det := by
  have h : (1 - Matrix.diagonal y * E).det = ∑ s : Finset κ,
      ((-(Matrix.diagonal y * E)).submatrix (Subtype.val : s → κ) Subtype.val).det := by
    have h1 := (Matrix.detRowAlternating (n := κ) (R := R)).map_add_univ
      (-(Matrix.diagonal y * E)).row (1 : Matrix κ κ R).row
    rw [sub_eq_neg_add]
    exact h1.trans (Finset.sum_congr rfl fun s _ =>
      Matrix.det_piecewise_one_eq_submatrix_det _ s)
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hm : ((-(Matrix.diagonal y * E)).submatrix (Subtype.val : s → κ) Subtype.val) =
      Matrix.of fun (i j : s) =>
        (-y (i : κ)) * E.submatrix (Subtype.val : s → κ) Subtype.val i j := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [hm, Matrix.det_mul_column]
  congr 1
  rw [Finset.prod_coe_sort s fun i => -y i, Finset.prod_neg]

theorem isUnit_det_one_sub_mul {y : κ → R} (hy : ∀ i, y i * y i = 0) (E : Matrix κ κ R) :
    IsUnit (1 - Matrix.diagonal y * E).det := by
  rw [det_one_sub_mul_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
  simp only [card_empty, pow_zero, prod_empty, one_mul]
  rw [show (E.submatrix (Subtype.val : (∅ : Finset κ) → κ) Subtype.val).det = 1 from
    Matrix.det_isEmpty]
  refine IsNilpotent.isUnit_one_add ?_
  refine isNilpotent_sum fun s hs => ?_
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
  refine ⟨2, ?_⟩
  rw [← Finset.mul_prod_erase s y hi, pow_two]
  linear_combination (((-1) ^ s.card) ^ 2 * (∏ x ∈ s.erase i, y x) ^ 2 *
    (E.submatrix (Subtype.val : s → κ) Subtype.val).det ^ 2) * hy i

/-- The equation `H = E + E y H` has a solution. -/
theorem exists_resolvent {y : κ → R} (hy : ∀ i, y i * y i = 0) (E : Matrix κ κ R) :
    ∃ H : Matrix κ κ R, ∀ i j, H i j = E i j + ∑ m, E i m * y m * H m j := by
  have hdet : IsUnit (1 - E * Matrix.diagonal y).det := by
    rw [Matrix.det_one_sub_mul_comm]
    exact isUnit_det_one_sub_mul hy E
  refine ⟨(1 - E * Matrix.diagonal y)⁻¹ * E, fun i j => ?_⟩
  have h : (1 - E * Matrix.diagonal y) * ((1 - E * Matrix.diagonal y)⁻¹ * E) = E := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have h' := congrFun (congrFun h i) j
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_assoc,
    Matrix.mul_apply (M := E), sub_eq_iff_eq_add] at h'
  simp only [Matrix.diagonal_mul, ← mul_assoc] at h'
  exact h'

/-! ### The sums and the step of the recursion -/

variable [Algebra ℚ R]

/-- The sum `∑_{J ⊇ S} y^J φ J S`. -/
def gen (y : κ → R) (φ : Finset κ → Finset κ → ℚ) (S : Finset κ) : R :=
  ∑ J ∈ univ.filter (S ⊆ ·), (∏ j ∈ J, y j) * algebraMap ℚ R (φ J S)

/-- The step `φ J S ↦ c φ J S + ∑_{j ∈ J ∖ S} b j φ J (S ∪ j)`. -/
def linkStep (c : ℚ) (b : κ → ℚ) (φ : Finset κ → Finset κ → ℚ) (J S : Finset κ) : ℚ :=
  c * φ J S + ∑ j ∈ J \ S, b j * φ J (insert j S)

theorem gen_linkStep (y : κ → R) (c : ℚ) (b : κ → ℚ) (φ : Finset κ → Finset κ → ℚ)
    (S : Finset κ) :
    gen y (linkStep c b φ) S = algebraMap ℚ R c * gen y φ S +
      ∑ j ∈ univ \ S, algebraMap ℚ R (b j) * gen y φ (insert j S) := by
  simp only [gen, linkStep, map_add, map_mul, map_sum, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun J _ => by ring
  · rw [Finset.sum_comm' (s := univ.filter (S ⊆ ·)) (t := fun J => J \ S)
      (t' := univ \ S) (s' := fun j => univ.filter (insert j S ⊆ ·))]
    · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun J _ => by ring
    · intro J j
      simp [Finset.insert_subset_iff, and_comm, and_left_comm]

/-- Where `φ` at `(J ∪ i, S ∪ i)` is `ψ` at `(J, S)`, the sums differ by the factor `y i`. -/
theorem gen_insert {y : κ → R} (hy : ∀ i, y i * y i = 0) {φ ψ : Finset κ → Finset κ → ℚ}
    {S : Finset κ} {i : κ} (hi : i ∉ S)
    (h : ∀ J, i ∉ J → S ⊆ J → φ (insert i J) (insert i S) = ψ J S) :
    gen y φ (insert i S) = y i * gen y ψ S := by
  rw [gen, gen, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not (univ.filter (S ⊆ ·)) (fun J => i ∈ J)]
  have h0 : ∑ J ∈ (univ.filter (S ⊆ ·)).filter (fun J => i ∈ J),
      y i * ((∏ j ∈ J, y j) * algebraMap ℚ R (ψ J S)) = 0 :=
    Finset.sum_eq_zero fun J hJ => by
      rw [← mul_assoc, mul_prod_eq_zero hy (Finset.mem_filter.mp hJ).2, zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_nbij' (fun J => J.erase i) (fun J => insert i J) ?_ ?_ ?_ ?_ ?_
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff] at hJ ⊢
    exact ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hx), hJ.2 hx⟩,
      Finset.notMem_erase i J⟩
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
    exact Finset.insert_subset_insert i hJ.1
  · intro J hJ
    simp only [Finset.mem_filter, Finset.insert_subset_iff] at hJ
    exact Finset.insert_erase hJ.2.1
  · intro J hJ
    simp only [Finset.mem_filter] at hJ
    exact Finset.erase_insert hJ.2
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff] at hJ
    have hS : S ⊆ J.erase i := fun x hx => Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hx), hJ.2 hx⟩
    rw [← h (J.erase i) (Finset.notMem_erase i J) hS, Finset.insert_erase hJ.1,
      ← mul_assoc, Finset.mul_prod_erase J y hJ.1]

theorem gen_insert_dvd {y : κ → R} (φ : Finset κ → Finset κ → ℚ) {S : Finset κ} {i : κ}
    (hi : i ∈ S) : y i ∣ gen y φ S :=
  Finset.dvd_sum fun _J hJ =>
    Dvd.dvd.mul_right (Finset.dvd_prod_of_mem y ((Finset.mem_filter.mp hJ).2 hi)) _

end Lescop
