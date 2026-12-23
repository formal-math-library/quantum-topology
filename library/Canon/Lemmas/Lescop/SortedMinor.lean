/-
Minors with sorted rows and columns.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Minors with sorted rows and columns

* `Matrix.sortedMinor X A B`: the minor of `X` on the rows `A` and the columns `B`, both in
  increasing order.
* `Matrix.sortedMinor_erase`: expansion along a column with a single entry `1`.
* `Matrix.det_add_diagonal`: a determinant plus a diagonal as a sum of principal minors.
-/

namespace Matrix

variable {G R : Type*} [LinearOrder G] [CommRing R]

/-- The minor of `X` on the rows `A` and the columns `B`, both sorted; zero unless they are
equally many. -/
def sortedMinor (X : Matrix G G R) (A B : Finset G) : R :=
  if h : A.card = B.card then
    (X.submatrix (A.orderEmbOfFin h) (B.orderEmbOfFin rfl)).det
  else 0

/-- The minor at the increasing enumerations of its rows and columns. -/
theorem sortedMinor_eq_det (X : Matrix G G R) {A B : Finset G} {k : ℕ} (hA : A.card = k)
    (hB : B.card = k) :
    sortedMinor X A B = (X.submatrix (A.orderEmbOfFin hA) (B.orderEmbOfFin hB)).det := by
  subst hB
  exact dif_pos hA

/-- The minor depends on the entries in its rows and columns only. -/
theorem sortedMinor_congr {X Y : Matrix G G R} {A B : Finset G}
    (h : ∀ a ∈ A, ∀ b ∈ B, X a b = Y a b) : sortedMinor X A B = sortedMinor Y A B := by
  unfold sortedMinor
  split_ifs with hc
  · congr 1
    ext i j
    exact h _ (A.orderEmbOfFin_mem hc i) _ (B.orderEmbOfFin_mem rfl j)
  · rfl

/-- The index of an element in the increasing enumeration of a set. -/
theorem card_filter_lt_orderEmbOfFin {A : Finset G} {k : ℕ} (h : A.card = k) (i : Fin k) :
    (A.filter (· < A.orderEmbOfFin h i)).card = (i : ℕ) := by
  rw [show A.filter (· < A.orderEmbOfFin h i) = (Finset.Iio i).image (A.orderEmbOfFin h) from ?_,
    Finset.card_image_of_injective _ (A.orderEmbOfFin h).injective, Fin.card_Iio]
  ext a
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
  constructor
  · rintro ⟨ha, hlt⟩
    obtain ⟨j, rfl⟩ : a ∈ Set.range (A.orderEmbOfFin h) := by
      rwa [Finset.range_orderEmbOfFin]
    exact ⟨j, (A.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨A.orderEmbOfFin_mem h j, (A.orderEmbOfFin h).lt_iff_lt.2 hj⟩

/-- Removing an element from a set removes it from the enumeration. -/
theorem orderEmbOfFin_succAbove {A : Finset G} {k : ℕ} (h : A.card = k + 1) (i : Fin (k + 1))
    (h' : (A.erase (A.orderEmbOfFin h i)).card = k) :
    (fun j => A.orderEmbOfFin h (i.succAbove j)) =
      (A.erase (A.orderEmbOfFin h i)).orderEmbOfFin h' :=
  Finset.orderEmbOfFin_unique h' (fun j => Finset.mem_erase.2
      ⟨fun e => Fin.succAbove_ne i j ((A.orderEmbOfFin h).injective e), A.orderEmbOfFin_mem h _⟩)
    fun _ _ hlt => (A.orderEmbOfFin h).lt_iff_lt.2 ((Fin.strictMono_succAbove i) hlt)

/-- **Expansion along a column with a single entry `1`.** -/
theorem sortedMinor_erase (X : Matrix G G R) {A B : Finset G} {a b : G} (ha : a ∈ A)
    (hb : b ∈ B) (hX : ∀ r ∈ A, X r b = if r = a then 1 else 0) :
    sortedMinor X A B = (-1) ^ ((A.filter (· < a)).card + (B.filter (· < b)).card) *
      sortedMinor X (A.erase a) (B.erase b) := by
  have hcA := Finset.card_erase_add_one ha
  have hcB := Finset.card_erase_add_one hb
  by_cases hc : A.card = B.card
  swap
  · rw [sortedMinor, sortedMinor, dif_neg hc, dif_neg (by omega), mul_zero]
  obtain ⟨k, hk⟩ : ∃ k, B.card = k + 1 := ⟨(B.erase b).card, hcB.symm⟩
  obtain ⟨i, rfl⟩ : a ∈ Set.range (A.orderEmbOfFin (hc.trans hk)) := by
    rwa [Finset.range_orderEmbOfFin]
  obtain ⟨j, rfl⟩ : b ∈ Set.range (B.orderEmbOfFin hk) := by rwa [Finset.range_orderEmbOfFin]
  rw [sortedMinor_eq_det X (hc.trans hk) hk, det_succ_column _ j, Finset.sum_eq_single i,
    sortedMinor_eq_det X (k := k) (by omega) (by omega),
    card_filter_lt_orderEmbOfFin, card_filter_lt_orderEmbOfFin]
  · rw [submatrix_apply, hX _ (A.orderEmbOfFin_mem _ i), if_pos rfl, mul_one, submatrix_submatrix,
      ← orderEmbOfFin_succAbove, ← orderEmbOfFin_succAbove]
    rfl
  · intro r _ hr
    rw [submatrix_apply, hX _ (A.orderEmbOfFin_mem _ r),
      if_neg fun e => hr ((A.orderEmbOfFin _).injective e), mul_zero, zero_mul]
  · simp

/-- Every other element of a set is below its greatest one. -/
theorem card_filter_lt_top {A : Finset G} {c : G} (hc : c ∈ A) (h : ∀ x, x ≤ c) :
    (A.filter (· < c)).card + 1 = A.card := by
  rw [show A.filter (· < c) = A.erase c from ?_, Finset.card_erase_add_one hc]
  ext x
  simp [lt_iff_le_and_ne, h x, and_comm]

variable [Fintype G]

/-- **A determinant plus a diagonal is a sum of principal minors.** -/
theorem det_add_diagonal (X : Matrix G G R) (d : G → R) :
    (X + diagonal d).det = ∑ s : Finset G, (∏ i ∈ sᶜ, d i) * sortedMinor X s s := by
  refine ((detRowAlternating : (G → R) [⋀^G]→ₗ[R] R).toMultilinearMap.map_add_univ X
    (diagonal d)).trans (Finset.sum_congr rfl fun s _ => ?_)
  change det (Matrix.of (s.piecewise X (diagonal d))) = _
  rw [show Matrix.of (s.piecewise X (diagonal d)) =
      Matrix.of fun i j => if i ∈ s then X i j else diagonal d i j from Matrix.ext fun i j => by
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi],
    twoBlockTriangular_det _ (· ∈ s) fun i hi j hj => by
      rw [of_apply, if_neg hi, diagonal_apply_ne]
      rintro rfl
      exact hi hj, mul_comm]
  congr 1
  · rw [show toSquareBlockProp _ _ = diagonal fun i : {i // i ∉ s} => d i.1 from ?_, det_diagonal]
    · exact (Finset.prod_subtype sᶜ (fun i => Finset.mem_compl) d).symm
    · ext i j
      simp [toSquareBlockProp, i.2, diagonal_apply, Subtype.ext_iff]
  · let e : Fin s.card ≃ {a // a ∈ s} := (s.orderIsoOfFin rfl).toEquiv
    have he : ∀ i, (e i : G) = s.orderEmbOfFin rfl i := fun i => rfl
    rw [sortedMinor_eq_det X rfl rfl]
    convert (det_submatrix_equiv_self e (toSquareBlockProp
      (Matrix.of fun i j => if i ∈ s then X i j else diagonal d i j) fun x => x ∈ s)).symm using 2
    ext i j
    simp [toSquareBlockProp, he, s.orderEmbOfFin_mem rfl i]

end Matrix
