/-
The cones of five vectors of a space of dimension four.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The cones of five vectors

Five vectors of `ℝ⁴` with positive first coordinates span five cones, each with four of them.  A
vector in general position lies in none of these cones or in two, and the two have opposite signs
in the boundary of the simplex with the five vertices.

## Main result

* `Published2.StraightSimplex.sum_sign_det_cone`
-/

namespace Published2.StraightSimplex

open Finset

/-- The linear relation between five vectors of `ℝ⁴` with their minors as coefficients. -/
theorem sum_minor_smul (v : Fin 5 → Fin 4 → ℝ) :
    ∑ i : Fin 5, ((-1) ^ (i : ℕ) * (Matrix.of (v ∘ i.succAbove)).det) • v i = 0 := by
  ext k
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i => Fin.cons (v i k) (v i)
  have h : A.det = 0 := Matrix.det_zero_of_column_eq (i := 0) (j := k.succ)
    (Fin.succ_ne_zero k).symm fun i => by simp [A]
  rw [Matrix.det_succ_column_zero] at h
  rw [Finset.sum_apply, Pi.zero_apply, ← h]
  refine sum_congr rfl fun i _ => ?_
  have h1 : A.submatrix i.succAbove Fin.succ = Matrix.of (v ∘ i.succAbove) := by
    ext a b
    simp [A]
  rw [h1, Pi.smul_apply, smul_eq_mul, show A i 0 = v i k from rfl]
  ring

/-- The cone of a family of vectors: their combinations with nonnegative coefficients. -/
def cone (u : Fin 4 → Fin 4 → ℝ) : Set (Fin 4 → ℝ) :=
  {p | ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ p = ∑ i, c i • u i}

variable {v : Fin 5 → Fin 4 → ℝ} {p : Fin 4 → ℝ} {c w : Fin 5 → ℝ}

/-- If the vectors other than the `i`-th one are a basis, the coefficients of a vector in this basis
are found with the linear relation between all the vectors. -/
theorem mem_cone_iff (hw : ∑ j, w j • v j = 0) (hc : ∑ j, c j • v j = p) {i : Fin 5} (hi : w i ≠ 0)
    (hv : (Matrix.of (v ∘ i.succAbove)).det ≠ 0) :
    p ∈ cone (v ∘ i.succAbove) ↔ ∀ j ≠ i, 0 ≤ c j - c i / w i * w j := by
  have h : ∑ j, (c (i.succAbove j) - c i / w i * w (i.succAbove j)) • v (i.succAbove j) = p := by
    have h1 : ∑ j, (c j - c i / w i * w j) • v j = p := by
      simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hw, hc, smul_zero, sub_zero]
    rw [← h1, Fin.sum_univ_succAbove _ i, div_mul_cancel₀ _ hi, sub_self, zero_smul, zero_add]
  have hli : LinearIndependent ℝ (v ∘ i.succAbove) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hv
  constructor
  · rintro ⟨b, hb, e⟩ j hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    have h2 := Fintype.linearIndependent_iff.1 hli
      (fun k => (c (i.succAbove k) - c i / w i * w (i.succAbove k)) - b k) (by
        simp only [sub_smul (_ - _) (b _), sum_sub_distrib]
        exact sub_eq_zero.2 (h.trans e)) k
    rw [sub_eq_zero.1 h2]
    exact hb k
  · exact fun h' => ⟨_, fun k => h' _ (i.succAbove_ne k), h.symm⟩

open scoped Classical in
/-- **A vector in general position** lies in none of the five cones or in two of opposite signs. -/
theorem sum_sign_det_cone (hv : ∀ i, 0 < v i 0)
    (hp : ∀ i j, i ≠ j → p ∉ Submodule.span ℝ (v '' {i, j}ᶜ)) :
    ∑ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) * ((SignType.sign (Matrix.of (v ∘ i.succAbove)).det : ℝ) *
      if p ∈ cone (v ∘ i.succAbove) then 1 else 0) = 0 := by
  set w : Fin 5 → ℝ := fun i => (-1) ^ (i : ℕ) * (Matrix.of (v ∘ i.succAbove)).det with hwdef
  have hw : ∑ j, w j • v j = 0 := sum_minor_smul v
  have hdet : ∀ {i}, w i ≠ 0 → (Matrix.of (v ∘ i.succAbove)).det ≠ 0 :=
    fun h => right_ne_zero_of_mul h
  have hsign : ∀ i : Fin 5, (-1 : ℝ) ^ (i : ℕ) *
      (SignType.sign (Matrix.of (v ∘ i.succAbove)).det : ℝ) = (SignType.sign (w i) : ℝ) := by
    intro i
    rw [hwdef]
    rcases neg_one_pow_eq_or ℝ (i : ℕ) with h | h <;> simp [h, Left.sign_neg]
  simp only [← mul_assoc, hsign]
  by_cases h0 : ∀ i, w i = 0
  · simp [h0]
  push Not at h0
  obtain ⟨i₀, hi₀⟩ := h0
  -- the coefficients of `p`
  obtain ⟨c, hc⟩ : ∃ c : Fin 5 → ℝ, ∑ j, c j • v j = p := by
    set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (v ∘ i₀.succAbove) with hM
    refine ⟨i₀.insertNth 0 (Matrix.vecMul p M⁻¹), ?_⟩
    rw [Fin.sum_univ_succAbove _ i₀]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_smul, zero_add]
    have h : Matrix.vecMul (Matrix.vecMul p M⁻¹) M = p := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet hi₀)),
        Matrix.vecMul_one]
    rw [Matrix.vecMul_eq_sum] at h
    exact h
  -- the times of the walls
  let t : Fin 5 → ℝ := fun i => c i / w i
  have ht : ∀ {i j}, w i ≠ 0 → w j ≠ 0 → t i = t j → i = j := by
    intro i j hi hj hij
    by_contra hne
    refine hp i j hne ?_
    have h1 : ∑ k, (c k - t i * w k) • v k = p := by
      simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hw, hc, smul_zero, sub_zero]
    rw [← h1]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k ∈ ({i, j} : Set (Fin 5))
    · have h2 : c k - t i * w k = 0 := by
        rcases hk with rfl | rfl
        · exact sub_eq_zero.2 (div_mul_cancel₀ _ hi).symm
        · exact sub_eq_zero.2 (by rw [hij]; exact (div_mul_cancel₀ _ hj).symm)
      rw [h2, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  have hsum : ∑ i, w i * v i 0 = 0 := by
    simpa using congrFun hw 0
  obtain ⟨a, ha, hamin⟩ : ∃ a, 0 < w a ∧ ∀ i, 0 < w i → t a ≤ t i := by
    obtain ⟨i, -, hi⟩ := exists_pos_of_sum_zero_of_exists_nonzero _ hsum
      ⟨i₀, mem_univ _, mul_ne_zero hi₀ (hv i₀).ne'⟩
    obtain ⟨a, ha, h⟩ := exists_min_image ({i | 0 < w i} : Finset (Fin 5)) t
      ⟨i, mem_filter.2 ⟨mem_univ _, pos_of_mul_pos_left hi (hv i).le⟩⟩
    exact ⟨a, (mem_filter.1 ha).2, fun i hi => h i (mem_filter.2 ⟨mem_univ _, hi⟩)⟩
  obtain ⟨b, hb, hbmax⟩ : ∃ b, w b < 0 ∧ ∀ i, w i < 0 → t i ≤ t b := by
    obtain ⟨i, -, hi⟩ := exists_pos_of_sum_zero_of_exists_nonzero (fun i => -(w i * v i 0))
      (by rw [sum_neg_distrib, hsum, neg_zero])
      ⟨i₀, mem_univ _, neg_ne_zero.2 (mul_ne_zero hi₀ (hv i₀).ne')⟩
    have hi' : w i < 0 := by
      rw [← neg_mul] at hi
      exact neg_pos.1 (pos_of_mul_pos_left hi (hv i).le)
    obtain ⟨b, hb, h⟩ := exists_max_image ({i | w i < 0} : Finset (Fin 5)) t
      ⟨i, mem_filter.2 ⟨mem_univ _, hi'⟩⟩
    exact ⟨b, (mem_filter.1 hb).2, fun i hi => h i (mem_filter.2 ⟨mem_univ _, hi⟩)⟩
  let K : Prop := t b ≤ t a ∧ ∀ j, w j = 0 → 0 ≤ c j
  have hcoef : ∀ i j, w j ≠ 0 → c j - t i * w j = w j * (t j - t i) := fun i j hj => by
    rw [mul_sub, mul_div_cancel₀ _ hj]
    ring
  have hpos : ∀ i, 0 < w i → (p ∈ cone (v ∘ i.succAbove) ↔ i = a ∧ K) := by
    intro i hi
    rw [mem_cone_iff hw hc hi.ne' (hdet hi.ne')]
    constructor
    · intro h
      have hia : i = a := by
        by_contra hne
        have h1 := h a (Ne.symm hne)
        rw [hcoef i a ha.ne'] at h1
        exact hne (ht hi.ne' ha.ne' (le_antisymm
          (sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 ha)) (hamin i hi)))
      subst hia
      refine ⟨rfl, ?_, fun j hj => ?_⟩
      · have h1 := h b (by rintro rfl; exact lt_asymm ha hb)
        rw [hcoef i b hb.ne] at h1
        by_contra hlt
        exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos hb (sub_pos.2 (not_le.1 hlt))))
      · have h1 := h j (by rintro rfl; exact ha.ne' hj)
        rwa [hj, mul_zero, sub_zero] at h1
    · rintro ⟨rfl, hK⟩ j hj
      rcases lt_trichotomy (w j) 0 with h | h | h
      · rw [hcoef i j h.ne]
        exact mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.2 ((hbmax j h).trans hK.1))
      · rw [h, mul_zero, sub_zero]
        exact hK.2 j h
      · rw [hcoef i j h.ne']
        exact mul_nonneg h.le (sub_nonneg.2 (hamin j h))
  have hneg : ∀ i, w i < 0 → (p ∈ cone (v ∘ i.succAbove) ↔ i = b ∧ K) := by
    intro i hi
    rw [mem_cone_iff hw hc hi.ne (hdet hi.ne)]
    constructor
    · intro h
      have hib : i = b := by
        by_contra hne
        have h1 := h b (Ne.symm hne)
        rw [hcoef i b hb.ne] at h1
        refine hne (ht hi.ne hb.ne (le_antisymm (hbmax i hi) ?_))
        by_contra hlt
        exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos hb (sub_pos.2 (not_le.1 hlt))))
      subst hib
      refine ⟨rfl, ?_, fun j hj => ?_⟩
      · have h1 := h a (by rintro rfl; exact lt_asymm ha hb)
        rw [hcoef i a ha.ne'] at h1
        exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h1 ha)
      · have h1 := h j (by rintro rfl; exact hb.ne hj)
        rwa [hj, mul_zero, sub_zero] at h1
    · rintro ⟨rfl, hK⟩ j hj
      rcases lt_trichotomy (w j) 0 with h | h | h
      · rw [hcoef i j h.ne]
        exact mul_nonneg_of_nonpos_of_nonpos h.le (sub_nonpos.2 (hbmax j h))
      · rw [h, mul_zero, sub_zero]
        exact hK.2 j h
      · rw [hcoef i j h.ne']
        exact mul_nonneg h.le (sub_nonneg.2 (hK.1.trans (hamin j h)))
  have key : ∀ i, (SignType.sign (w i) : ℝ) * (if p ∈ cone (v ∘ i.succAbove) then 1 else 0) =
      (if i = a then if K then 1 else 0 else 0) - (if i = b then if K then 1 else 0 else 0) := by
    intro i
    rcases lt_trichotomy (w i) 0 with h | h | h
    · have hia : i ≠ a := by
        rintro rfl
        exact lt_asymm ha h
      rw [sign_neg h, if_neg hia]
      simp only [hneg i h, ite_and]
      split_ifs <;> simp
    · have hia : i ≠ a := by
        rintro rfl
        exact ha.ne' h
      have hib : i ≠ b := by
        rintro rfl
        exact hb.ne h
      simp [h, hia, hib]
    · have hib : i ≠ b := by
        rintro rfl
        exact lt_asymm hb h
      rw [sign_pos h, if_neg hib]
      simp only [hpos i h, ite_and]
      split_ifs <;> simp
  rw [sum_congr rfl fun i _ => key i, sum_sub_distrib, sum_ite_eq', sum_ite_eq']
  simp

end Published2.StraightSimplex
