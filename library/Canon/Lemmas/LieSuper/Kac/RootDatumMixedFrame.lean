/-
The root datum of `osp(2m + 1 | 2n)` from two orthogonal frames and one odd root of length zero.
-/
import Canon.Lemmas.LieSuper.Kac.RootDatumMixed
import Canon.Lemmas.LieSuper.Kac.RootDatumBasic

/-!
# Recognising the root datum of `osp(2m + 1 | 2n)`

Let `ε i` be orthogonal even roots of non-zero length `c` and `δ j` orthogonal odd roots of
length `-c` of a root datum, the two families orthogonal to each other, such that the vectors
`±ε i ± ε k` (`i ≠ k`) are even roots and, with the `±ε i`, are all the even roots whose product
with some `ε i` is not zero, and such that the vectors `±δ j ± δ l` (`j ≠ l`) are even roots and,
with the `±2 δ j`, are all the even roots whose product with some `δ j` is not zero.  If one
vector `ε i + δ j` is an odd root, then the root datum is that of `osp(2m + 1 | 2n)` in these
coordinates (`LieSuperalgebraB.SuperRootDatum.IsTypeB`).

## Main statements

* `LieSuperalgebraB.SuperRootDatum.isMixedFrame_of_frames`: the frames form a mixed frame.
* `LieSuperalgebraB.SuperRootDatum.isTypeB_of_frames`: the root datum has type `B`.
-/

namespace LieSuperalgebraB

namespace SuperRootDatum

variable {K : Type*} [Field K] [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]

section Frames

variable (D : SuperRootDatum K V) {m n : ℕ} (ε : Fin m → V) (δ : Fin n → V) (c : K)

/-- Let `ε i` be orthogonal even roots of length `c` and `δ j` orthogonal vectors of length `-c`,
the two families orthogonal to each other, such that the vectors `±ε i ± ε k` (`i ≠ k`) and
`±δ j ± δ l` (`j ≠ l`) are even roots.  Then all the vectors `±ε i + δ j` are odd roots as soon
as one vector `ε i + δ j` is one. -/
theorem smul_add_mem_odd_of_frames
    (hεε : ∀ i k, D.form (ε i) (ε k) = if i = k then c else 0)
    (hδδ : ∀ j l, D.form (δ j) (δ l) = if j = l then -c else 0)
    (hεδ : ∀ i j, D.form (ε i) (δ j) = 0) (hε : ∀ i, ε i ∈ D.even)
    (hεε' : ∀ i k, i ≠ k → ∀ s t : K, IsSign s → IsSign t → s • ε i + t • ε k ∈ D.even)
    (hδδ' : ∀ j l, j ≠ l → ∀ s t : K, IsSign s → IsSign t → s • δ j + t • δ l ∈ D.even)
    (i₀ : Fin m) (j₀ : Fin n) (ha : ε i₀ + δ j₀ ∈ D.odd) {s : K} (hs : IsSign s) (i : Fin m)
    (j : Fin n) : s • ε i + δ j ∈ D.odd := by
  have hδε : ∀ j i, D.form (δ j) (ε i) = 0 := fun j i => by rw [D.form_symm, hεδ]
  -- the first index
  have h1 : ε i + δ j₀ ∈ D.odd := by
    rcases eq_or_ne i₀ i with rfl | hne
    · exact ha
    · have he : ε i₀ - ε i ∈ D.even := by
        have := hεε' i₀ i hne 1 (-1) (Or.inl rfl) (Or.inr rfl)
        rwa [one_smul, neg_one_smul, ← sub_eq_add_neg] at this
      have h2 := D.sub_mem_odd_of_pos he ha (n := 1) (by
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hεε, hδε,
          if_neg hne, if_neg (Ne.symm hne), if_true]
        push_cast
        ring) one_pos
      rwa [show ε i₀ + δ j₀ - (ε i₀ - ε i) = ε i + δ j₀ by abel] at h2
  -- the second index
  have h2 : ε i + δ j ∈ D.odd := by
    rcases eq_or_ne j₀ j with rfl | hne
    · exact h1
    · have he : δ j₀ - δ j ∈ D.even := by
        have := hδδ' j₀ j hne 1 (-1) (Or.inl rfl) (Or.inr rfl)
        rwa [one_smul, neg_one_smul, ← sub_eq_add_neg] at this
      have h3 := D.sub_mem_odd_of_pos he h1 (n := 1) (by
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hδδ, hεδ,
          if_neg hne, if_neg (Ne.symm hne), if_true]
        push_cast
        ring) one_pos
      rwa [show ε i + δ j₀ - (δ j₀ - δ j) = ε i + δ j by abel] at h3
  -- the sign
  rcases hs with rfl | rfl
  · rwa [one_smul]
  · obtain ⟨k, hk, hmem⟩ := D.exists_int_odd (hε i) h2
    have hk2 : k = 2 := D.int_eq_of_mul_form_eq (hε i) (by
      rw [← hk]
      simp only [map_add, LinearMap.add_apply, hεε, hδε, if_true]
      push_cast
      ring)
    subst hk2
    rwa [show ε i + δ j - (2 : ℤ) • ε i = (-1 : K) • ε i + δ j by
      rw [two_smul, neg_one_smul]; abel] at hmem

/-- Two orthogonal frames `ε` of even roots of non-zero length `c` and `δ` of odd roots of length
`-c`, orthogonal to each other, such that the `±ε i ± ε k` and the `±ε i` are the even roots not
orthogonal to `ε` and the `±δ j ± δ l` and the `±2 δ j` those not orthogonal to `δ`, form a mixed
frame as soon as one vector `ε i + δ j` is an odd root: the set `X` is that of the `±ε i`, the
set `P` that of the `±ε i ± ε k` and the `±ε i`. -/
theorem isMixedFrame_of_frames (hc : c ≠ 0)
    (hεε : ∀ i k, D.form (ε i) (ε k) = if i = k then c else 0)
    (hδδ : ∀ j l, D.form (δ j) (δ l) = if j = l then -c else 0)
    (hεδ : ∀ i j, D.form (ε i) (δ j) = 0) (hε : ∀ i, ε i ∈ D.even)
    (hεε' : ∀ i k, i ≠ k → ∀ s t : K, IsSign s → IsSign t → s • ε i + t • ε k ∈ D.even)
    (hΦε : ∀ v ∈ D.even, (∃ i, D.form v (ε i) ≠ 0) →
      (∃ i k, ∃ s t : K, i ≠ k ∧ IsSign s ∧ IsSign t ∧ v = s • ε i + t • ε k) ∨
        ∃ i, ∃ s : K, IsSign s ∧ v = s • ε i)
    (hδ : ∀ j, δ j ∈ D.odd)
    (hδδ' : ∀ j l, j ≠ l → ∀ s t : K, IsSign s → IsSign t → s • δ j + t • δ l ∈ D.even)
    (hΦδ : ∀ v ∈ D.even, (∃ j, D.form v (δ j) ≠ 0) →
      (∃ j l, ∃ s t : K, j ≠ l ∧ IsSign s ∧ IsSign t ∧ v = s • δ j + t • δ l) ∨
        ∃ j, ∃ s : K, IsSign s ∧ v = (2 * s) • δ j)
    (i₀ : Fin m) (j₀ : Fin n) (ha : ε i₀ + δ j₀ ∈ D.odd) :
    D.IsMixedFrame δ (-c) {v | ∃ i, ∃ s : K, IsSign s ∧ v = s • ε i}
      {v | (∃ i k, ∃ s t : K, i ≠ k ∧ IsSign s ∧ IsSign t ∧ v = s • ε i + t • ε k) ∨
        ∃ i, ∃ s : K, IsSign s ∧ v = s • ε i} := by
  have hδε : ∀ j i, D.form (δ j) (ε i) = 0 := fun j i => by rw [D.form_symm, hεδ]
  have hsε : ∀ i, ∀ s : K, IsSign s → s • ε i ∈ D.even := by
    rintro i s (rfl | rfl)
    · rw [one_smul]
      exact hε i
    · rw [neg_one_smul]
      exact D.neg_mem_even _ (hε i)
  refine
    { ne_zero := neg_ne_zero.mpr hc
      form_δ := hδδ
      nonempty := ⟨ε i₀, i₀, 1, Or.inl rfl, (one_smul _ _).symm⟩
      subset := fun v hv => Or.inr hv
      subset_even := ?_
      neg_mem := ?_
      form_self := ?_
      form_δ_right := ?_
      frameRoot_mem := ?_
      δ_mem := hδ
      add_mem := ?_
      frameRoot_of_form_ne_zero := fun g hg j hj => hΦδ g hg ⟨j, hj⟩
      form_eq_zero := ?_
      mem_of_form_self := ?_
      mem_span := ?_
      eq_zero_of_form := ?_ }
  · rintro v (⟨i, k, s, t, hik, hs, ht, rfl⟩ | ⟨i, s, hs, rfl⟩)
    · exact hεε' i k hik s t hs ht
    · exact hsε i s hs
  · rintro x ⟨i, s, hs, rfl⟩
    exact ⟨i, -s, hs.neg, (neg_smul _ _).symm⟩
  · rintro x ⟨i, s, hs, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hεε, if_true, neg_neg]
    linear_combination c * hs.mul_self
  · rintro x ⟨i, s, hs, rfl⟩ j
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hεδ, mul_zero]
  · rintro v (⟨j, l, s, t, hjl, hs, ht, rfl⟩ | ⟨j, s, hs, rfl⟩)
    · exact hδδ' j l hjl s t hs ht
    · have h2 : (2 : K) • δ j ∈ D.even := D.two_smul_mem_even _ (hδ j) (by
        rw [hδδ, if_pos rfl]
        exact neg_ne_zero.mpr hc)
      rcases hs with rfl | rfl
      · rwa [mul_one]
      · rw [mul_neg, mul_one, neg_smul]
        exact D.neg_mem_even _ h2
  · rintro x ⟨i, s, hs, rfl⟩ j
    exact D.smul_add_mem_odd_of_frames ε δ c hεε hδδ hεδ hε hεε' hδδ' i₀ j₀ ha hs i j
  · intro g hg hgP h hh
    by_contra hne
    refine hgP (hΦε g hg ?_)
    by_contra hcon
    push Not at hcon
    refine hne ?_
    rcases hh with ⟨i, k, s, t, -, -, -, rfl⟩ | ⟨i, s, -, rfl⟩
    · simp only [map_add, map_smul, smul_eq_mul, hcon, mul_zero, add_zero]
    · simp only [map_smul, smul_eq_mul, hcon, mul_zero]
  · rintro g (⟨i, k, s, t, hik, hs, ht, rfl⟩ | hg) hgg
    · exfalso
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hεε,
        if_neg hik, if_neg (Ne.symm hik), if_true, neg_neg] at hgg
      refine hc ?_
      linear_combination hgg - c * hs.mul_self - c * ht.mul_self
    · exact hg
  · rintro g (⟨i, k, s, t, -, hs, ht, rfl⟩ | hg)
    · exact Submodule.add_mem _ (Submodule.subset_span ⟨i, s, hs, rfl⟩)
        (Submodule.subset_span ⟨k, t, ht, rfl⟩)
    · exact Submodule.subset_span hg
  · intro v hv hvX
    have hle : Submodule.span K {v | ∃ i, ∃ s : K, IsSign s ∧ v = s • ε i} ≤
        Submodule.span K (Set.range ε) := by
      refine Submodule.span_le.mpr ?_
      rintro x ⟨i, s, -, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hle hv)
    have ha0 : ∀ k, a k = 0 := by
      intro k
      have h1 := hvX (ε k) ⟨k, 1, Or.inl rfl, (one_smul _ _).symm⟩
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hεε,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
      exact (mul_eq_zero.mp h1).resolve_right hc
    simp only [ha0, zero_smul, Finset.sum_const_zero]

/-- **Recognition of `osp(2m + 1 | 2n)`.**  Two orthogonal frames `ε` of even roots of non-zero
length `c` and `δ` of odd roots of length `-c`, orthogonal to each other, such that the
`±ε i ± ε k` and the `±ε i` are the even roots not orthogonal to `ε`, the `±δ j ± δ l` and the
`±2 δ j` those not orthogonal to `δ`, and such that one vector `ε i + δ j` is an odd root, are
the coordinates of a root datum of type `B`. -/
theorem isTypeB_of_frames (hc : c ≠ 0)
    (hεε : ∀ i k, D.form (ε i) (ε k) = if i = k then c else 0)
    (hδδ : ∀ j l, D.form (δ j) (δ l) = if j = l then -c else 0)
    (hεδ : ∀ i j, D.form (ε i) (δ j) = 0) (hε : ∀ i, ε i ∈ D.even)
    (hεε' : ∀ i k, i ≠ k → ∀ s t : K, IsSign s → IsSign t → s • ε i + t • ε k ∈ D.even)
    (hΦε : ∀ v ∈ D.even, (∃ i, D.form v (ε i) ≠ 0) →
      (∃ i k, ∃ s t : K, i ≠ k ∧ IsSign s ∧ IsSign t ∧ v = s • ε i + t • ε k) ∨
        ∃ i, ∃ s : K, IsSign s ∧ v = s • ε i)
    (hδ : ∀ j, δ j ∈ D.odd)
    (hδδ' : ∀ j l, j ≠ l → ∀ s t : K, IsSign s → IsSign t → s • δ j + t • δ l ∈ D.even)
    (hΦδ : ∀ v ∈ D.even, (∃ j, D.form v (δ j) ≠ 0) →
      (∃ j l, ∃ s t : K, j ≠ l ∧ IsSign s ∧ IsSign t ∧ v = s • δ j + t • δ l) ∨
        ∃ j, ∃ s : K, IsSign s ∧ v = (2 * s) • δ j)
    (i₀ : Fin m) (j₀ : Fin n) (ha : ε i₀ + δ j₀ ∈ D.odd) : D.IsTypeB m n ε δ c := by
  have h := D.isMixedFrame_of_frames ε δ c hc hεε hδδ hεδ hε hεε' hΦε hδ hδδ' hΦδ i₀ j₀ ha
  refine ⟨hc, hεε, hδδ, hεδ, fun v => ?_, fun v => ?_⟩
  · rw [h.mem_even_iff j₀ v]
    constructor
    · rintro ((h1 | h1) | (h1 | h1))
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr h1))
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · rintro (h1 | h1 | h1 | h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
  · rw [h.mem_odd_iff j₀ v]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨x, ⟨i, s, hs, rfl⟩, j, t, ht, rfl⟩
      exact ⟨i, j, s, t, hs, ht, rfl⟩
    · rintro ⟨i, j, s, t, hs, ht, rfl⟩
      exact ⟨s • ε i, ⟨i, s, hs, rfl⟩, j, t, ht, rfl⟩

end Frames

end SuperRootDatum

end LieSuperalgebraB
