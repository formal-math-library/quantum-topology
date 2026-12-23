import Canon.Lemmas.Hyperbolic.Rigidity.LineLimit
import Canon.Published.Geometry.QuasiIsometricEmbedding

/-!
# Quasi-geodesic lines as quasi-isometric embeddings of the integers

A discrete quasi-geodesic line in hyperbolic space is a quasi-isometric embedding
`Published.Geometry.IsQuasiIsometricEmbedding` of the integers. The condition
`Hyperbolic.HalfSpaceModel.IsQuasiLine` on a sequence of points bounds the distances of consecutive
points from above and the distances of any two points from below. For a positive multiplicative
constant the two conditions single out the same sequences.

## Main results

* `Published.Links.QuasiLine.exists_isQuasiLine_iff`: the same sequences are quasi-geodesic lines.
* `Published.Links.QuasiLine.isQuasiLine_of_isQuasiIsometricEmbedding`,
  `Published.Links.QuasiLine.isQuasiIsometricEmbedding_of_isQuasiLine`: the constants.
* `Published.Links.QuasiLine.isQuasiLine_const`: without a positive constant the second condition
  also holds for constant sequences.
-/

namespace Published.Links.QuasiLine

open Hyperbolic HalfSpaceModel Geometry

variable {n : ℕ} {q : ℤ → HalfSpaceModel n} {S L C : ℝ}

/-- An `(L, C)`-quasi-isometric embedding of the integers has steps of length at most `L + C`. -/
theorem isQuasiLine_of_isQuasiIsometricEmbedding (h : IsQuasiIsometricEmbeddingWith L C q) :
    IsQuasiLine (L + C) L C q where
  step i := by
    refine (h.dist_le i (i + 1)).trans_eq ?_
    rw [Int.dist_eq]
    simp
  sep i j hij := by
    refine le_trans (le_of_eq ?_) (h.le_dist i j)
    have h' : ((i : ℝ) - j) ≤ 0 := sub_nonpos.2 (by exact_mod_cast hij)
    rw [Int.dist_eq, abs_of_nonpos h', div_eq_inv_mul]
    push_cast
    ring

/-- A sequence of steps of length at most `S` moves at most `S` times the difference of the
indices. -/
theorem dist_le_of_isQuasiLine (h : IsQuasiLine S L C q) (i : ℤ) (m : ℕ) :
    dist (q i) (q (i + m)) ≤ S * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h' := h.step (i + m)
    push_cast
    rw [← add_assoc]
    linarith [dist_triangle (q i) (q (i + m)) (q (i + m + 1))]

/-- A sequence with steps of length at most `S` and distances at least `|i - j| / L - C`, where
`L > 0`, is a quasi-isometric embedding of the integers. -/
theorem isQuasiIsometricEmbedding_of_isQuasiLine (hL : 0 < L) (h : IsQuasiLine S L C q) :
    IsQuasiIsometricEmbeddingWith (max 1 (max L S)) (max C 0) q := by
  have key : ∀ i j : ℤ, i ≤ j → (max 1 (max L S))⁻¹ * dist i j - max C 0 ≤ dist (q i) (q j) ∧
      dist (q i) (q j) ≤ max 1 (max L S) * dist i j + max C 0 := by
    intro i j hij
    obtain ⟨m, rfl⟩ := Int.exists_add_of_le hij
    have hd : dist i (i + m) = m := by
      rw [Int.dist_eq]
      simp
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have h1 := h.sep i (i + m) hij
    have h2 := dist_le_of_isQuasiLine h i m
    rw [add_sub_cancel_left, Int.cast_natCast, div_eq_inv_mul] at h1
    rw [hd]
    constructor
    · have h3 : (max 1 (max L S))⁻¹ ≤ L⁻¹ :=
        inv_anti₀ hL ((le_max_left L S).trans (le_max_right _ _))
      linarith [mul_le_mul_of_nonneg_right h3 hm, le_max_left C 0]
    · have h3 : S ≤ max 1 (max L S) := (le_max_right L S).trans (le_max_right _ _)
      linarith [mul_le_mul_of_nonneg_right h3 hm, le_max_right C 0]
  refine ⟨le_max_left _ _, le_max_right _ _, fun i j => ?_, fun i j => ?_⟩
  · rcases le_total i j with hij | hij
    · exact (key i j hij).1
    · rw [dist_comm i, dist_comm (q i)]
      exact (key j i hij).1
  · rcases le_total i j with hij | hij
    · exact (key i j hij).2
    · rw [dist_comm i, dist_comm (q i)]
      exact (key j i hij).2

/-- The quasi-geodesic lines `Hyperbolic.HalfSpaceModel.IsQuasiLine` of hyperbolic space are the
quasi-isometric embeddings `Published.Geometry.IsQuasiIsometricEmbedding` of the integers: a
sequence of points satisfies the first condition for some constants, the multiplicative one
positive, exactly when it satisfies the second. -/
theorem exists_isQuasiLine_iff (q : ℤ → HalfSpaceModel n) :
    (∃ S L C : ℝ, 0 < L ∧ IsQuasiLine S L C q) ↔ IsQuasiIsometricEmbedding q := by
  constructor
  · rintro ⟨S, L, C, hL, h⟩
    exact ⟨_, _, isQuasiIsometricEmbedding_of_isQuasiLine hL h⟩
  · rintro ⟨L, C, h⟩
    exact ⟨_, L, C, one_pos.trans_le h.one_le, isQuasiLine_of_isQuasiIsometricEmbedding h⟩

/-- For the multiplicative constant `0` the condition `Hyperbolic.HalfSpaceModel.IsQuasiLine` holds
for constant sequences, which are not quasi-isometric embeddings of the integers. -/
theorem isQuasiLine_const (p : HalfSpaceModel n) :
    IsQuasiLine 0 0 0 (fun _ => p) ∧ ¬ IsQuasiIsometricEmbedding fun _ : ℤ => p := by
  refine ⟨⟨fun _ => (dist_self p).le, fun i j _ => ?_⟩, ?_⟩
  · rw [div_zero, sub_zero]
    exact dist_nonneg
  · rintro ⟨L, C, h⟩
    obtain ⟨m, hm⟩ := exists_nat_gt (L * C)
    have h' := h.le_dist 0 m
    have hL : 0 < L := one_pos.trans_le h.one_le
    rw [dist_self, Int.dist_eq, sub_nonpos, inv_mul_le_iff₀ hL] at h'
    simp at h'
    linarith

end Published.Links.QuasiLine
