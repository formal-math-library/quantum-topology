import Canon.Cluster.CartanCounterpart
import Canon.Lemmas.Cluster.FiniteType.CartanBridge

/-!
# Two criteria for a Cartan matrix to be of finite type

The predicate `CartanMatrix.IsFiniteType` asks of a generalized Cartan matrix `M` that every nonzero
vector `x` with nonnegative entries have an index `i` at which `x i * (M *ᵥ x) i` is positive. The
predicate `Matrix.IsFiniteTypeCartan` asks that the principal minors of `M` be positive. This file
proves that the two are equivalent.

To obtain the positivity of the minors, let `x` be column `k` of the adjugate of `M`. Then `M *ᵥ x`
is `M.det` times the unit vector at `k`, and `x k` is a smaller principal minor, positive by
induction. The condition on vectors shows that `x` has nonnegative entries when it is applied to the
negative part of `x`, and that `M.det` is positive when it is applied to `x`.

## Main results

* `Published.Links.FiniteTypeCartan.det_pos`: the determinant of a matrix that satisfies
  `CartanMatrix.IsFiniteType` is positive.
* `Published.Links.FiniteTypeCartan.isFiniteType_iff`: the two predicates agree.
-/

namespace Published.Links.FiniteTypeCartan

open Matrix

universe u

/-- If `M` satisfies `CartanMatrix.IsFiniteType` and `M *ᵥ x` is nonnegative at the indices where
`x` is negative, then there are no such indices. -/
theorem nonneg_of_mulVec_nonneg {ι : Type u} [Fintype ι] {M : Matrix ι ι ℤ}
    (hM : CartanMatrix.IsFiniteType M) {x : ι → ℤ} (hx : ∀ i, x i < 0 → 0 ≤ (M *ᵥ x) i) (i : ι) :
    0 ≤ x i := by
  by_contra hi
  obtain ⟨j, hj⟩ := hM.exists_pos (fun i => max (-x i) 0) (fun _ => le_max_right _ _)
    fun h => hi (by have := congrFun h i; simp only [Pi.zero_apply] at this; omega)
  have hxj : x j < 0 := by
    by_contra hxj
    simp [max_eq_right (neg_nonpos.2 (not_lt.1 hxj))] at hj
  have hsum : (M *ᵥ fun i => max (-x i) 0) j + (M *ᵥ x) j ≤ 0 := by
    rw [← Pi.add_apply, ← mulVec_add]
    refine Finset.sum_nonpos fun k _ => ?_
    by_cases hk : j = k
    · subst hk
      simp [max_eq_left (neg_nonneg.2 hxj.le)]
    · refine mul_nonpos_of_nonpos_of_nonneg (hM.nonpos j k hk) ?_
      simp only [Pi.add_apply]
      omega
  have := (mul_pos_iff_of_pos_left (lt_max_of_lt_left (neg_pos.2 hxj))).1 hj
  linarith [hx j hxj]

/-- **The determinant of a Cartan matrix of finite type is positive**, finite type in the sense of
`CartanMatrix.IsFiniteType`. -/
theorem det_pos {ι : Type u} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}
    (hM : CartanMatrix.IsFiniteType M) : 0 < M.det := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih => ?_
  subst hn
  rcases isEmpty_or_nonempty ι with h | ⟨⟨k⟩⟩
  · simp
  have hk : 0 < M.adjugate k k := by
    rw [adjugate_apply, Cluster.det_updateRow_single_self]
    exact ih _ (Fintype.card_subtype_lt (x := k) (by simp)) (hM.submatrix Subtype.val_injective) rfl
  have hmul : ∀ i, (M *ᵥ fun j => M.adjugate j k) i = if i = k then M.det else 0 := fun i => by
    have := congrFun₂ M.mul_adjugate i k
    simpa [mul_apply, mulVec, dotProduct, one_apply] using this
  have hx : ∀ i, 0 ≤ M.adjugate i k := nonneg_of_mulVec_nonneg hM fun i hi => by
    rw [hmul, if_neg]
    rintro rfl
    exact hi.not_gt hk
  obtain ⟨i, hi⟩ := hM.exists_pos _ hx fun h => hk.ne' (congrFun h k)
  rw [hmul] at hi
  split_ifs at hi with h
  · subst h
    exact (mul_pos_iff_of_pos_left hk).1 hi
  · simp at hi

/-- **The two criteria for finite type agree**: an integer square matrix satisfies
`CartanMatrix.IsFiniteType` exactly when it satisfies `Matrix.IsFiniteTypeCartan`. -/
theorem isFiniteType_iff {ι : Type u} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    CartanMatrix.IsFiniteType M ↔ M.IsFiniteTypeCartan :=
  ⟨fun h => ⟨⟨h.diag, h.nonpos, fun i j => ⟨h.zero_symm i j, h.zero_symm j i⟩⟩,
    fun _ => det_pos (h.submatrix Subtype.val_injective)⟩,
   fun h => Cluster.cartanMatrixIsFiniteType_of_minors_pos h.1.diag h.1.nonpos
    (fun i j => (h.1.eq_zero_iff i j).1) h.2⟩

end Published.Links.FiniteTypeCartan
