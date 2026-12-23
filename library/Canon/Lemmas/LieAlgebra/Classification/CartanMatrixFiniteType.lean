/-
Cartan matrices of finite type: the conditions on an integer matrix that the classification of
Cartan matrices starts from, and the criteria showing that a matrix does not satisfy them.
-/
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Cartan matrices of finite type

A square integer matrix `M` is a Cartan matrix of finite type when its diagonal entries are `2`,
its other entries are nonpositive, `M i j = 0` implies `M j i = 0`, and for every nonzero vector
`x` with nonnegative entries some `x i * (M *ᵥ x) i` is positive. The last condition follows
from the positive definiteness of `diagonal d * M` for a positive diagonal matrix `diagonal d`,
which is how Cartan matrices of root systems satisfy it; it passes to principal submatrices, and
a nonzero vector `x ≥ 0` with `x i * (M *ᵥ x) i ≤ 0` for all `i` refutes it.

## Main definitions

* `CartanMatrix.IsFiniteType`: the conditions above.
* `CartanMatrix.IsIndecomposable`: the index set cannot be split into two parts with zero blocks
  between them.

## Main results

* `CartanMatrix.isFiniteType_of_posDef`: a symmetrisable positive definite generalised Cartan
  matrix is of finite type.
* `CartanMatrix.IsFiniteType.submatrix`: principal submatrices are of finite type.
* `CartanMatrix.IsFiniteType.mul_lt_four`: `M i j * M j i < 4` for `i ≠ j`.
* `CartanMatrix.IsFiniteType.false_of_chain`: a chain of vertices carrying at each end a load
  (two further neighbours, or a neighbour joined by a multiple bond) does not occur.
-/

namespace CartanMatrix

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {M : Matrix ι ι ℤ}

/-- An integer matrix is a *Cartan matrix of finite type* when its diagonal entries are `2`, its
off-diagonal entries are nonpositive, its zero pattern is symmetric, and every nonzero vector `x`
with nonnegative entries has an index `i` with `x i * (M *ᵥ x) i` positive. -/
structure IsFiniteType (M : Matrix ι ι ℤ) : Prop where
  /-- The diagonal entries are `2`. -/
  diag : ∀ i, M i i = 2
  /-- The off-diagonal entries are nonpositive. -/
  nonpos : ∀ i j, i ≠ j → M i j ≤ 0
  /-- The zero pattern is symmetric. -/
  zero_symm : ∀ i j, M i j = 0 → M j i = 0
  /-- No nonzero nonnegative vector `x` has `x i * (M *ᵥ x) i ≤ 0` for all `i`. -/
  exists_pos : ∀ x : ι → ℤ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∃ i, 0 < x i * (M *ᵥ x) i

omit [Fintype ι] in
/-- A square matrix is *indecomposable* when every set of indices that is closed under passing
from `i` to the indices `j` with `M j i ≠ 0`, and is not empty, is everything. -/
def IsIndecomposable (M : Matrix ι ι ℤ) : Prop :=
  ∀ (p : ι → Prop) (i j : ι), p i → (∀ i j, p i → M j i ≠ 0 → p j) → p j

/-- An integer matrix with diagonal entries `2`, nonpositive off-diagonal entries and symmetric
zero pattern, that becomes positive definite after multiplication by a positive diagonal matrix,
is a Cartan matrix of finite type. -/
theorem isFiniteType_of_posDef [DecidableEq ι] (hdiag : ∀ i, M i i = 2)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hzero : ∀ i j, M i j = 0 → M j i = 0) {d : ι → ℤ}
    (hd : ∀ i, 0 < d i) (hpos : (diagonal d * M).PosDef) : IsFiniteType M := by
  refine ⟨hdiag, hoff, hzero, fun x _ hx0 => ?_⟩
  by_contra hcon
  push Not at hcon
  refine (hpos.dotProduct_mulVec_pos hx0).not_ge ?_
  simp only [star_trivial, ← mulVec_mulVec, dotProduct, mulVec_diagonal]
  exact Finset.sum_nonpos fun i _ => by nlinarith [hcon i, hd i]

/-- A nonzero vector `x` with nonnegative entries and `x i * (M *ᵥ x) i ≤ 0` for all `i` shows
that `M` is not of finite type. -/
theorem not_isFiniteType_of_forall_le (x : ι → ℤ) (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0)
    (h : ∀ i, x i * (M *ᵥ x) i ≤ 0) : ¬ IsFiniteType M := fun hM => by
  obtain ⟨i, hi⟩ := hM.exists_pos x hx hx0
  exact (h i).not_gt hi

/-- A principal submatrix of a Cartan matrix of finite type, and more generally its pullback
along an injective map of the indices, is of finite type. -/
theorem IsFiniteType.submatrix (hM : IsFiniteType M) {f : κ → ι} (hf : Function.Injective f) :
    IsFiniteType (M.submatrix f f) := by
  refine ⟨fun i => hM.diag _, fun i j hij => hM.nonpos _ _ (hf.ne hij),
    fun i j h => hM.zero_symm _ _ h, fun x hx hx0 => ?_⟩
  have hext : ∀ k, Function.extend f x 0 (f k) = x k := fun k => hf.extend_apply _ _ _
  have hx' : ∀ i, 0 ≤ Function.extend f x 0 i := fun i => by
    by_cases hi' : ∃ k, f k = i
    · obtain ⟨k, rfl⟩ := hi'
      exact (hext k).symm ▸ hx k
    · simp [Function.extend_apply' _ _ _ hi']
  have hx0' : Function.extend f x 0 ≠ 0 := fun h0 => hx0 <| funext fun k => by
    rw [← hext k, h0]
    rfl
  obtain ⟨i, hi⟩ := hM.exists_pos _ hx' hx0'
  by_cases hi' : ∃ k, f k = i
  · obtain ⟨k, rfl⟩ := hi'
    refine ⟨k, ?_⟩
    have hsum : (M.submatrix f f *ᵥ x) k = (M *ᵥ Function.extend f x 0) (f k) :=
      Fintype.sum_of_injective f hf _ (fun j => M (f k) j * Function.extend f x 0 j)
        (fun j hj => by simp [Function.extend_apply' _ _ _ hj]) fun l => by simp [hext]
    rwa [hext, ← hsum] at hi
  · simp [Function.extend_apply' _ _ _ hi'] at hi

/-- Raising entries of a Cartan matrix of finite type, keeping the diagonal, the signs and the
symmetry of the zero pattern, gives a Cartan matrix of finite type. -/
theorem IsFiniteType.of_le {N : Matrix ι ι ℤ} (hM : IsFiniteType M) (hdiag : ∀ i, N i i = 2)
    (hoff : ∀ i j, i ≠ j → N i j ≤ 0) (hzero : ∀ i j, N i j = 0 → N j i = 0)
    (hle : ∀ i j, M i j ≤ N i j) : IsFiniteType N := by
  refine ⟨hdiag, hoff, hzero, fun x hx hx0 => ?_⟩
  obtain ⟨i, hi⟩ := hM.exists_pos x hx hx0
  have hxi : 0 < x i := by
    rcases (hx i).eq_or_lt with h | h
    · simp [← h] at hi
    · exact h
  have hle' : (M *ᵥ x) i ≤ (N *ᵥ x) i :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle i j) (hx j)
  exact ⟨i, hi.trans_le (mul_le_mul_of_nonneg_left hle' hxi.le)⟩

/-- For a Cartan matrix `M` of finite type and a nonzero vector `x` with nonnegative entries
there is an index `i` with `x i > 0` such that `2 * x i + ∑ j ∈ s, M i j * x j` is positive for
every finite set `s` of other indices. -/
theorem IsFiniteType.exists_forall_lt [DecidableEq ι] (hM : IsFiniteType M) (x : ι → ℤ)
    (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) :
    ∃ i, 0 < x i ∧ ∀ s : Finset ι, i ∉ s → 0 < 2 * x i + ∑ j ∈ s, M i j * x j := by
  obtain ⟨i, hi⟩ := hM.exists_pos x hx hx0
  have hxi : 0 < x i := by
    rcases (hx i).eq_or_lt with h | h
    · simp [← h] at hi
    · exact h
  refine ⟨i, hxi, fun s his => ?_⟩
  have hle : (M *ᵥ x) i ≤ ∑ j ∈ insert i s, M i j * x j :=
    Finset.sum_le_sum_of_subset_of_nonpos' (Finset.subset_univ _) fun j _ hj => by
      rw [Finset.mem_insert, not_or] at hj
      exact mul_nonpos_of_nonpos_of_nonneg (hM.nonpos i j (Ne.symm hj.1)) (hx j)
  rw [Finset.sum_insert his, hM.diag] at hle
  exact lt_of_lt_of_le ((mul_pos_iff_of_pos_left hxi).mp hi) hle

/-- In a Cartan matrix of finite type, `M i j * M j i < 4` for `i ≠ j`. -/
theorem IsFiniteType.mul_lt_four [DecidableEq ι] (hM : IsFiniteType M) {i j : ι} (hij : i ≠ j) :
    M i j * M j i < 4 := by
  by_contra hcon
  push Not at hcon
  have hi := hM.nonpos i j hij
  let x : ι → ℤ := fun k => if k = i then -M i j else if k = j then 2 else 0
  have hx : ∀ k, 0 ≤ x k := fun k => by
    simp only [x]
    split_ifs <;> omega
  have hx0 : x ≠ 0 := fun h => by simpa [x, hij.symm] using congrFun h j
  obtain ⟨k, hk, hks⟩ := hM.exists_forall_lt x hx hx0
  by_cases hki : k = i
  · subst hki
    have := hks {j} (by simpa using hij)
    simp only [x, Finset.sum_singleton, if_true, hij.symm, if_false] at this
    omega
  · by_cases hkj : k = j
    · subst hkj
      have := hks {i} (by simpa using hki)
      simp only [x, Finset.sum_singleton, if_true, hki, if_false] at this
      nlinarith
    · simp [x, hki, hkj] at hk

/-- The chain criterion: a Cartan matrix of finite type has no chain of vertices `c 0, …, c m`,
consecutive ones joined, with a load at each end. A load at an end `c k` is a set `L` of
vertices off the chain, with weights `y j ≥ 0`, such that `∑ j ∈ L, M (c k) j * y j ≤ -2` and
`y j + M j (c k) ≤ 0` for `j ∈ L`: two neighbours of weight one, or one neighbour joined by a
double bond (of weight one or two, according to the direction of the bond). The two loads have
no vertex in common. -/
theorem IsFiniteType.false_of_chain [DecidableEq ι] (hM : IsFiniteType M) {m : ℕ}
    (c : Fin (m + 1) → ι) (hc : Function.Injective c)
    (hstep : ∀ k : Fin m, M (c k.castSucc) (c k.succ) ≤ -1 ∧ M (c k.succ) (c k.castSucc) ≤ -1)
    (L R : Finset ι) (hL : ∀ j ∈ L, ∀ k, c k ≠ j) (hR : ∀ j ∈ R, ∀ k, c k ≠ j)
    (hLR : Disjoint L R) (y : ι → ℤ) (hy : ∀ j, 0 ≤ y j)
    (hL1 : ∑ j ∈ L, M (c 0) j * y j ≤ -2) (hL2 : ∀ j ∈ L, y j + M j (c 0) ≤ 0)
    (hR1 : ∑ j ∈ R, M (c (Fin.last m)) j * y j ≤ -2)
    (hR2 : ∀ j ∈ R, y j + M j (c (Fin.last m)) ≤ 0) : False := by
  let x : ι → ℤ := fun j => if ∃ k, c k = j then 2 else if j ∈ L ∨ j ∈ R then y j else 0
  have hxc : ∀ k, x (c k) = 2 := fun k => if_pos ⟨k, rfl⟩
  have hLc : ∀ j ∈ L, ¬∃ k, c k = j := fun j hj ⟨k, hk⟩ => hL j hj k hk
  have hRc : ∀ j ∈ R, ¬∃ k, c k = j := fun j hj ⟨k, hk⟩ => hR j hj k hk
  have hxL : ∀ j ∈ L, x j = y j := fun j hj => by
    simp only [x]
    rw [if_neg (hLc j hj), if_pos (Or.inl hj)]
  have hxR : ∀ j ∈ R, x j = y j := fun j hj => by
    simp only [x]
    rw [if_neg (hRc j hj), if_pos (Or.inr hj)]
  have hx : ∀ j, 0 ≤ x j := fun j => by
    simp only [x]
    split_ifs <;> simp [hy]
  have hx0 : x ≠ 0 := fun h => by simpa [hxc] using congrFun h (c 0)
  obtain ⟨i, hi, his⟩ := hM.exists_forall_lt x hx hx0
  by_cases hic : ∃ k, c k = i
  · obtain ⟨k, rfl⟩ := hic
    have left : ∃ s : Finset ι, c k ∉ s ∧ ∑ j ∈ s, M (c k) j * x j ≤ -2 ∧
        ∀ j ∈ s, j ∈ L ∨ ∃ k' : Fin (m + 1), k'.val < k.val ∧ c k' = j := by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k₁, rfl⟩
      · exact ⟨L, fun h => hL _ h 0 rfl,
          (Finset.sum_congr rfl fun j hj => by rw [hxL j hj]).trans_le hL1, fun j hj => .inl hj⟩
      · refine ⟨{c k₁.castSucc}, ?_, ?_, fun j hj => .inr ⟨k₁.castSucc, by simp, ?_⟩⟩
        · simpa using hc.ne (Fin.castSucc_lt_succ (i := k₁)).ne'
        · rw [Finset.sum_singleton, hxc]
          linarith [(hstep k₁).2]
        · simpa using (Finset.mem_singleton.mp hj).symm
    have right : ∃ s : Finset ι, c k ∉ s ∧ ∑ j ∈ s, M (c k) j * x j ≤ -2 ∧
        ∀ j ∈ s, j ∈ R ∨ ∃ k' : Fin (m + 1), k.val < k'.val ∧ c k' = j := by
      rcases Fin.eq_castSucc_or_eq_last k with ⟨k₂, rfl⟩ | rfl
      · refine ⟨{c k₂.succ}, ?_, ?_, fun j hj => .inr ⟨k₂.succ, by simp, ?_⟩⟩
        · simpa using hc.ne (Fin.castSucc_lt_succ (i := k₂)).ne
        · rw [Finset.sum_singleton, hxc]
          linarith [(hstep k₂).1]
        · simpa using (Finset.mem_singleton.mp hj).symm
      · exact ⟨R, fun h => hR _ h _ rfl,
          (Finset.sum_congr rfl fun j hj => by rw [hxR j hj]).trans_le hR1, fun j hj => .inl hj⟩
    obtain ⟨s, hs, hsum, hsL⟩ := left
    obtain ⟨t, ht, htum, htR⟩ := right
    have hst : Disjoint s t := Finset.disjoint_left.mpr fun j hjs hjt => by
      rcases hsL j hjs with hjL | ⟨k', hk', rfl⟩
      · rcases htR j hjt with hjR | ⟨k'', -, rfl⟩
        · exact Finset.disjoint_left.mp hLR hjL hjR
        · exact hL _ hjL k'' rfl
      · rcases htR _ hjt with hjR | ⟨k'', hk'', h⟩
        · exact hR _ hjR k' rfl
        · have := congrArg Fin.val (hc h)
          omega
    have := his (s ∪ t) (by simp [hs, ht])
    rw [Finset.sum_union hst, hxc] at this
    omega
  · have hiLR : i ∈ L ∨ i ∈ R := by
      by_contra h
      simp only [x] at hi
      rw [if_neg hic, if_neg h] at hi
      exact lt_irrefl _ hi
    rcases hiLR with hiL | hiR
    · have := his {c 0} (by simpa using fun h => hL i hiL 0 h.symm)
      rw [Finset.sum_singleton, hxc, hxL i hiL] at this
      linarith [hL2 i hiL]
    · have := his {c (Fin.last m)} (by simpa using fun h => hR i hiR _ h.symm)
      rw [Finset.sum_singleton, hxc, hxR i hiR] at this
      linarith [hR2 i hiR]

/-- A Cartan matrix of finite type has a row with positive sum: an index `v` such that
`2 + ∑ j ∈ s, M v j` is positive for every finite set `s` of other indices. -/
theorem IsFiniteType.exists_forall_sum_pos [DecidableEq ι] [Nonempty ι] (hM : IsFiniteType M) :
    ∃ v, ∀ s : Finset ι, v ∉ s → 0 < 2 + ∑ j ∈ s, M v j := by
  obtain ⟨v, -, hv⟩ := hM.exists_forall_lt 1 (fun _ => zero_le_one) one_ne_zero
  exact ⟨v, fun s hs => by simpa using hv s hs⟩

end CartanMatrix
