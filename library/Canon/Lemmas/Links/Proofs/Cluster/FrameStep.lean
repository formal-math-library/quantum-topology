import Canon.Lemmas.Cluster.FiniteType.FramePolygon
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Mutation of an exchange matrix with a family of columns

`Cluster.frameStep` mutates an exchange matrix together with a family of integer column vectors. It
adds to the other columns multiples of the column `k` that are read off the sign of this column.
`Cluster.matrixMutation` mutates the extended exchange matrix, with the exchange matrix in the upper
rows and the column vectors in the lower ones. The two agree when the entries of the column `k` do
not have different signs, as is the case for the `c`-vectors of a seed.

## Main results

* `Published.Links.Cluster.frameStep_iff`: the columns for which the two mutations agree.
* `Published.Links.Cluster.frameStep_of_frame`: they agree on frames of roots.
* `Published.Links.Cluster.exists_frameStep_ne`: a column with entries of both signs for which they
  differ.
-/

namespace Published.Links.Cluster

open _root_.Cluster Matrix

variable {ι : Type*} [DecidableEq ι]

/-- The extended exchange matrix of an exchange matrix and a family of column vectors. -/
def extend (p : Matrix ι ι ℤ × (ι → ι → ℤ)) : Matrix (ι ⊕ ι) ι ℤ :=
  fromRows p.1 (of p.2)ᵀ

/-- **`Cluster.frameStep` agrees with `Cluster.matrixMutation`** at `k` exactly when the column `k`
has no two entries of different signs or the row `k` of the exchange matrix vanishes off the
diagonal. -/
theorem frameStep_iff (B : Matrix ι ι ℤ) (C : ι → ι → ℤ) (k : ι) :
    extend (frameStep (B, C) k) = matrixMutation Sum.inl (extend (B, C)) k ↔
      (∀ i, 0 ≤ C k i) ∨ (∀ i, C k i ≤ 0) ∨ ∀ j, j ≠ k → B k j = 0 := by
  have h : extend (frameStep (B, C) k) = matrixMutation Sum.inl (extend (B, C)) k ↔
      ∀ i j, j ≠ k → max (columnSign (C k) * B k j) 0 * C k i =
        C k i * max (B k j) 0 + max (-C k i) 0 * B k j := by
    rw [← Matrix.ext_iff, Sum.forall]
    constructor
    · rintro ⟨-, h⟩ i j hj
      simpa [extend, frameStep, columnMutation, matrixMutation, hj, exchangeTerm_eq] using h i j
    · refine fun h => ⟨fun i j => ?_, fun i j => ?_⟩
      · simp [extend, frameStep, matrixMutation]
      · rcases eq_or_ne j k with rfl | hj
        · simp [extend, frameStep, columnMutation, matrixMutation]
        · simpa [extend, frameStep, columnMutation, matrixMutation, hj, exchangeTerm_eq]
            using h i j hj
  have hneg : ∀ b c : ℤ, c ≤ 0 → max (-1 * b) 0 * c = c * max b 0 + max (-c) 0 * b := by
    intro b c hc
    have hb : max b 0 - max (-b) 0 = b := by omega
    rw [max_eq_left (neg_nonneg.2 hc), neg_one_mul]
    linear_combination -c * hb
  rw [h]
  constructor
  · refine fun h => by_contra fun hn => ?_
    push Not at hn
    obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩, j, hj, hb⟩ := hn
    have hs : columnSign (C k) = -1 := if_neg fun hp => (hp.1 i).not_gt hi
    have h1 := h i' j hj
    rw [hs, max_eq_right (neg_nonpos.2 hi'.le), zero_mul, add_zero, mul_comm,
      mul_right_inj' hi'.ne', neg_one_mul] at h1
    omega
  · rintro (h0 | h0 | h0) i j hj
    · by_cases hp : C k = 0
      · simp [hp]
      · rw [columnSign, if_pos ⟨h0, hp⟩, one_mul, max_eq_right (neg_nonpos.2 (h0 i)), zero_mul,
          add_zero, mul_comm]
    · have hs : columnSign (C k) = -1 := if_neg fun hp => hp.2 (funext fun i =>
        le_antisymm (h0 i) (hp.1 i))
      rw [hs, hneg _ _ (h0 i)]
    · simp [h0 j hj]

/-- On frames of roots, which contain the frames of `c`-vectors in finite type, `Cluster.frameStep`
is `Cluster.matrixMutation`. -/
theorem frameStep_of_frame [Fintype ι] {M : PosCartan ι} {r : ι → ℕ} {B : Matrix ι ι ℤ}
    {C : ι → ι → ℤ} (h : M.Frame r B C) (k : ι) :
    extend (frameStep (B, C) k) = matrixMutation Sum.inl (extend (B, C)) k := by
  rw [frameStep_iff]
  by_cases hk : IsPosVec (C k)
  · exact .inl hk.1
  · exact .inr (.inl fun i => neg_nonneg.1 ((h.neg_of_not_pos hk).1 i))

/-- The two mutations differ for a column whose two entries have different signs. -/
theorem exists_frameStep_ne : ∃ (B : Matrix (Fin 2) (Fin 2) ℤ) (C : Fin 2 → Fin 2 → ℤ),
    extend (frameStep (B, C) 0) ≠ matrixMutation Sum.inl (extend (B, C)) 0 := by
  refine ⟨!![0, 1; -1, 0], ![![1, -1], ![0, 1]], fun h => ?_⟩
  have := (frameStep_iff _ _ _).1 h
  revert this
  decide

end Published.Links.Cluster
