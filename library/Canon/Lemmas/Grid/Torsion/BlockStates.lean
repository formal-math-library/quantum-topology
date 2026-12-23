/-
The states of a block in the upper right corner of a grid diagram.
-/
import Canon.Lemmas.Grid.Torsion.BlockSum
import Canon.Lemmas.Grid.Torsion.CollapsedModel

/-!
# The block states

Let a grid diagram of size `o + 1 + k` have the squares of the first `o` columns and of the last
one free of markings in the rows above `o`, except for an `X` in the top right square, and let
it have an `X` in the square `(o, o)`.  A block state sends the last `k` lines to themselves.
The block states span a subcomplex of the complex with all variables equal.

## Main definitions

* `Grid.Diagram.IsInsertion`: the hypotheses.
* `Grid.IsBlockState`, `Grid.blockProj`: the states and the projection on their span.

## Main results

* `Grid.Diagram.IsInsertion.blockProj_totalOp`: the subcomplex.
-/

open Fin

namespace Grid

variable {o k : ℕ}

/-- The state sends the lines after `o` to lines after `o`. -/
def IsBlockState (x : Equiv.Perm (Fin (o + 1 + k))) : Prop :=
  ∀ i : Fin (o + 1 + k), o < (i : ℕ) → o < (x i : ℕ)

instance (x : Equiv.Perm (Fin (o + 1 + k))) : Decidable (IsBlockState x) := by
  unfold IsBlockState
  infer_instance

/-- A block state also sends the first `o + 1` lines to themselves. -/
theorem IsBlockState.le_of_le {x : Equiv.Perm (Fin (o + 1 + k))} (hx : IsBlockState x)
    {i : Fin (o + 1 + k)} (hi : (i : ℕ) ≤ o) : (x i : ℕ) ≤ o := by
  by_contra hxi
  set s := Finset.univ.filter fun j : Fin (o + 1 + k) => o < (j : ℕ)
  have hsub : insert (x i) (s.image x) ⊆ s := by
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj
    · simpa [s] using hxi
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hj
      simpa [s] using hx l (by simpa [s] using hl)
  have hnot : x i ∉ s.image x := by
    simp only [Finset.mem_image, x.injective.eq_iff, exists_eq_right, s, Finset.mem_filter,
      Finset.mem_univ, true_and]
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ x.injective] at this
  omega

/-- The projection on the span of the block states. -/
noncomputable def blockProj (o k : ℕ) :
    States (o + 1 + k) →ₗ[Polynomial (ZMod 2)] States (o + 1 + k) :=
  Finsupp.linearCombination (Polynomial (ZMod 2)) fun x =>
    if IsBlockState x then Finsupp.single x 1 else 0

theorem blockProj_apply (z : States (o + 1 + k)) (y : Equiv.Perm (Fin (o + 1 + k))) :
    blockProj o k z y = if IsBlockState y then z y else 0 := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single x p =>
    rw [blockProj, Finsupp.linearCombination_single]
    by_cases hxy : x = y
    · subst hxy
      split_ifs <;> simp
    · split_ifs <;> simp [hxy]

theorem blockProj_blockProj (z : States (o + 1 + k)) :
    blockProj o k (blockProj o k z) = blockProj o k z := by
  ext1 y
  simp only [blockProj_apply]
  split_ifs <;> rfl

theorem blockProj_single (x : Equiv.Perm (Fin (o + 1 + k))) (p : Polynomial (ZMod 2)) :
    blockProj o k (Finsupp.single x p) = if IsBlockState x then Finsupp.single x p else 0 := by
  rw [blockProj, Finsupp.linearCombination_single]
  split_ifs <;> simp

namespace Diagram

variable {n : ℕ}

/-- The coefficient of a count of rectangles at a state. -/
theorem totalOp_single_one_apply (H : Diagram n) (v : Fin n → ℤ) (x y : Equiv.Perm (Fin n)) :
    H.totalOp v (Finsupp.single x 1) y = ∑ a, ∑ b,
      if (a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          rectVec H.X x a b = v) ∧ x * Equiv.swap a b = y then
        Polynomial.X ^ H.rectNumO x a b else 0 := by
  classical
  rw [totalOp_single, one_smul, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all

/-- A rectangle behind a coefficient that does not vanish. -/
theorem exists_of_totalOp_ne_zero {H : Diagram n} {v : Fin n → ℤ} {x y : Equiv.Perm (Fin n)}
    (h : H.totalOp v (Finsupp.single x 1) y ≠ 0) :
    ∃ a b, a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
      rectVec H.X x a b = v ∧ x * Equiv.swap a b = y := by
  rw [totalOp_single_one_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (ite_ne_right_iff.1 hb).1
  exact ⟨a, b, h1, h2, h3, h4⟩

/-- A rectangle without `X` avoids the squares of the `X`s. -/
theorem not_inArc_of_rectVec_eq_zero {σ x : Equiv.Perm (Fin n)} {a b : Fin n}
    (h : rectVec σ x a b = 0) (i : Fin n) : ¬ (InArc a b i ∧ InArc (x a) (x b) (σ i)) := by
  intro hi
  have := congrFun h i
  simp [rectVec, hi] at this

/-- The hypotheses on the diagram. -/
structure IsInsertion (H : Diagram (o + 1 + k)) : Prop where
  /-- The block has a line inside. -/
  k_ne_zero : k ≠ 0
  /-- The `X` of the lower left square of the block. -/
  X_corner : H.X (castAdd k (last o)) = castAdd k (last o)
  /-- The `X` of the top right square. -/
  X_top : H.X (blockTop o k) = blockTop o k
  /-- The `O`s of the first `o` columns lie in the rows up to `o`. -/
  O_le : ∀ c : Fin (o + 1 + k), (c : ℕ) < o → (H.O c : ℕ) ≤ o
  /-- The `X`s of the first `o` columns lie in the rows up to `o`. -/
  X_le : ∀ c : Fin (o + 1 + k), (c : ℕ) < o → (H.X c : ℕ) ≤ o
  /-- The `O` of the last column lies in the rows up to `o`. -/
  O_top : (H.O (blockTop o k) : ℕ) ≤ o

variable {H : Diagram (o + 1 + k)}

/-- **No rectangle without `X` joins the two sorts of lines** of a block state. -/
theorem IsInsertion.le_iff_le (hH : H.IsInsertion) {x : Equiv.Perm (Fin (o + 1 + k))}
    (hx : IsBlockState x) {a b : Fin (o + 1 + k)} (hv : rectVec H.X x a b = 0) :
    (a : ℕ) ≤ o ↔ (b : ℕ) ≤ o := by
  constructor
  · intro ha
    by_contra hb
    refine not_inArc_of_rectVec_eq_zero hv (castAdd k (last o)) ?_
    have := hx.le_of_le ha
    have := hx b (not_le.1 hb)
    rw [hH.X_corner]
    simp only [InArc, Fin.lt_def, Fin.le_def, val_castAdd, val_last]
    omega
  · intro hb
    by_contra ha
    refine not_inArc_of_rectVec_eq_zero hv (blockTop o k) ?_
    have := hx.le_of_le hb
    have := hx a (not_le.1 ha)
    have := a.isLt
    have := (x a).isLt
    rw [hH.X_top]
    simp only [InArc, Fin.lt_def, Fin.le_def, val_blockTop]
    omega

/-- A rectangle without `X` from a block state ends at one. -/
theorem IsInsertion.isBlockState_swap (hH : H.IsInsertion) {x : Equiv.Perm (Fin (o + 1 + k))}
    (hx : IsBlockState x) {a b : Fin (o + 1 + k)} (hv : rectVec H.X x a b = 0) :
    IsBlockState (x * Equiv.swap a b) := by
  intro i hi
  rw [Equiv.Perm.mul_apply]
  refine hx _ ?_
  have h := hH.le_iff_le hx hv
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; omega
  · subst h2; omega
  · exact hi

/-- **The block states span a subcomplex.** -/
theorem IsInsertion.blockProj_totalOp (hH : H.IsInsertion) (z : States (o + 1 + k)) :
    blockProj o k (H.totalOp 0 (blockProj o k z)) = H.totalOp 0 (blockProj o k z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x p =>
    rw [blockProj_single]
    split_ifs with hx
    · rw [← Finsupp.smul_single_one, map_smul, map_smul]
      congr 1
      ext1 y
      rw [blockProj_apply]
      split_ifs with hy
      · rfl
      · by_contra h
        obtain ⟨a, b, -, -, hv, rfl⟩ := exists_of_totalOp_ne_zero fun h' => h h'.symm
        exact hy (hH.isBlockState_swap hx hv)
    · simp

end Diagram

end Grid
