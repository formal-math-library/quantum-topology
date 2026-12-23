/-
Two-chains that join two states of a grid diagram, and those of index at most one.
-/
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Grid.EmptyRect
import Canon.Lemmas.Grid.Arc
import Canon.Lemmas.Grid.TotalAlexander

/-!
# Domains of small index

A two-chain `D` on the torus joins the state `x` to the state `y` when its jump at every
intersection of two grid circles is that of a rectangle from `x` to `y`; equivalently it is the
difference of the numbers of points of `x` and of `y` to the lower left of the cells, up to a
combination of whole rows and columns.  Its index `M(x) - M(y) + 2 ∑ O(D)` is a quarter of the sum
of its values on the cells around the points of the two states.  So a non-negative one has index
zero only if it is empty and index one only if it is an empty rectangle.

## Main definitions

* `Grid.JoinsStates`: the condition.
* `Grid.aroundSum`, `Grid.vertexSum`: the values around a point and around a state.

## Main results

* `Grid.JoinsStates.vertexSum_add_vertexSum`: the index.
* `Grid.JoinsStates.totalAlexander_sub`: the change of the Alexander function.
* `Grid.JoinsStates.eq_of_index_eq_zero`, `Grid.JoinsStates.exists_rect_of_index_eq_one`.

This file contains lemmas and auxiliary definitions for them only.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- The number of points of a state to the lower left of a cell. -/
def swCount (x : Equiv.Perm (Fin n)) (c r : Fin n) : ℤ :=
  ∑ i, if i ≤ c ∧ x i ≤ r then 1 else 0

/-- The two-chain joins the state `x` to the state `y`. -/
def JoinsStates (x y : Equiv.Perm (Fin n)) (D : Fin n × Fin n → ℤ) : Prop :=
  ∃ α β : Fin n → ℤ, ∀ c r, D (c, r) = swCount x c r - swCount y c r + α c + β r

/-- The circle before a circle. -/
def prevLine (c : Fin n) : Fin n :=
  (finRotate n).symm c

/-- The sum of a two-chain over the four cells around an intersection. -/
def aroundSum (D : Fin n × Fin n → ℤ) (c r : Fin n) : ℤ :=
  D (prevLine c, prevLine r) + D (c, prevLine r) + D (prevLine c, r) + D (c, r)

/-- The sum of a two-chain over the cells around the points of a state. -/
def vertexSum (D : Fin n × Fin n → ℤ) (x : Equiv.Perm (Fin n)) : ℤ :=
  ∑ i, aroundSum D i (x i)

/-- The circle before, as a number. -/
theorem val_prevLine (c : Fin n) :
    (prevLine c : ℕ) = if (c : ℕ) = 0 then n - 1 else (c : ℕ) - 1 := by
  obtain ⟨d, rfl⟩ := (finRotate n).surjective c
  rw [prevLine, Equiv.symm_apply_apply]
  have h := coe_finRotate_eq d
  have := d.isLt
  split_ifs at h ⊢ <;> omega

/-- Left of a circle. -/
theorem swCount_prevLine_sub (x y : Equiv.Perm (Fin n)) (c r : Fin n) :
    swCount x (prevLine c) r - swCount y (prevLine c) r =
      ∑ i, (if i < c ∧ x i ≤ r then (1 : ℤ) else 0) -
        ∑ i, if i < c ∧ y i ≤ r then (1 : ℤ) else 0 := by
  have hv := val_prevLine c
  by_cases hc : (c : ℕ) = 0
  · have h : ∀ z : Equiv.Perm (Fin n),
        swCount z (prevLine c) r = ∑ u, (if u ≤ r then 1 else 0 : ℤ) ∧
        (∑ i, if i < c ∧ z i ≤ r then (1 : ℤ) else 0) = 0 := fun z => by
      refine ⟨?_, Finset.sum_eq_zero fun i _ => if_neg ?_⟩
      · rw [swCount, ← Equiv.sum_comp z fun u => if u ≤ r then (1 : ℤ) else 0]
        refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
        rw [Fin.le_def]
        have := i.isLt
        rw [hv, if_pos hc]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      · rw [Fin.lt_def]
        omega
    rw [(h x).1, (h x).2, (h y).1, (h y).2]
    ring
  · have h : ∀ z : Equiv.Perm (Fin n),
        swCount z (prevLine c) r = ∑ i, if i < c ∧ z i ≤ r then (1 : ℤ) else 0 := fun z => by
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [Fin.le_def, Fin.lt_def, hv, if_neg hc]
      omega
    rw [h, h]

/-- The transposed count. -/
theorem swCount_symm (x : Equiv.Perm (Fin n)) (c r : Fin n) :
    swCount x c r = swCount x.symm r c := by
  unfold swCount
  conv_rhs => rw [← Equiv.sum_comp x]
  simp only [Equiv.symm_apply_apply, and_comm]

/-- Below a circle. -/
theorem swCount_sub_prevLine (x y : Equiv.Perm (Fin n)) (c r : Fin n) :
    swCount x c (prevLine r) - swCount y c (prevLine r) =
      ∑ i, (if i ≤ c ∧ x i < r then (1 : ℤ) else 0) -
        ∑ i, if i ≤ c ∧ y i < r then (1 : ℤ) else 0 := by
  rw [swCount_symm x, swCount_symm y, swCount_prevLine_sub,
    ← Equiv.sum_comp x (fun i => if i < r ∧ x.symm i ≤ c then (1 : ℤ) else 0),
    ← Equiv.sum_comp y (fun i => if i < r ∧ y.symm i ≤ c then (1 : ℤ) else 0)]
  simp only [Equiv.symm_apply_apply, and_comm]

/-- Below and left of an intersection. -/
theorem swCount_prevLine_sub_prevLine (x y : Equiv.Perm (Fin n)) (c r : Fin n) :
    swCount x (prevLine c) (prevLine r) - swCount y (prevLine c) (prevLine r) =
      ∑ i, (if i < c ∧ x i < r then (1 : ℤ) else 0) -
        ∑ i, if i < c ∧ y i < r then (1 : ℤ) else 0 := by
  rw [swCount_prevLine_sub]
  have hv := val_prevLine r
  by_cases hr : (r : ℕ) = 0
  · have h : ∀ z : Equiv.Perm (Fin n),
        (∑ i, if i < c ∧ z i ≤ prevLine r then (1 : ℤ) else 0) =
          ∑ i, (if i < c then 1 else 0) ∧
        (∑ i, if i < c ∧ z i < r then (1 : ℤ) else 0) = 0 := fun z => by
      refine ⟨Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl,
        Finset.sum_eq_zero fun i _ => if_neg ?_⟩
      · rw [Fin.le_def, hv, if_pos hr]
        have := (z i).isLt
        exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
      · rw [Fin.lt_def, Fin.lt_def]
        omega
    rw [(h x).1, (h x).2, (h y).1, (h y).2]
    ring
  · have h : ∀ z : Equiv.Perm (Fin n),
        (∑ i, if i < c ∧ z i ≤ prevLine r then (1 : ℤ) else 0) =
          ∑ i, if i < c ∧ z i < r then (1 : ℤ) else 0 := fun z => by
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      rw [Fin.le_def, Fin.lt_def, Fin.lt_def, hv, if_neg hr]
      omega
    rw [h, h]

/-- A step at a circle: `2` after it, `1` on it. -/
def lineStep (c i : Fin n) : ℤ :=
  (if i < c then 1 else 0) + if i ≤ c then 1 else 0

/-- The values around an intersection of a difference of counts. -/
theorem aroundSum_swCount_sub (x y : Equiv.Perm (Fin n)) (c r : Fin n) :
    aroundSum (fun p => swCount x p.1 p.2 - swCount y p.1 p.2) c r =
      ∑ i, lineStep c i * lineStep r (x i) - ∑ i, lineStep c i * lineStep r (y i) := by
  have h : ∀ z : Equiv.Perm (Fin n), ∑ i, lineStep c i * lineStep r (z i) =
      ∑ i, (if i < c ∧ z i < r then (1 : ℤ) else 0) +
        ∑ i, (if i ≤ c ∧ z i < r then (1 : ℤ) else 0) +
        ∑ i, (if i < c ∧ z i ≤ r then (1 : ℤ) else 0) + swCount z c r := fun z => by
    simp only [swCount, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lineStep, ite_and, add_mul, mul_add, ite_mul, one_mul, zero_mul]
    ring
  unfold aroundSum
  dsimp only
  rw [swCount_prevLine_sub_prevLine, swCount_sub_prevLine, swCount_prevLine_sub, h, h]
  ring

/-- The pairing of two states is symmetric. -/
private theorem sum_lineStep_comm (x y : Equiv.Perm (Fin n)) :
    ∑ i, ∑ l, lineStep i l * lineStep (x i) (y l) =
      ∑ i, ∑ l, lineStep i l * lineStep (y i) (x l) := by
  have hK : ∀ a b : Fin n, lineStep a b = 2 - lineStep b a := fun a b => by
    simp only [lineStep, Fin.lt_def, Fin.le_def]
    split_ifs <;> omega
  have hS : ∑ i : Fin n, ∑ l : Fin n, lineStep i l = (n : ℤ) * n := by
    have h : ∑ i : Fin n, ∑ l : Fin n, lineStep i l =
        ∑ i : Fin n, ∑ l : Fin n, (2 - lineStep i l) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => hK l i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hperm : ∑ i, ∑ l, lineStep (y i) (x l) = (n : ℤ) * n := by
    rw [Equiv.sum_comp y fun u => ∑ l, lineStep u (x l)]
    rw [Finset.sum_congr rfl fun u _ => Equiv.sum_comp x (lineStep u), hS]
  rw [Finset.sum_comm]
  have h : ∀ i l, lineStep l i * lineStep (x l) (y i) =
      4 - 2 * lineStep i l - 2 * lineStep (y i) (x l) +
        lineStep i l * lineStep (y i) (x l) := fun i l => by
    rw [hK l i, hK (x l) (y i)]
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS, hperm,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The pairing of a state with itself. -/
private theorem sum_lineStep_self (x : Equiv.Perm (Fin n)) :
    ∑ i, ∑ l, lineStep i l * lineStep (x i) (x l) =
      4 * (pairCount (statePointsB x) (statePointsB x) : ℤ) + n := by
  rw [pairCount_statePoints_statePoints, Finset.sum_comm
    (f := fun i j : Fin n => if i < j ∧ x i < x j then (1 : ℤ) else 0), Finset.mul_sum]
  conv_rhs => arg 2; rw [show (n : ℤ) = ∑ _i : Fin n, 1 by simp]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Fintype.sum_ite_eq i fun _ => (1 : ℤ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases eq_or_ne i l with rfl | h
  · simp [lineStep]
  · have h' : x l ≠ x i := fun e => h (x.injective e).symm
    simp [lineStep, h, lt_iff_le_and_ne, Ne.symm h, h']
    split_ifs <;> simp_all

namespace JoinsStates

variable {x y z : Equiv.Perm (Fin n)} {D E : Fin n × Fin n → ℤ}

/-- Every pair of states is joined. -/
theorem swCount_sub (x y : Equiv.Perm (Fin n)) :
    JoinsStates x y fun p => swCount x p.1 p.2 - swCount y p.1 p.2 :=
  ⟨0, 0, fun _ _ => by simp⟩

/-- Composition. -/
theorem add (h : JoinsStates x y D) (h' : JoinsStates y z E) : JoinsStates x z (D + E) := by
  obtain ⟨α, β, h⟩ := h
  obtain ⟨α', β', h'⟩ := h'
  exact ⟨α + α', β + β', fun c r => by simp only [Pi.add_apply, h, h']; ring⟩

/-- The reverse. -/
theorem neg (h : JoinsStates x y D) : JoinsStates y x (-D) := by
  obtain ⟨α, β, h⟩ := h
  exact ⟨-α, -β, fun c r => by simp only [Pi.neg_apply, h]; ring⟩

/-- The empty chain. -/
theorem zero (x : Equiv.Perm (Fin n)) : JoinsStates x x 0 :=
  ⟨0, 0, fun _ _ => by simp⟩

/-- A rectangle, empty or not, joins. -/
theorem of_cols (x : Equiv.Perm (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    JoinsStates x (x * Equiv.swap a b)
      fun p => if InArc a b p.1 ∧ InArc (x a) (x b) p.2 then 1 else 0 := by
  have hxab : x a ≠ x b := fun e => hab (x.injective e)
  refine ⟨fun c => ((if InArc a b c then 1 else 0) - if b < a then 1 else 0) *
      if x b < x a then 1 else 0,
    fun r => (if b < a then 1 else 0) * if InArc (x a) (x b) r then 1 else 0, fun c r => ?_⟩
  have hsum : swCount x c r - swCount (x * Equiv.swap a b) c r =
      stepDiff a b c * stepDiff (x a) (x b) r := by
    rw [swCount, swCount, ← Finset.sum_sub_distrib, Fintype.sum_eq_add a b hab]
    · simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, stepDiff,
        ite_and]
      split_ifs <;> ring
    · rintro i ⟨h1, h2⟩
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, sub_self]
  rw [hsum, stepDiff_eq hab, stepDiff_eq hxab]
  simp only [ite_and]
  split_ifs <;> ring

/-- An empty rectangle joins its states. -/
theorem rect (r : EmptyRectB n) : JoinsStates r.src r.tgt r.rect.chain := by
  have h := of_cols r.src r.rect.left_ne_right
  rw [← r.tgt_eq, r.src_left, r.src_right] at h
  exact h

/-- The jump at an intersection. -/
theorem jump (h : JoinsStates x y D) (c r : Fin n) :
    D (c, r) - D (prevLine c, r) - D (c, prevLine r) + D (prevLine c, prevLine r) =
      (if x c = r then 1 else 0) - if y c = r then 1 else 0 := by
  obtain ⟨α, β, h⟩ := h
  have hz : ∀ z : Equiv.Perm (Fin n), swCount z c r -
      (∑ i, if i < c ∧ z i ≤ r then (1 : ℤ) else 0) -
      (∑ i, if i ≤ c ∧ z i < r then (1 : ℤ) else 0) +
      (∑ i, if i < c ∧ z i < r then (1 : ℤ) else 0) = if z c = r then 1 else 0 := fun z => by
    simp only [swCount, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Fintype.sum_eq_single c fun i hi => ?_]
    · simp only [le_refl, lt_irrefl, true_and, false_and, if_false, sub_zero, add_zero,
        le_iff_lt_or_eq]
      rcases eq_or_ne (z c) r with h | h
      · simp [h]
      · simp [h]
    · simp only [le_iff_lt_or_eq, hi, or_false]
      ring
  rw [h, h, h, h]
  linarith [hz x, hz y, swCount_prevLine_sub x y c r, swCount_sub_prevLine x y c r,
    swCount_prevLine_sub_prevLine x y c r]

/-- **The index is a quarter of the values around the points of the two states.** -/
theorem vertexSum_add_vertexSum (h : JoinsStates x y D) (G : Diagram n) :
    vertexSum D x + vertexSum D y =
      4 * (G.maslov x - G.maslov y + 2 * ∑ i, D (i, G.O i)) := by
  obtain ⟨α, β, h⟩ := h
  have hO : ∑ i, D (i, G.O i) = (pairCount (statePointsB x) (markPoints G.O univ) : ℤ) -
      pairCount (statePointsB y) (markPoints G.O univ) + ∑ i, α i + ∑ i, β i := by
    have hc : ∀ z : Equiv.Perm (Fin n), ∑ i, swCount z i (G.O i) =
        (pairCount (statePointsB z) (markPoints G.O univ) : ℤ) := fun z => by
      rw [pairCount_statePoints_markPoints, Finset.sum_comm]
      rfl
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, hc, Equiv.sum_comp G.O β]
  have hp : ∀ z : Equiv.Perm (Fin n), vertexSum D z =
      (∑ i, ∑ l, lineStep i l * lineStep (z i) (x l)) -
        (∑ i, ∑ l, lineStep i l * lineStep (z i) (y l)) + 4 * ∑ i, α i + 4 * ∑ i, β i :=
    fun z => by
      have hs : ∀ f : Fin n → ℤ, ∑ i, f (prevLine i) = ∑ i, f i := fun f =>
        Equiv.sum_comp (finRotate n).symm f
      have hpt : ∀ i, aroundSum D i (z i) =
          aroundSum (fun p => swCount x p.1 p.2 - swCount y p.1 p.2) i (z i) +
            2 * α (prevLine i) + 2 * α i + 2 * β (prevLine (z i)) + 2 * β (z i) := fun i => by
        simp only [aroundSum, h]
        ring
      simp only [vertexSum, hpt, aroundSum_swCount_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
        Equiv.sum_comp z (fun u => β (prevLine u)), Equiv.sum_comp z β]
      ring
  have hI : ∀ z : Equiv.Perm (Fin n), G.maslov z = (pairCount (statePointsB z) (statePointsB z) : ℤ)
      - 2 * pairCount (statePointsB z) (markPoints G.O univ) + n +
        pairCount (markPoints G.O univ) (markPoints G.O univ) + 1 := fun z => by
    have := pairCount_markPoints_univ_statePoints z G.O
    unfold Diagram.maslov symPairCount
    linarith
  rw [hp, hp, hO, hI, hI, sum_lineStep_self, sum_lineStep_self, sum_lineStep_comm y x]
  ring

/-- **The change of the Alexander function.** -/
theorem totalAlexander_sub (h : JoinsStates x y D) (G : Diagram n) :
    G.totalAlexander x - G.totalAlexander y = ∑ i, D (i, G.X i) - ∑ i, D (i, G.O i) := by
  obtain ⟨α, β, h⟩ := h
  have hc : ∀ (z σ : Equiv.Perm (Fin n)), ∑ i, swCount z i (σ i) =
      (pairCount (statePointsB z) (markPoints σ univ) : ℤ) := fun z σ => by
    rw [pairCount_statePoints_markPoints, Finset.sum_comm]
    rfl
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, hc, Equiv.sum_comp G.O β,
    Equiv.sum_comp G.X β]
  have h1 := G.totalAlexander_cast x
  have h2 := G.totalAlexander_cast y
  rw [G.sum_alexander] at h1 h2
  apply Int.cast_injective (α := ℚ)
  push_cast
  linarith

section NonNeg

variable (h : JoinsStates x y D) (hD : ∀ p, 0 ≤ D p)
include h hD

/-- Around every point the sum is at least one if the point moves, and never negative. -/
theorem moved_le_aroundSum (i : Fin n) :
    (if x i = y i then 0 else 1) ≤ aroundSum D i (x i) ∧
      (if x i = y i then 0 else 1) ≤ aroundSum D i (y i) := by
  have h1 := h.jump i (x i)
  have h2 := h.jump i (y i)
  have := hD (i, x i)
  have := hD (prevLine i, x i)
  have := hD (i, prevLine (x i))
  have := hD (prevLine i, prevLine (x i))
  have := hD (i, y i)
  have := hD (prevLine i, y i)
  have := hD (i, prevLine (y i))
  have := hD (prevLine i, prevLine (y i))
  unfold aroundSum
  rcases eq_or_ne (x i) (y i) with e | e
  · rw [if_pos e]
    omega
  · rw [if_pos rfl, if_neg (Ne.symm e)] at h1
    rw [if_pos rfl, if_neg e] at h2
    rw [if_neg e]
    omega

/-- A non-negative two-chain has non-negative index, at least half the number of moved points. -/
theorem moved_le_index (G : Diagram n) :
    ∑ i, (if x i = y i then 0 else 1 : ℤ) ≤
      2 * (G.maslov x - G.maslov y + 2 * ∑ i, D (i, G.O i)) := by
  have h1 := h.vertexSum_add_vertexSum G
  have h2 : ∑ i, (if x i = y i then 0 else 1 : ℤ) ≤ vertexSum D x :=
    Finset.sum_le_sum fun i _ => (h.moved_le_aroundSum hD i).1
  have h3 : ∑ i, (if x i = y i then 0 else 1 : ℤ) ≤ vertexSum D y :=
    Finset.sum_le_sum fun i _ => (h.moved_le_aroundSum hD i).2
  linarith

/-- The index is not negative. -/
theorem index_nonneg (G : Diagram n) :
    0 ≤ G.maslov x - G.maslov y + 2 * ∑ i, D (i, G.O i) := by
  have h1 := h.moved_le_index hD G
  have h2 : (0 : ℤ) ≤ ∑ i, (if x i = y i then 0 else 1 : ℤ) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  omega

omit h hD in
/-- A function unchanged by all steps but one is constant. -/
private theorem eq_of_step {f : Fin n → ℤ} (a : Fin n)
    (hf : ∀ i, i ≠ a → f (prevLine i) = f i) (i j : Fin n) : f i = f j := by
  have hall : ∀ i, f (prevLine i) = f i := fun i => by
    by_cases hi : i = a
    · subst hi
      have h0 : ∑ l, (f (prevLine l) - f l) = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact Equiv.sum_comp (finRotate n).symm f
      rw [Fintype.sum_eq_single i fun l hl => by rw [hf l hl, sub_self]] at h0
      linarith
    · exact hf i hi
  have key : ∀ (m : ℕ) (hm : m < n), f ⟨m, hm⟩ = f ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      rw [← hall, ← ih (by omega)]
      congr 1
      exact Fin.ext (by rw [val_prevLine]; simp)
  exact (key i i.isLt).trans (key j j.isLt).symm

omit h hD in
/-- A chain that vanishes around all points but those on two circles and around one of the
latter is zero, if it is made of whole rows and columns. -/
private theorem eq_zero_of_periodic {P : Fin n × Fin n → ℤ} {α β : Fin n → ℤ}
    (hP : ∀ c r, P (c, r) = α c + β r) (a b : Fin n)
    (ha : ∀ c ∈ [prevLine a, a], ∀ r ∈ [prevLine (x a), x a], P (c, r) = 0)
    (hi : ∀ i, i ≠ a → i ≠ b → ∀ r, P (prevLine i, r) = P (i, r))
    (hi' : ∀ i, i ≠ a → i ≠ b → ∀ c, P (c, prevLine (x i)) = P (c, x i)) : P = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hP] at ha
  have hα : ∀ i, i ≠ b → α (prevLine i) = α i := fun i hb => by
    by_cases h : i = a
    · subst h; linarith
    · have := hi i h hb i
      rw [hP, hP] at this
      linarith
  have hβ : ∀ r, r ≠ x b → β (prevLine r) = β r := fun r hb => by
    obtain ⟨i, rfl⟩ := x.surjective r
    by_cases h : i = a
    · subst h; linarith
    · have := hi' i h (fun e => hb (e ▸ rfl)) i
      rw [hP, hP] at this
      linarith
  funext ⟨c, r⟩
  rw [hP, eq_of_step b hα c a, eq_of_step (x b) hβ r (x a), Pi.zero_apply]
  linarith

/-- **Index zero.** -/
theorem eq_of_index_eq_zero (G : Diagram n)
    (h0 : G.maslov x - G.maslov y + 2 * ∑ i, D (i, G.O i) = 0) : x = y ∧ D = 0 := by
  have h1 := h.vertexSum_add_vertexSum G
  rw [h0, mul_zero] at h1
  have hxy : x = y := Equiv.ext fun i => by
    by_contra hne
    have h2 := h.moved_le_index hD G
    rw [h0, mul_zero] at h2
    have h3 := Finset.single_le_sum (f := fun i => (if x i = y i then 0 else 1 : ℤ))
      (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    simp only [if_neg hne] at h3
    omega
  subst hxy
  have hz : ∀ i, aroundSum D i (x i) = 0 := fun i => by
    have hnn : ∀ l, 0 ≤ aroundSum D l (x l) := fun l => by
      unfold aroundSum
      linarith [hD (l, x l), hD (prevLine l, x l), hD (l, prevLine (x l)),
        hD (prevLine l, prevLine (x l))]
    have h3 : vertexSum D x = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnn l).1 h3 i (Finset.mem_univ i)
  refine ⟨rfl, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact funext fun p => p.1.elim0
  obtain ⟨α, β, hαβ⟩ := h
  have hzero : ∀ i, ∀ c ∈ [prevLine i, i], ∀ r ∈ [prevLine (x i), x i], D (c, r) = 0 := by
    intro i c hc r hr
    have h3 := hz i
    have := hD (i, x i)
    have := hD (prevLine i, x i)
    have := hD (i, prevLine (x i))
    have := hD (prevLine i, prevLine (x i))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hr
    unfold aroundSum at h3
    rcases hc with rfl | rfl <;> rcases hr with rfl | rfl <;> omega
  have hP : ∀ c r, D (c, r) = α c + β r := fun c r => by rw [hαβ, sub_self, zero_add]
  refine eq_zero_of_periodic hP ⟨0, hn⟩ ⟨0, hn⟩ (hzero _) (fun i _ _ r => ?_) fun i _ _ c => ?_
  · have e1 := hzero i (prevLine i) (by simp) (x i) (by simp)
    have e2 := hzero i i (by simp) (x i) (by simp)
    rw [hP] at e1 e2 ⊢
    rw [hP]
    linarith
  · have e1 := hzero i i (by simp) (prevLine (x i)) (by simp)
    have e2 := hzero i i (by simp) (x i) (by simp)
    rw [hP] at e1 e2 ⊢
    rw [hP]
    linarith

/-- **Index one**: an empty rectangle. -/
theorem exists_rect_of_index_eq_one (G : Diagram n)
    (h1 : G.maslov x - G.maslov y + 2 * ∑ i, D (i, G.O i) = 1) :
    ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = y ∧ r.rect.chain = D := by
  classical
  have hv := h.vertexSum_add_vertexSum G
  have hm := h.moved_le_index hD G
  rw [h1, mul_one] at hv hm
  have hne : x ≠ y := by
    rintro rfl
    obtain ⟨α, β, hαβ⟩ := h
    simp only [hαβ, sub_self, zero_add, Finset.sum_add_distrib, Equiv.sum_comp G.O β] at h1
    omega
  obtain ⟨a, ha⟩ : ∃ a, x a ≠ y a := not_forall.1 fun h => hne (Equiv.ext h)
  set b := x.symm (y a) with hb_def
  have hb : x b = y a := x.apply_symm_apply _
  have hab : a ≠ b := fun e => ha (by rw [← hb, ← e])
  have hyb : y b ≠ x b := fun e => hab (y.injective (by rw [e, hb]))
  set s := Finset.univ.filter fun i => ¬ x i = y i
  have hs : ∑ i, (if x i = y i then 0 else 1 : ℤ) = s.card := by
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
  have hsab : {a, b} ⊆ s := by
    simp [Finset.insert_subset_iff, s, ha, Ne.symm hyb]
  have hcard : s.card = 2 := by
    have := Finset.card_le_card hsab
    rw [Finset.card_pair hab] at this
    omega
  have hs2 : s = {a, b} := (Finset.eq_of_subset_of_card_le hsab (by
    rw [Finset.card_pair hab, hcard])).symm
  have hfix : ∀ i, i ≠ a → i ≠ b → x i = y i := fun i h2 h3 => by
    by_contra h4
    have : i ∈ s := by simp [s, h4]
    simp [hs2, h2, h3] at this
  -- all sums around points are as small as possible
  have key : ∀ i, aroundSum D i (x i) = if x i = y i then 0 else 1 := by
    have e1 : ∑ i, (if x i = y i then 0 else 1 : ℤ) ≤ vertexSum D y :=
      Finset.sum_le_sum fun i _ => (h.moved_le_aroundSum hD i).2
    have e2 : ∑ i, (aroundSum D i (x i) - if x i = y i then 0 else 1) = 0 := by
      rw [Finset.sum_sub_distrib]
      have e3 : ∑ i, (if x i = y i then 0 else 1 : ℤ) ≤ vertexSum D x :=
        Finset.sum_le_sum fun i _ => (h.moved_le_aroundSum hD i).1
      rw [hs, hcard] at e1 e3
      rw [hs, hcard]
      change vertexSum D x - _ = _
      push_cast at *
      linarith
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      sub_nonneg.2 (h.moved_le_aroundSum hD l).1).1 e2 i (Finset.mem_univ i)
    linarith
  have hya : x * Equiv.swap a b = y := Equiv.ext fun i => by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs with h2 h3
    · rw [h2, hb]
    · subst h3
      obtain ⟨l, hl⟩ := y.surjective (x a)
      by_cases hla : l = a
      · exact absurd (hla ▸ hl).symm ha
      · by_cases hlb : l = b
        · rw [← hl, hlb]
        · rw [← hfix l hla hlb] at hl
          exact absurd (x.injective hl) hla
    · exact hfix i h2 h3
  -- the rectangle
  obtain ⟨p, q, hpq, hxy, hcell⟩ : ∃ p q, p ≠ q ∧ x * Equiv.swap p q = y ∧
      ∀ c ∈ [prevLine a, a], ∀ r ∈ [prevLine (x a), x a],
        D (c, r) = if InArc p q c ∧ InArc (x p) (x q) r then 1 else 0 := by
    have hj := h.jump a (x a)
    rw [if_pos rfl, if_neg (Ne.symm ha)] at hj
    have hk := key a
    rw [if_neg ha, aroundSum] at hk
    have := hD (a, x a)
    have := hD (prevLine a, x a)
    have := hD (a, prevLine (x a))
    have := hD (prevLine a, prevLine (x a))
    have := a.isLt
    have := b.isLt
    have hxab : x a ≠ x b := fun e => hab (x.injective e)
    have hva := val_prevLine a
    have hvx := val_prevLine (x a)
    have i1 : InArc a b a := inArc_left hab
    have i2 : InArc (x a) (x b) (x a) := inArc_left hxab
    have i3 : ¬ InArc a b (prevLine a) := by
      simp only [InArc, Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff] at hab ⊢
      split_ifs at hva <;> omega
    have i4 : ¬ InArc (x a) (x b) (prevLine (x a)) := by
      have := (x b).isLt
      simp only [InArc, Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff] at hxab ⊢
      split_ifs at hvx <;> omega
    have i5 : ¬ InArc b a a := by
      simp only [InArc, Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff] at hab ⊢
      omega
    have i6 : ¬ InArc (x b) (x a) (x a) := by
      simp only [InArc, Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff] at hxab ⊢
      omega
    have i7 : InArc b a (prevLine a) := by
      simp only [InArc, Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff] at hab ⊢
      split_ifs at hva <;> omega
    have i8 : InArc (x b) (x a) (prevLine (x a)) := by
      have := (x b).isLt
      simp only [InArc, Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff] at hxab ⊢
      split_ifs at hvx <;> omega
    by_cases hne' : D (a, x a) = 1
    · refine ⟨a, b, hab, hya, fun c hc r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hr
      rcases hc with rfl | rfl <;> rcases hr with rfl | rfl <;>
        simp only [i1, i2, i3, i4, and_self, and_false, false_and, if_true, if_false] <;> omega
    · refine ⟨b, a, Ne.symm hab, by rw [Equiv.swap_comm]; exact hya, fun c hc r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hr
      rcases hc with rfl | rfl <;> rcases hr with rfl | rfl <;>
        simp only [i5, i6, i7, i8, and_self, and_false, false_and, if_true, if_false] <;> omega
  have hpq' : ∀ i, i ≠ a → i ≠ b → i ≠ p ∧ i ≠ q := fun i h2 h3 => by
    have hmove : ∀ l, l = p ∨ l = q → x l ≠ y l := fun l hl e => by
      rw [← hxy, Equiv.Perm.mul_apply] at e
      rcases hl with rfl | rfl
      · rw [Equiv.swap_apply_left] at e; exact hpq (x.injective e)
      · rw [Equiv.swap_apply_right] at e; exact hpq (x.injective e).symm
    exact ⟨fun e => hmove i (Or.inl e) (hfix i h2 h3),
      fun e => hmove i (Or.inr e) (hfix i h2 h3)⟩
  have hzero : ∀ i, i ≠ a → i ≠ b → ∀ c ∈ [prevLine i, i], ∀ r ∈ [prevLine (x i), x i],
      D (c, r) = 0 := by
    intro i h2 h3 c hc r hr
    have hk := key i
    rw [if_pos (hfix i h2 h3), aroundSum] at hk
    have := hD (i, x i)
    have := hD (prevLine i, x i)
    have := hD (i, prevLine (x i))
    have := hD (prevLine i, prevLine (x i))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hr
    rcases hc with rfl | rfl <;> rcases hr with rfl | rfl <;> omega
  have hside : ∀ p q i : Fin n, i ≠ p → i ≠ q → (InArc p q (prevLine i) ↔ InArc p q i) := by
    intro p q i hp hq
    have hv := val_prevLine i
    have := p.isLt
    have := q.isLt
    simp only [InArc, Fin.le_def, Fin.lt_def, ne_eq, Fin.ext_iff] at hp hq ⊢
    split_ifs at hv <;> omega
  set R : Fin n × Fin n → ℤ :=
    fun s => if InArc p q s.1 ∧ InArc (x p) (x q) s.2 then 1 else 0 with hR
  obtain ⟨α, β, hP⟩ : ∃ α β : Fin n → ℤ, ∀ c r, (D + -R) (c, r) = α c + β r := by
    have h' := (of_cols x hpq).neg
    rw [hxy] at h'
    obtain ⟨α, β, hR'⟩ := h.add h'
    exact ⟨α, β, fun c r => by rw [hR', sub_self, zero_add]⟩
  have hz := eq_zero_of_periodic (x := x) hP a b
    (fun c hc r hr => by simp only [hR, Pi.add_apply, Pi.neg_apply, hcell c hc r hr]; ring)
    (fun i h2 h3 r => by
      have e1 := hzero i h2 h3 (prevLine i) (by simp) (x i) (by simp)
      have e2 := hzero i h2 h3 i (by simp) (x i) (by simp)
      have e := hP (prevLine i) r
      have e' := hP i r
      have f := hP (prevLine i) (x i)
      have f' := hP i (x i)
      simp only [hR, Pi.add_apply, Pi.neg_apply, hside p q i (hpq' i h2 h3).1 (hpq' i h2 h3).2,
        e1, e2] at e e' f f' ⊢
      linarith)
    (fun i h2 h3 c => by
      have e1 := hzero i h2 h3 i (by simp) (prevLine (x i)) (by simp)
      have e2 := hzero i h2 h3 i (by simp) (x i) (by simp)
      have e := hP c (prevLine (x i))
      have e' := hP c (x i)
      have f := hP i (prevLine (x i))
      have f' := hP i (x i)
      simp only [hR, Pi.add_apply, Pi.neg_apply,
        hside (x p) (x q) (x i) (fun e => (hpq' i h2 h3).1 (x.injective e))
          (fun e => (hpq' i h2 h3).2 (x.injective e)), e1, e2] at e e' f f' ⊢
      linarith)
  have hDR : ∀ c r, D (c, r) = if InArc p q c ∧ InArc (x p) (x q) r then 1 else 0 := fun c r => by
    have := congrFun hz (c, r)
    simp only [hR, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
    linarith
  have hempty : EmptyAt x p q := by
    intro i hi hi'
    have hpi : i ≠ p := fun e => by
      subst e; simp only [InOpenArc, Fin.lt_def] at hi; omega
    have hqi : i ≠ q := fun e => by
      subst e; simp only [InOpenArc, Fin.lt_def] at hi; omega
    have hmove : x i = y i := by
      rw [← hxy, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpi hqi]
    have hk := key i
    rw [if_pos hmove, aroundSum] at hk
    have h5 := hD (prevLine i, x i)
    have h6 := hD (i, prevLine (x i))
    have h7 := hD (prevLine i, prevLine (x i))
    have h8 := hDR i (x i)
    rw [if_pos] at h8
    · omega
    · simp only [InArc, InOpenArc, Fin.lt_def, Fin.le_def] at hi hi' ⊢
      omega
  exact ⟨EmptyRectB.ofCols x p q hpq hempty, rfl, hxy,
    funext fun s => (hDR s.1 s.2).symm⟩

end NonNeg

end JoinsStates

end Grid
