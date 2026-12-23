import Canon.Lemmas.GarsideBaxter.CATZero.Local
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shortening chains by midpoints

A sweep replaces every inner point of a chain by the midpoint of its two neighbours. In a space
with the midpoint inequality in small balls the sweeps of a chain of small steps converge to a
chain in which every point is the midpoint of its neighbours, with the same ends and no greater
length, and chains that are close to each other have the same limit.

* `GarsideBaxter.CATZero.IsFine`, `GarsideBaxter.CATZero.IsFixedChain`: chains of small steps and
  chains of midpoints.
* `GarsideBaxter.CATZero.IsLocallyCN.exists_straightens`: the sweeps converge.
* `GarsideBaxter.CATZero.Straightens.eq_of_close`: close chains have the same limit.
-/

open Set Filter Topology

namespace GarsideBaxter.CATZero

variable {X : Type*} [MetricSpace X] {r s : ℝ} {N : ℕ} {c c' g g' : ℕ → X}

/-- The steps of the chain `c 0`, …, `c N` are at most `s`. -/
def IsFine (s : ℝ) (N : ℕ) (c : ℕ → X) : Prop :=
  ∀ i < N, dist (c i) (c (i + 1)) ≤ s

/-- Every inner point of the chain `c 0`, …, `c N` is a midpoint of its neighbours. -/
def IsFixedChain (N : ℕ) (c : ℕ → X) : Prop :=
  ∀ i, i + 1 < N → IsMid (c i) (c (i + 2)) (c (i + 1))

/-- All steps of a fixed chain have the same length. -/
theorem IsFixedChain.dist_eq (h : IsFixedChain N c) {i : ℕ} (hi : i < N) :
    dist (c i) (c (i + 1)) = dist (c 0) (c 1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← ih (by omega)]; linarith [(h i hi).1, (h i hi).2]

open Classical in
/-- A midpoint of two points, when there is one. -/
noncomputable def midOf (a b : X) : X :=
  if h : ∃ m, IsMid a b m then h.choose else a

/-- One sweep: every inner point of the chain moves to the midpoint of its neighbours. -/
noncomputable def sweep (N : ℕ) (c : ℕ → X) : ℕ → X
  | 0 => c 0
  | i + 1 => if i + 1 < N then midOf (c i) (c (i + 2)) else c (i + 1)

/-- An inner point after a sweep. -/
theorem sweep_of_lt {i : ℕ} (h : i + 1 < N) : sweep N c (i + 1) = midOf (c i) (c (i + 2)) :=
  if_pos h

/-- A sweep keeps the first point. -/
@[simp] theorem sweep_zero : sweep N c 0 = c 0 := rfl

/-- A sweep keeps the last point. -/
@[simp] theorem sweep_last : sweep N c N = c N := by
  cases N with
  | zero => rfl
  | succ N => exact if_neg (lt_irrefl _)

/-- Repeated sweeps keep the first point. -/
theorem iterate_sweep_zero (k : ℕ) : (sweep N)^[k] c 0 = c 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', sweep_zero, ih]

/-- Repeated sweeps keep the last point. -/
theorem iterate_sweep_last (k : ℕ) : (sweep N)^[k] c N = c N := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', sweep_last, ih]

/-- The chain `g` is the limit of the sweeps of the chain `c`. -/
def Straightens (N : ℕ) (c g : ℕ → X) : Prop :=
  ∀ i ≤ N, Tendsto (fun k => (sweep N)^[k] c i) atTop (𝓝 (g i))

/-- The factor by which a sweep shrinks the distance of two chains with the same ends. -/
noncomputable def rate (N : ℕ) : ℝ := 1 - 1 / (N : ℝ) ^ 2

/-- The rate is not negative. -/
theorem rate_nonneg (hN : 0 < N) : 0 ≤ rate N := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [rate, sub_nonneg, div_le_one (by positivity)]
  nlinarith

/-- The rate is less than one. -/
theorem rate_lt_one (hN : 0 < N) : rate N < 1 := by
  have h : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
  rw [rate]
  linarith

/-- The limit has the first point of the chain. -/
theorem Straightens.zero (h : Straightens N c g) : g 0 = c 0 :=
  (tendsto_nhds_unique (h 0 (Nat.zero_le N))
    (tendsto_const_nhds.congr fun k => (iterate_sweep_zero k).symm))

/-- The limit has the last point of the chain. -/
theorem Straightens.last (h : Straightens N c g) : g N = c N :=
  (tendsto_nhds_unique (h N le_rfl)
    (tendsto_const_nhds.congr fun k => (iterate_sweep_last k).symm))

namespace IsLocallyCN

variable (hX : IsLocallyCN X r)
include hX

/-- The chosen point is a midpoint of two close points. -/
theorem isMid_midOf {a b : X} (h : dist a b < r) : IsMid a b (midOf a b) := by
  rw [midOf, dif_pos (hX.exists_mid h)]
  exact (hX.exists_mid h).choose_spec

variable (hs : 8 * s < r) (hs0 : 0 ≤ s)
include hs hs0

/-- An inner point of a swept chain is a midpoint of its old neighbours. -/
theorem isMid_sweep (hc : IsFine s N c) {i : ℕ} (h : i + 1 < N) :
    IsMid (c i) (c (i + 2)) (sweep N c (i + 1)) := by
  rw [sweep_of_lt h]
  exact hX.isMid_midOf (by
    linarith [hc i (by omega), hc (i + 1) h, dist_triangle (c i) (c (i + 1)) (c (i + 2))])

/-- The step after a sweep is at most the mean of two steps before it. -/
theorem dist_sweep_succ_le (hc : IsFine s N c) {i : ℕ} (hi : i + 2 < N) :
    dist (sweep N c (i + 1)) (sweep N c (i + 2)) ≤
      (dist (c i) (c (i + 1)) + dist (c (i + 2)) (c (i + 3))) / 2 := by
  have h1 := hc i (by omega)
  have h2 := hc (i + 1) (by omega)
  have h3 := hc (i + 2) hi
  refine hX.dist_mid_mid_le (D := 3 * s) (by linarith) (hX.isMid_sweep hs hs0 hc (by omega))
    (hX.isMid_sweep hs hs0 hc hi) ?_ ?_ ?_
  · linarith [dist_triangle (c i) (c (i + 1)) (c (i + 2))]
  · linarith [dist_triangle4 (c i) (c (i + 1)) (c (i + 2)) (c (i + 3))]
  · linarith [dist_triangle (c (i + 1)) (c (i + 2)) (c (i + 3))]

/-- The first step after a sweep. -/
theorem dist_sweep_zero_le (hc : IsFine s N c) (hN : 1 < N) :
    dist (sweep N c 0) (sweep N c 1) ≤ (dist (c 0) (c 1) + dist (c 1) (c 2)) / 2 := by
  have h : IsMid (c 0) (c 2) (sweep N c 1) := hX.isMid_sweep hs hs0 hc hN
  rw [sweep_zero]
  linarith [h.1, dist_triangle (c 0) (c 1) (c 2)]

/-- The last step after a sweep. -/
theorem dist_sweep_last_le (hc : IsFine s N c) {i : ℕ} (hi : i + 2 = N) :
    dist (sweep N c (i + 1)) (sweep N c (i + 2)) ≤
      (dist (c i) (c (i + 1)) + dist (c (i + 1)) (c (i + 2))) / 2 := by
  subst hi
  have h := hX.isMid_sweep hs hs0 hc (show i + 1 < i + 2 by omega)
  rw [sweep_last]
  linarith [h.2, dist_triangle (c i) (c (i + 1)) (c (i + 2))]

/-- A sweep keeps the steps small. -/
theorem isFine_sweep (hc : IsFine s N c) : IsFine s N (sweep N c) := by
  intro i hi
  match i with
  | 0 =>
    rcases (show N = 1 ∨ 1 < N by omega) with rfl | hN
    · rw [sweep_zero, sweep_last]
      exact hc 0 hi
    · linarith [hX.dist_sweep_zero_le hs hs0 hc hN, hc 0 hi, hc 1 hN]
  | i + 1 =>
    rcases (show i + 2 = N ∨ i + 2 < N by omega) with h | h
    · linarith [hX.dist_sweep_last_le hs hs0 hc h, hc i (by omega), hc (i + 1) hi]
    · linarith [hX.dist_sweep_succ_le hs hs0 hc h, hc i (by omega), hc (i + 2) h]

/-- A sweep does not increase the sum of the steps. -/
theorem sum_dist_sweep_le (hc : IsFine s N c) :
    ∑ i ∈ Finset.range N, dist (sweep N c i) (sweep N c (i + 1)) ≤
      ∑ i ∈ Finset.range N, dist (c i) (c (i + 1)) := by
  have key : ∀ k, k + 1 < N →
      ∑ i ∈ Finset.range (k + 1), dist (sweep N c i) (sweep N c (i + 1)) ≤
        ∑ i ∈ Finset.range (k + 1), dist (c i) (c (i + 1)) +
          (dist (c (k + 1)) (c (k + 2)) - dist (c k) (c (k + 1))) / 2 := by
    intro k hk
    induction k with
    | zero =>
      simp only [zero_add, Finset.sum_range_one]
      linarith [hX.dist_sweep_zero_le hs hs0 hc hk]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (k + 1)]
      linarith [ih (by omega), hX.dist_sweep_succ_le hs hs0 hc hk]
  match N with
  | 0 => simp
  | 1 => simp [sweep_zero, sweep_last]
  | n + 2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n + 1)]
    linarith [key n (by omega), hX.dist_sweep_last_le hs hs0 hc (i := n) rfl]

/-- Repeated sweeps keep the steps small. -/
theorem isFine_iterate (hc : IsFine s N c) (k : ℕ) : IsFine s N ((sweep N)^[k] c) := by
  induction k with
  | zero => exact hc
  | succ k ih => rw [Function.iterate_succ_apply']; exact hX.isFine_sweep hs hs0 ih

/-- A sweep of two close chains: a bound on their distance is averaged over the neighbours. -/
theorem dist_sweep_le (hc : IsFine s N c) (hc' : IsFine s N c')
    (hclose : ∀ i ≤ N, dist (c i) (c' i) ≤ 2 * s) {e e' : ℕ → ℝ}
    (he : ∀ i ≤ N, dist (c i) (c' i) ≤ e i) (h0 : e 0 ≤ e' 0) (hN : e N ≤ e' N)
    (hee' : ∀ i, i + 1 < N → (e i + e (i + 2)) / 2 ≤ e' (i + 1)) {i : ℕ} (hi : i ≤ N) :
    dist (sweep N c i) (sweep N c' i) ≤ e' i := by
  match i with
  | 0 => exact (he 0 hi).trans h0
  | i + 1 =>
    rcases hi.eq_or_lt with h | h
    · subst h
      rw [sweep_last, sweep_last]
      exact (he _ le_rfl).trans hN
    have h1 := hc i (by omega)
    have h2 := hc (i + 1) h
    have h1' := hc' i (by omega)
    have h2' := hc' (i + 1) h
    have hab : dist (c i) (c (i + 2)) ≤ 2 * s := by
      linarith [dist_triangle (c i) (c (i + 1)) (c (i + 2))]
    refine le_trans (hX.dist_mid_mid_le (D := 4 * s) (by linarith)
      (hX.isMid_sweep hs hs0 hc h) (hX.isMid_sweep hs hs0 hc' h) ?_ ?_ ?_) ?_
    · linarith
    · linarith [hclose (i + 2) (by omega), dist_triangle (c i) (c (i + 2)) (c' (i + 2))]
    · linarith [dist_triangle (c' i) (c' (i + 1)) (c' (i + 2))]
    · linarith [hee' i h, he i (by omega), he (i + 2) (by omega)]

/-- Repeated sweeps keep two close chains close. -/
theorem dist_iterate_le (hc : IsFine s N c) (hc' : IsFine s N c')
    (hclose : ∀ i ≤ N, dist (c i) (c' i) ≤ 2 * s) {e : ℕ → ℝ}
    (he : ∀ i ≤ N, dist (c i) (c' i) ≤ e i)
    (hconc : ∀ i, i + 1 < N → e i + e (i + 2) ≤ 2 * e (i + 1)) (k : ℕ) :
    ∀ i ≤ N, dist ((sweep N)^[k] c i) ((sweep N)^[k] c' i) ≤ min (2 * s) (e i) := by
  induction k with
  | zero => exact fun i hi => le_min (hclose i hi) (he i hi)
  | succ k ih =>
    intro i hi
    simp only [Function.iterate_succ_apply']
    have hcl := fun j hj => (ih j hj).trans (min_le_left _ _)
    refine le_min (hX.dist_sweep_le hs hs0 (hX.isFine_iterate hs hs0 hc k)
      (hX.isFine_iterate hs hs0 hc' k) hcl (e := fun _ => 2 * s) (e' := fun _ => 2 * s) hcl
      le_rfl le_rfl (fun _ _ => by linarith) hi) ?_
    exact hX.dist_sweep_le hs hs0 (hX.isFine_iterate hs hs0 hc k)
      (hX.isFine_iterate hs hs0 hc' k) hcl (fun j hj => (ih j hj).trans (min_le_right _ _))
      le_rfl le_rfl (fun j hj => by linarith [hconc j hj]) hi

/-- Two close chains with the same ends approach each other geometrically. -/
theorem dist_iterate_le_rate (hc : IsFine s N c) (hc' : IsFine s N c')
    (hclose : ∀ i ≤ N, dist (c i) (c' i) ≤ 2 * s) (h0 : c 0 = c' 0) (hN : c N = c' N) (k : ℕ) :
    ∀ i ≤ N, dist ((sweep N)^[k] c i) ((sweep N)^[k] c' i) ≤
      2 * s * rate N ^ k * ((i : ℝ) * ((N : ℝ) - i)) := by
  induction k with
  | zero =>
    intro i hi
    rw [pow_zero, mul_one, Function.iterate_zero_apply, Function.iterate_zero_apply]
    rcases (show i = 0 ∨ i = N ∨ (1 ≤ i ∧ i + 1 ≤ N) by omega) with rfl | rfl | ⟨h1, h2⟩
    · simp [h0]
    · simp [hN]
    · have e1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have e2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast h2
      have e3 : (1 : ℝ) ≤ (i : ℝ) * ((N : ℝ) - i) := one_le_mul_of_one_le_of_one_le e1 (by linarith)
      exact (hclose i hi).trans (le_mul_of_one_le_right (by positivity) e3)
  | succ k ih =>
    intro i hi
    simp only [Function.iterate_succ_apply']
    have hcl : ∀ j ≤ N, dist ((sweep N)^[k] c j) ((sweep N)^[k] c' j) ≤ 2 * s := fun j hj =>
      (hX.dist_iterate_le hs hs0 hc hc' hclose hclose (fun _ _ => by linarith) k j hj).trans
        (min_le_left _ _)
    refine hX.dist_sweep_le hs hs0 (hX.isFine_iterate hs hs0 hc k)
      (hX.isFine_iterate hs hs0 hc' k) hcl ih
      (e' := fun j => 2 * s * rate N ^ (k + 1) * ((j : ℝ) * ((N : ℝ) - j))) ?_ ?_ ?_ hi
    · simp
    · simp
    intro j hj
    have e1 : (j : ℝ) + 1 < N := by exact_mod_cast hj
    have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) e1
    have hw : ((j : ℝ) + 1) * ((N : ℝ) - (j + 1)) / (N : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity), sq]
      exact mul_le_mul e1.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
        (by linarith) hN0.le
    have hq : (0 : ℝ) ≤ 2 * s * rate N ^ k :=
      mul_nonneg (by linarith) (pow_nonneg (rate_nonneg (by omega)) k)
    have hr : rate N * (((j : ℝ) + 1) * ((N : ℝ) - (j + 1))) = ((j : ℝ) + 1) * ((N : ℝ) - (j + 1)) -
        ((j : ℝ) + 1) * ((N : ℝ) - (j + 1)) / (N : ℝ) ^ 2 := by
      rw [rate]; ring
    have key : ((j : ℝ) + 1) * ((N : ℝ) - (j + 1)) - 1 ≤
        rate N * (((j : ℝ) + 1) * ((N : ℝ) - (j + 1))) := by linarith
    have := mul_le_mul_of_nonneg_left key hq
    push_cast
    rw [pow_succ]
    linear_combination this

/-- The sweeps of a chain of small steps converge. -/
theorem exists_straightens [CompleteSpace X] (hc : IsFine s N c) : ∃ g, Straightens N c g := by
  rcases N.eq_zero_or_pos with rfl | hN
  · exact ⟨c, fun i hi => by
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact tendsto_const_nhds.congr fun k => (iterate_sweep_zero k).symm⟩
  have hclose : ∀ i ≤ N, dist (c i) (sweep N c i) ≤ 2 * s := by
    intro i hi
    match i with
    | 0 => rw [sweep_zero, dist_self]; positivity
    | i + 1 =>
      rcases hi.eq_or_lt with h | h
      · subst h
        rw [sweep_last, dist_self]
        positivity
      have hm := hX.isMid_sweep hs hs0 hc h
      linarith [hm.1, hc i (by omega), hc (i + 1) h, dist_comm (c i) (c (i + 1)),
        dist_triangle (c (i + 1)) (c i) (sweep N c (i + 1)),
        dist_triangle (c i) (c (i + 1)) (c (i + 2))]
  have hlim : ∀ i ≤ N, ∃ p, Tendsto (fun k => (sweep N)^[k] c i) atTop (𝓝 p) := fun i hi =>
    cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (rate N)
      (2 * s * ((i : ℝ) * ((N : ℝ) - i))) (rate_lt_one hN) fun k => by
        have := hX.dist_iterate_le_rate hs hs0 hc (hX.isFine_sweep hs hs0 hc) hclose
          sweep_zero.symm sweep_last.symm k i hi
        rw [Function.iterate_succ_apply]
        linarith
  choose g hg using hlim
  exact ⟨fun i => if h : i ≤ N then g i h else c i, fun i hi => by
    simpa only [dif_pos hi] using hg i hi⟩

/-- A fixed chain of small steps is its own limit. -/
theorem straightens_self (hc : IsFine s N c) (h : IsFixedChain N c) : Straightens N c c := by
  have step : ∀ i ≤ N, sweep N c i = c i := by
    intro i hi
    match i with
    | 0 => exact sweep_zero
    | i + 1 =>
      rcases hi.eq_or_lt with h' | h'
      · subst h'
        exact sweep_last
      exact hX.mid_unique (hX.isMid_sweep hs hs0 hc h') (h i h') (by
        linarith [hc i (by omega), hc (i + 1) h', dist_triangle (c i) (c (i + 1)) (c (i + 2))])
  have iter : ∀ k, ∀ i ≤ N, (sweep N)^[k] c i = c i := fun k => by
    induction k with
    | zero => exact fun i _ => rfl
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply', ← step i hi]
      match i with
      | 0 => exact ih 0 hi
      | i + 1 =>
        rcases hi.eq_or_lt with h' | h'
        · subst h'
          rw [sweep_last, sweep_last]
          exact ih _ le_rfl
        rw [sweep_of_lt h', sweep_of_lt h', ih i (by omega), ih (i + 2) (by omega)]
  exact fun i hi => tendsto_const_nhds.congr fun k => (iter k i hi).symm

end IsLocallyCN

namespace Straightens

variable (hX : IsLocallyCN X r) (hs : 8 * s < r) (hs0 : 0 ≤ s) (hc : IsFine s N c)
  (h : Straightens N c g)
include hX hs hs0 hc h

/-- The limit has small steps. -/
theorem isFine : IsFine s N g := fun i hi =>
  le_of_tendsto ((h i hi.le).dist (h (i + 1) hi))
    (Eventually.of_forall fun k => hX.isFine_iterate hs hs0 hc k i hi)

/-- Every inner point of the limit is the midpoint of its neighbours. -/
theorem isFixedChain : IsFixedChain N g := by
  intro i hi
  have t0 := h i (by omega)
  have t1 := (h (i + 1) hi.le).comp (tendsto_add_atTop_nat 1)
  have t2 := h (i + 2) (by omega)
  have hm : ∀ k, IsMid ((sweep N)^[k] c i) ((sweep N)^[k] c (i + 2))
      ((sweep N)^[k + 1] c (i + 1)) := fun k => by
    rw [Function.iterate_succ_apply']
    exact hX.isMid_sweep hs hs0 (hX.isFine_iterate hs hs0 hc k) hi
  exact ⟨tendsto_nhds_unique ((t0.dist t1).const_mul 2)
      ((t0.dist t2).congr fun k => ((hm k).1).symm),
    tendsto_nhds_unique ((t1.dist t2).const_mul 2)
      ((t0.dist t2).congr fun k => ((hm k).2).symm)⟩

/-- The limit is no longer than the chain. -/
theorem sum_le : N * dist (g 0) (g 1) ≤ ∑ i ∈ Finset.range N, dist (c i) (c (i + 1)) := by
  have hsum : ∀ k, ∑ i ∈ Finset.range N, dist ((sweep N)^[k] c i) ((sweep N)^[k] c (i + 1)) ≤
      ∑ i ∈ Finset.range N, dist (c i) (c (i + 1)) := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact (hX.sum_dist_sweep_le hs hs0 (hX.isFine_iterate hs hs0 hc k)).trans ih
  have hlim := tendsto_finsetSum (Finset.range N) fun i hi =>
    (h i (Finset.mem_range.1 hi).le).dist (h (i + 1) (Finset.mem_range.1 hi))
  refine le_trans (le_of_eq ?_) (le_of_tendsto hlim (Eventually.of_forall hsum))
  rw [Finset.sum_congr rfl fun i hi =>
    (h.isFixedChain hX hs hs0 hc).dist_eq (Finset.mem_range.1 hi)]
  simp

/-- A concave bound on the distance of two close chains holds for their limits. -/
theorem dist_le (hc' : IsFine s N c') (h' : Straightens N c' g')
    (hclose : ∀ i ≤ N, dist (c i) (c' i) ≤ 2 * s) {e : ℕ → ℝ}
    (he : ∀ i ≤ N, dist (c i) (c' i) ≤ e i)
    (hconc : ∀ i, i + 1 < N → e i + e (i + 2) ≤ 2 * e (i + 1)) {i : ℕ} (hi : i ≤ N) :
    dist (g i) (g' i) ≤ e i :=
  le_of_tendsto ((h i hi).dist (h' i hi)) (Eventually.of_forall fun k =>
    (hX.dist_iterate_le hs hs0 hc hc' hclose he hconc k i hi).trans (min_le_right _ _))

/-- Close chains with the same ends have the same limit. -/
theorem eq_of_close (hc' : IsFine s N c') (h' : Straightens N c' g') (h0 : c 0 = c' 0)
    (hN : c N = c' N) (hclose : ∀ i ≤ N, dist (c i) (c' i) ≤ 2 * s) {i : ℕ} (hi : i ≤ N) :
    g i = g' i := by
  rcases N.eq_zero_or_pos with rfl | hpos
  · obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [h.zero, h'.zero, h0]
  refine dist_eq_zero.1 (le_antisymm ?_ dist_nonneg)
  have hq := ((tendsto_pow_atTop_nhds_zero_of_lt_one (rate_nonneg hpos)
    (rate_lt_one hpos)).const_mul (2 * s)).mul_const ((i : ℝ) * ((N : ℝ) - i))
  rw [mul_zero, zero_mul] at hq
  exact le_of_tendsto_of_tendsto' ((h i hi).dist (h' i hi)) hq fun k =>
    hX.dist_iterate_le_rate hs hs0 hc hc' hclose h0 hN k i hi

end Straightens

end GarsideBaxter.CATZero
