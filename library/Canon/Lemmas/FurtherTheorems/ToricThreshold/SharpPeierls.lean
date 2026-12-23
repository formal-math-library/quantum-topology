import Canon.Lemmas.FurtherTheorems.ToricThreshold.FailedEdges
import Mathlib.Analysis.Real.Sqrt

/-!
# A sharp Peierls bound for chains of least weight

The edges of a finite multigraph fail independently.  Suppose that a failure of the decoder
leaves a trail of at least `L` edges whose failed edges are together no likelier than the others.
Between two failed edges the trail either has no further edge, or one, or more.  In the first two
cases it does not turn back, which excludes one edge at each vertex; in the last case only the two
ends of the run matter.  So the failure probability is at most `ρ ^ L` times a constant times the
number of vertices.

## Main results

* `FurtherTheorems.ToricThreshold.sum_errorWeight_le_of_trail`: the bound.
-/

open Finset EdgeTrail

namespace FurtherTheorems.ToricThreshold

variable {V ι : Type*} [DecidableEq V] [Fintype V] [DecidableEq ι] [Fintype ι] (s t : ι → V)

/-- A bound for the weight `y ^ k` of a run of `k` edges that goes on from the edge `m` at the
vertex `x` to the edge `e` at its endpoint `u`: no edge, one edge, or more edges, which are
accounted for by `κ`. -/
def runBound (y : ℝ) (κ : V → V → ℝ) (x : V) (m : ι) (u : V) (e : ι) : ℝ :=
  (if u = x ∧ e ≠ m then 1 else 0) +
    y * #{a ∈ edgesAt s t x | a ≠ m ∧ a ≠ e ∧ other s t a x = u} + κ x u

variable {s t} {y : ℝ} {κ : V → V → ℝ}

omit [Fintype V] in
/-- The bounds for runs are non-negative. -/
theorem runBound_nonneg (hy : 0 ≤ y) (hκ : ∀ x u, 0 ≤ κ x u) (x : V) (m : ι) (u : V) (e : ι) :
    0 ≤ runBound s t y κ x m u e := by
  refine add_nonneg (add_nonneg ?_ (mul_nonneg hy (Nat.cast_nonneg _))) (hκ x u)
  split_ifs <;> norm_num

omit [Fintype V] in
/-- The weight of a run between two edges of a trail is at most its bound. -/
theorem pow_length_le_runBound (hy : 0 ≤ y) (hκ0 : ∀ x u, 0 ≤ κ x u)
    (hκ : ∀ x l u, IsWalk s t x l u → l.Nodup → 2 ≤ l.length → y ^ l.length ≤ κ x u) {x u : V}
    {m e : ι} {l : List ι} (hw : IsWalk s t x l u) (hl : (m :: (l ++ [e])).Nodup) :
    y ^ l.length ≤ runBound s t y κ x m u e := by
  have h1 : (0 : ℝ) ≤ if u = x ∧ e ≠ m then 1 else 0 := by split_ifs <;> norm_num
  have h2 : 0 ≤ y * #{a ∈ edgesAt s t x | a ≠ m ∧ a ≠ e ∧ other s t a x = u} :=
    mul_nonneg hy (Nat.cast_nonneg _)
  have h3 := hκ0 x u
  unfold runBound
  match l, hw, hl with
  | [], hw, hl =>
    obtain rfl : x = u := hw
    have : e ≠ m := fun h => by simp [h] at hl
    rw [if_pos ⟨rfl, this⟩] at h1 ⊢
    simp only [List.length_nil, pow_zero]
    linarith
  | [a], hw, hl =>
    obtain ⟨ha, hu⟩ := hw
    replace hu : other s t a x = u := hu
    have hc : (1 : ℝ) ≤ #{a ∈ edgesAt s t x | a ≠ m ∧ a ≠ e ∧ other s t a x = u} := by
      refine Nat.one_le_cast.mpr (card_pos.mpr ⟨a, ?_⟩)
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at hl
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨ha, Ne.symm hl.1.1, hl.2.1, hu⟩
    have := mul_le_mul_of_nonneg_left hc hy
    simp only [List.length_singleton, pow_one]
    linarith
  | a :: b :: l, hw, hl =>
    have := hκ x (a :: b :: l) u hw
      (List.nodup_append.mp (List.nodup_cons.mp hl).2).1 (by simp)
    linarith

/-- The bounds for the runs from one edge to all others add up to a number that depends only on
the number of edges at a vertex and on `κ`. -/
theorem sum_runBound_le (hy : 0 ≤ y) (hκ0 : ∀ x u, 0 ≤ κ x u) {D : ℕ}
    (hD : ∀ v, #(edgesAt s t v) ≤ D + 1) {S : ℝ} (hS : ∀ x, ∑ u, κ x u ≤ S) {x : V} {m : ι}
    (hm : m ∈ edgesAt s t x) :
    ∑ u, ∑ e ∈ edgesAt s t u, runBound s t y κ x m u e ≤ D + y * D ^ 2 + (D + 1) * S := by
  have hne : ∀ {v : V} {a : ι}, a ∈ edgesAt s t v → #{e ∈ edgesAt s t v | e ≠ a} ≤ D :=
    fun {v a} ha => by
      rw [filter_ne', card_erase_of_mem ha]
      exact Nat.sub_le_of_le_add (hD v)
  simp only [runBound, sum_add_distrib]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have h : ∀ u, ∑ e ∈ edgesAt s t u, (if u = x ∧ e ≠ m then (1 : ℝ) else 0) =
        if u = x then (#{e ∈ edgesAt s t x | e ≠ m} : ℝ) else 0 := fun u => by
      split_ifs with hu
      · subst hu
        simp only [true_and, sum_boole]
      · simp [hu]
    simp only [h, sum_ite_eq', mem_univ, if_true]
    exact_mod_cast hne hm
  · have h : ∑ u, ∑ e ∈ edgesAt s t u, #{a ∈ edgesAt s t x | a ≠ m ∧ a ≠ e ∧ other s t a x = u} =
        ∑ a ∈ edgesAt s t x with a ≠ m, #{e ∈ edgesAt s t (other s t a x) | e ≠ a} := by
      simp only [card_filter]
      rw [sum_filter]
      refine ((sum_congr rfl fun u _ => sum_comm).trans sum_comm).trans
        (sum_congr rfl fun a _ => ?_)
      rw [sum_eq_single (other s t a x) (fun u _ hu => by simp [Ne.symm hu]) (by simp)]
      split_ifs with ha
      · simp [ha, eq_comm]
      · simp [ha]
    simp only [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hy
    have h' : ∑ a ∈ edgesAt s t x with a ≠ m, #{e ∈ edgesAt s t (other s t a x) | e ≠ a} ≤
        D * D :=
      (sum_le_card_nsmul _ _ D fun a _ => hne (mem_edgesAt_other a x)).trans
        (Nat.mul_le_mul_right D (hne hm))
    rw [← h] at h'
    rw [pow_two]
    exact_mod_cast h'
  · simp only [sum_const, nsmul_eq_mul]
    calc ∑ u, (#(edgesAt s t u) : ℝ) * κ x u ≤ ∑ u, ((D : ℝ) + 1) * κ x u :=
          sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hD u) (hκ0 x u)
      _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hS x) (by positivity)

omit [Fintype ι] in
/-- A trail whose failed edges are together no likelier than the others has weight at least one,
when a failed edge counts the inverse root of its odds and the others count a bound for it. -/
theorem one_le_pow_mul_listWeight {p : ι → ℝ} (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e < 1) {ρ : ℝ}
    (hρ : 0 < ρ) (hy0 : 0 ≤ y) (hy : ∀ e, p e / (1 - p e) ≤ (ρ * y) ^ 2) {E : Finset ι}
    (hE : ∀ e ∈ E, p e ≠ 0) {l : List ι} (hl : l.Nodup)
    (h : ∏ e ∈ l.toFinset ∩ E, p e / (1 - p e) ≤ ∏ e ∈ l.toFinset \ E, p e / (1 - p e)) :
    1 ≤ ρ ^ l.length * listWeight (fun e => (ρ * √(p e / (1 - p e)))⁻¹) y E l := by
  have ha : ∀ e, 0 ≤ p e / (1 - p e) := fun e => div_nonneg (h0 e) (sub_nonneg.mpr (h1 e).le)
  have hpos : 0 < ∏ e ∈ l.toFinset ∩ E, p e / (1 - p e) := prod_pos fun e he =>
    div_pos ((h0 e).lt_of_ne' (hE e (mem_inter.mp he).2)) (sub_pos.mpr (h1 e))
  have heq : ρ ^ l.length * listWeight (fun e => (ρ * √(p e / (1 - p e)))⁻¹) y E l =
      (∏ e ∈ l.toFinset ∩ E, (√(p e / (1 - p e)))⁻¹) * ∏ _e ∈ l.toFinset \ E, ρ * y := by
    have hfac : ∀ e, ρ * (if e ∈ E then (ρ * √(p e / (1 - p e)))⁻¹ else y) =
        if e ∈ E then (√(p e / (1 - p e)))⁻¹ else ρ * y := fun e => by
      split_ifs
      · rw [mul_inv, mul_inv_cancel_left₀ hρ.ne']
      · rfl
    rw [listWeight, ← List.prod_toFinset _ hl, ← List.toFinset_card_of_nodup hl, ← prod_const,
      ← prod_mul_distrib, prod_congr rfl fun e _ => hfac e, prod_ite, filter_mem_eq_inter,
      filter_notMem_eq_sdiff]
  rw [heq]
  refine (one_le_sq_iff₀ ?_).mp ?_
  · exact mul_nonneg (prod_nonneg fun e _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
      (prod_nonneg fun e _ => mul_nonneg hρ.le hy0)
  rw [mul_pow, ← prod_pow, ← prod_pow]
  simp only [inv_pow, Real.sq_sqrt (ha _), prod_inv_distrib]
  rw [inv_mul_eq_div, one_le_div hpos]
  exact h.trans (prod_le_prod (fun e _ => ha e) fun e _ => hy e)

/-- **Sharp Peierls bound.** The edge `e` fails with probability `p e`. Suppose that every edge set
in `P` has a trail of at least `L` edges for which the odds of the failed edges multiply to at most
the odds of the others. Then the probability of `P` is at most `ρ ^ L` times a constant times the
number of vertices, provided that all rates are small enough for the sum `z * (D + y * D ^ 2 +
(D + 1) * S)` over the ways to go on from a failed edge to the next to be less than one. Here every
vertex lies on at most `D + 1` edges, and `S` bounds the contribution of the runs of at least two
edges. -/
theorem sum_errorWeight_le_of_trail {p : ι → ℝ} (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e < 1) {ρ z : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hy0 : 0 ≤ y) (hy1 : y < 1) (hz0 : 0 ≤ z)
    (hy : ∀ e, p e / (1 - p e) ≤ (ρ * y) ^ 2) (hz : ∀ e, p e * (1 - p e) ≤ (ρ * z) ^ 2)
    (hκ0 : ∀ x u, 0 ≤ κ x u)
    (hκ : ∀ x l u, IsWalk s t x l u → l.Nodup → 2 ≤ l.length → y ^ l.length ≤ κ x u)
    {D : ℕ} (hD : ∀ v, #(edgesAt s t v) ≤ D + 1) {S : ℝ} (hS : ∀ x, ∑ u, κ x u ≤ S) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : z * (D + y * D ^ 2 + (D + 1) * S) ≤ r) {L : ℕ} (hL : 0 < L)
    (P : Finset (Finset ι))
    (hP : ∀ E ∈ P, errorWeight p E ≠ 0 → ∃ v w l, IsWalk s t v l w ∧ l.Nodup ∧ L ≤ l.length ∧
      ∏ e ∈ l.toFinset ∩ E, p e / (1 - p e) ≤ ∏ e ∈ l.toFinset \ E, p e / (1 - p e)) :
    ∑ E ∈ P, errorWeight p E ≤ ρ ^ L * (Fintype.card V * ((D + 1 : ℕ) * (z / (1 - r)))) := by
  set g : ι → ℝ := fun e => (ρ * √(p e / (1 - p e)))⁻¹ with hgdef
  have hw := errorWeight_nonneg h0 fun e => (h1 e).le
  have hg : ∀ e, 0 ≤ g e := fun e => inv_nonneg.mpr (mul_nonneg hρ0.le (Real.sqrt_nonneg _))
  have hK := runBound_nonneg (s := s) (t := t) hy0 hκ0
  have hpg : ∀ e, p e * g e ≤ z := fun e => by
    rcases (h0 e).eq_or_lt with h | h
    · rwa [← h, zero_mul]
    · have h' := sub_pos.mpr (h1 e)
      refine (pow_le_pow_iff_left₀ (mul_nonneg (h0 e) (hg e)) hz0 two_ne_zero).mp ?_
      have : (p e * g e) ^ 2 = p e * (1 - p e) / ρ ^ 2 := by
        rw [hgdef, mul_pow, inv_pow, mul_pow, Real.sq_sqrt (div_pos h h').le]
        field_simp
      rw [this, div_le_iff₀ (pow_pos hρ0 2), ← mul_pow, mul_comm z]
      exact hz e
  have hrun : ∀ x, ∀ m ∈ edgesAt s t x, ∀ l u, IsWalk s t x l u → ∀ e ∈ edgesAt s t u,
      (m :: (l ++ [e])).Nodup → y ^ l.length ≤ runBound s t y κ x m u e :=
    fun x m _ l u hw e _ hl => pow_length_le_runBound hy0 hκ0 hκ hw hl
  have hstep : ∀ x, ∀ m ∈ edgesAt s t x,
      ∑ u, ∑ e ∈ edgesAt s t u, p e * g e * runBound s t y κ x m u e ≤ r := fun x m hm =>
    calc _ ≤ ∑ u, ∑ e ∈ edgesAt s t u, z * runBound s t y κ x m u e :=
          sum_le_sum fun u _ => sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hpg e) (hK ..)
      _ ≤ z * (D + y * D ^ 2 + (D + 1) * S) := by
          simp only [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_runBound_le hy0 hκ0 hD hS hm) hz0
      _ ≤ r := hr
  have key : ∀ E ∈ P, errorWeight p E ≤ ρ ^ L * (errorWeight p E *
      recordSum s t g (runBound s t y κ) (Fintype.card ι) E) := fun E hE => by
    by_cases hE0 : errorWeight p E = 0
    · simp [hE0]
    obtain ⟨v, w, l, hwalk, hl, hLl, hle⟩ := hP E hE hE0
    have hpE : ∀ e ∈ E, p e ≠ 0 := fun e he h =>
      hE0 (prod_eq_zero (mem_univ e) (by rw [if_pos he, h]))
    have hone := one_le_pow_mul_listWeight h0 h1 hρ0 hy0 hy hpE hl hle
    have hex : ∃ e ∈ l, e ∈ E := by
      by_contra hno
      push Not at hno
      have : listWeight g y E l = y ^ l.length := by
        rw [listWeight, List.map_congr_left fun e he => if_neg (hno e he), List.map_const',
          List.prod_replicate]
      rw [this, ← mul_pow] at hone
      exact hone.not_gt (pow_lt_one₀ (mul_nonneg hρ0.le hy0)
        (mul_lt_one_of_nonneg_of_lt_one_right hρ1 hy0 hy1) (by omega))
    have hrec := listWeight_le_recordSum hg hK hy0 hy1.le hrun hwalk hl hex hl.length_le_card
    have hfin : 1 ≤ ρ ^ L * recordSum s t g (runBound s t y κ) (Fintype.card ι) E :=
      hone.trans (mul_le_mul (pow_le_pow_of_le_one hρ0.le hρ1 hLl) hrec
        (listWeight_nonneg hg hy0 ..) (pow_nonneg hρ0.le L))
    calc errorWeight p E = errorWeight p E * 1 := (mul_one _).symm
      _ ≤ errorWeight p E * (ρ ^ L * recordSum s t g (runBound s t y κ) (Fintype.card ι) E) :=
          mul_le_mul_of_nonneg_left hfin (hw E)
      _ = _ := by ring
  have hrec0 : ∀ E, 0 ≤ recordSum s t g (runBound s t y κ) (Fintype.card ι) E := fun E =>
    sum_nonneg fun u _ => sum_nonneg fun e _ => mul_nonneg (hg e) (by
      split_ifs
      exacts [sum_nonneg fun n _ => linkSum_nonneg hg hK .., le_rfl])
  calc ∑ E ∈ P, errorWeight p E
      ≤ ∑ E ∈ P, ρ ^ L * (errorWeight p E *
          recordSum s t g (runBound s t y κ) (Fintype.card ι) E) := sum_le_sum key
    _ ≤ ∑ E, ρ ^ L * (errorWeight p E *
          recordSum s t g (runBound s t y κ) (Fintype.card ι) E) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ P) fun E _ _ =>
          mul_nonneg (pow_nonneg hρ0.le L) (mul_nonneg (hw E) (hrec0 E))
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_errorWeight_recordSum_le h0 (fun e => (h1 e).le) hg hK
          hr0 hr1 hz0 hpg hD hstep _) (pow_nonneg hρ0.le L)

end FurtherTheorems.ToricThreshold
