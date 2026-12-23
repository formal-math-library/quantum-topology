/-
Stability of quasi-geodesics in geodesic spaces with the four-point condition.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Nat.Log

/-!
# The Morse lemma

Let `X` be a metric space in which `dist x z + dist y w` is at most
`max (dist x y + dist z w) (dist x w + dist y z) + δ`.  A finite chain of points with bounded
steps passes within logarithmic distance of every point of a segment joining its ends; hence a
chain that is a quasi-geodesic stays within bounded distance of such a segment, and conversely.

A segment from `a` to `b` is a map `f : ℝ → X` with `f 0 = a`, `f (dist a b) = b` and
`dist (f s) (f t) = |s - t|` on `[0, dist a b]`.

## Main results

* `Metric.FourPoint.exists_near_chain`: the logarithmic bound.
* `Metric.FourPoint.exists_morse_bound`: the stability of quasi-geodesic chains.
* `Metric.FourPoint.exists_near_sides`: segments form slim triangles.
-/

open Set

namespace Metric.FourPoint

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- The Gromov product of `x` and `y` at `p`. -/
noncomputable def product (p x y : X) : ℝ :=
  (dist p x + dist p y - dist x y) / 2

/-- The Gromov product is symmetric. -/
theorem product_comm (p x y : X) : product p x y = product p y x := by
  rw [product, product, add_comm (dist p x), dist_comm x]

/-- The Gromov products at a point satisfy the hyperbolicity inequality. -/
theorem min_product_le
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (p x y z : X) :
    min (product p x y) (product p y z) ≤ product p x z + δ / 2 := by
  have h := hδ x y z p
  have := dist_comm x p
  have := dist_comm y p
  have := dist_comm z p
  rcases le_total (dist x y + dist z p) (dist x p + dist y z) with h' | h' <;>
    simp only [product] at *
  · rw [max_eq_right h'] at h
    refine (min_le_right _ _).trans ?_
    linarith
  · rw [max_eq_left h'] at h
    refine (min_le_left _ _).trans ?_
    linarith

/-- A chain of at most `2 ^ k` steps, each of length at most `S`, has a point within
`product p (c 0) (c n) + k δ / 2 + S` of `p`. -/
theorem exists_near_chain
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (p : X) {S : ℝ}
    (hS : 0 ≤ S) :
    ∀ (k n : ℕ) (c : ℕ → X), n ≤ 2 ^ k → (∀ i, i < n → dist (c i) (c (i + 1)) ≤ S) →
      ∃ i, i ≤ n ∧ dist p (c i) ≤ product p (c 0) (c n) + k * (δ / 2) + S := by
  intro k
  induction k with
  | zero =>
    intro n c hn hc
    refine ⟨0, n.zero_le, ?_⟩
    have h1 : dist (c 0) (c n) ≤ S := by
      match n, hn, hc with
      | 0, _, _ => rw [dist_self]; exact hS
      | 1, _, hc => exact hc 0 one_pos
    have h2 := dist_triangle p (c n) (c 0)
    have h3 := dist_comm (c n) (c 0)
    simp only [product, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ k ih =>
    intro n c hn hc
    rw [pow_succ] at hn
    set m := n / 2 with hm
    have h := min_product_le hδ p (c 0) (c m) (c n)
    rcases le_total (product p (c 0) (c m)) (product p (c m) (c n)) with h' | h'
    · obtain ⟨i, hi, hd⟩ := ih m c (by omega) fun i hi => hc i (by omega)
      rw [min_eq_left h'] at h
      refine ⟨i, by omega, ?_⟩
      push_cast
      linarith
    · obtain ⟨i, hi, hd⟩ := ih (n - m) (fun i => c (m + i)) (by omega)
        fun i hi => hc (m + i) (by omega)
      rw [min_eq_right h'] at h
      simp only [add_zero, Nat.add_sub_of_le (show m ≤ n by omega)] at hd
      refine ⟨m + i, by omega, ?_⟩
      push_cast
      linarith

/-- A point within `product p x y + δ` of `p` lies on every segment from `x` to `y`. -/
theorem exists_dist_le_product
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (p x y : X) {f : ℝ → X}
    (hf0 : f 0 = x) (hf1 : f (dist x y) = y)
    (hf : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (f s) (f t) = |s - t|) :
    ∃ t ∈ Icc 0 (dist x y), dist p (f t) ≤ product p x y + δ := by
  set t := product x p y with ht
  have h0 : 0 ≤ t := by
    rw [ht, product]; linarith [dist_triangle p x y, dist_comm p x]
  have h1 : t ≤ dist x y := by
    rw [ht, product]; linarith [dist_triangle x y p, dist_comm y p]
  have hmem : t ∈ Icc 0 (dist x y) := ⟨h0, h1⟩
  have e1 : dist x (f t) = t := by
    rw [← hf0, hf 0 ⟨le_rfl, dist_nonneg⟩ t hmem, zero_sub, abs_neg, abs_of_nonneg h0]
  have e2 : dist (f t) y = dist x y - t := by
    conv_lhs => rw [← hf1]
    rw [hf t hmem _ ⟨dist_nonneg, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith)]
  refine ⟨t, hmem, ?_⟩
  have h := hδ x p y (f t)
  rw [e1, dist_comm y (f t), e2] at h
  simp only [product] at ht ⊢
  have := dist_comm p x
  have := dist_comm p y
  rcases le_total (dist x p + (dist x y - t)) (t + dist p y) with h' | h'
  · rw [max_eq_right h'] at h
    linarith
  · rw [max_eq_left h'] at h
    linarith

/-- Segments form slim triangles: each point of one side is within `2 δ` of one of the other two
sides. -/
theorem exists_near_sides
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) {x y z : X}
    {f g h : ℝ → X} (hf0 : f 0 = x) (hf1 : f (dist x y) = y)
    (hf : ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (f s) (f t) = |s - t|)
    (hg0 : g 0 = y) (hg1 : g (dist y z) = z)
    (hg : ∀ s ∈ Icc 0 (dist y z), ∀ t ∈ Icc 0 (dist y z), dist (g s) (g t) = |s - t|)
    (hh0 : h 0 = x) (hh1 : h (dist x z) = z)
    (hh : ∀ s ∈ Icc 0 (dist x z), ∀ t ∈ Icc 0 (dist x z), dist (h s) (h t) = |s - t|)
    {t : ℝ} (ht : t ∈ Icc 0 (dist x z)) :
    (∃ s ∈ Icc 0 (dist x y), dist (h t) (f s) ≤ 2 * δ) ∨
      ∃ s ∈ Icc 0 (dist y z), dist (h t) (g s) ≤ 2 * δ := by
  have e1 : dist x (h t) = t := by
    rw [← hh0, hh 0 ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have e2 : dist (h t) z = dist x z - t := by
    conv_lhs => rw [← hh1]
    rw [hh t ht _ ⟨dist_nonneg, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
  have e3 : product (h t) x z = 0 := by
    rw [product, dist_comm (h t) x, e1, e2]; ring
  have hm := min_product_le hδ (h t) x y z
  rw [e3, zero_add] at hm
  rcases min_le_iff.1 hm with h' | h'
  · obtain ⟨s, hs, hd⟩ := exists_dist_le_product hδ (h t) x y hf0 hf1 hf
    exact Or.inl ⟨s, hs, by linarith⟩
  · obtain ⟨s, hs, hd⟩ := exists_dist_le_product hδ (h t) y z hg0 hg1 hg
    exact Or.inr ⟨s, hs, by linarith⟩

/-- For `a, b ≥ 0` the numbers `D` with `D ≤ a * k + b` for every `k` with `c * D + e ≤ 2 ^ k`
are bounded. -/
theorem exists_bound_of_log {a b c e : ℝ} (ha : 0 ≤ a) :
    ∃ B : ℝ, ∀ D : ℝ, (∀ k : ℕ, c * D + e ≤ 2 ^ k → D ≤ a * k + b) → D ≤ B := by
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      |c| * (a * (k + 1) + |b|) + |e| ≤ (2 : ℝ) ^ k := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two : (1 : ℝ) < 2)
    set K := |c| * a + (|c| * (a + |b|) + |e|) with hK
    have hK0 : 0 ≤ K := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((tendsto_order.1 h).2 (1 / (K + 1)) (by positivity))
    refine ⟨max N 1, fun k hk => ?_⟩
    have hkN := hN k (le_trans (le_max_left _ _) hk)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
    rw [pow_one, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hkN
    have h3 : |c| * (a + |b|) + |e| ≤ (|c| * (a + |b|) + |e|) * k :=
      le_mul_of_one_le_right (by positivity) hk1
    nlinarith
  refine ⟨a * k₀ + |b|, fun D hD => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hex : ∃ j : ℕ, D ≤ a * (k₀ + j) + |b| ∧ c * D + e ≤ 2 ^ (k₀ + j) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (c * D + e) (one_lt_two : (1 : ℝ) < 2)
    refine ⟨k, ?_, hk.le.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
    have := hD (k₀ + k) (hk.le.trans (pow_le_pow_right₀ one_le_two (by omega)))
    push_cast at this
    linarith [le_abs_self b]
  classical
  obtain ⟨hj, hj'⟩ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, Nat.cast_zero, add_zero] at hj
    linarith
  obtain ⟨j, hj2⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [hj2, Nat.cast_succ] at hj
  have hDpos : 0 ≤ D := le_trans (by positivity) hlt.le
  have h2 := hk₀ (k₀ + j) (by omega)
  push_cast at h2
  have h3 : c * D + e ≤ |c| * (a * (k₀ + j + 1) + |b|) + |e| := by
    have h4 : c * D ≤ |c| * D := mul_le_mul_of_nonneg_right (le_abs_self c) hDpos
    have h5 : |c| * D ≤ |c| * (a * (k₀ + j + 1) + |b|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
    linarith [le_abs_self e]
  have h6 := hD (k₀ + j) (h3.trans h2)
  push_cast at h6
  exact Nat.find_min hex (show j < Nat.find hex by omega)
    ⟨by linarith [le_abs_self b], h3.trans h2⟩

/-- The Morse lemma, first half: every point of a segment is within a bound `R` of every chain of
points with steps at most `S` that joins the ends and is a quasi-geodesic; `R` depends on
`δ`, `S` and the constants alone. -/
theorem exists_segment_near_chain
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ f : ℝ → X, f 0 = a ∧ f (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (f s) (f t) = |s - t|)
    (S : ℝ) {L C : ℝ} (hL : 0 ≤ L) :
    ∃ R : ℝ, ∀ (n : ℕ) (c : ℕ → X), (∀ i, i < n → dist (c i) (c (i + 1)) ≤ S) →
      (∀ i j, i ≤ j → j ≤ n → ((j - i : ℕ) : ℝ) ≤ L * dist (c i) (c j) + C) →
      ∀ f : ℝ → X, f 0 = c 0 → f (dist (c 0) (c n)) = c n →
        (∀ s ∈ Icc 0 (dist (c 0) (c n)), ∀ t ∈ Icc 0 (dist (c 0) (c n)),
          dist (f s) (f t) = |s - t|) →
        ∀ t ∈ Icc 0 (dist (c 0) (c n)), ∃ i, i ≤ n ∧ dist (f t) (c i) ≤ R := by
  obtain ⟨B, hB⟩ := exists_bound_of_log (a := δ / 2) (b := |S| + 2) (c := L * 6 + 3)
    (e := L * 6 + |C| + 6) (by positivity)
  refine ⟨B + 1, fun n c hc hqg f hf0 hf1 hf => ?_⟩
  set d := dist (c 0) (c n) with hd
  -- the distance from a point of the segment to the chain
  let u : ℝ → ℝ := fun t => Metric.infDist (f t) (c '' {i | i ≤ n})
  have hne : (c '' {i | i ≤ n}).Nonempty := ⟨c 0, ⟨0, n.zero_le, rfl⟩⟩
  have hfin : (c '' {i | i ≤ n}).Finite := (Set.finite_le_nat n).image c
  have hwit : ∀ t, ∃ i, i ≤ n ∧ dist (f t) (c i) = u t := fun t => by
    obtain ⟨_, ⟨i, hi, rfl⟩, h⟩ := hfin.isCompact.exists_infDist_eq_dist hne (f t)
    exact ⟨i, hi, h.symm⟩
  have hcont : ContinuousOn u (Icc 0 d) := by
    refine (Metric.continuous_infDist_pt _).comp_continuousOn ?_
    refine Metric.continuousOn_iff.2 fun b hb ε hε => ⟨ε, hε, fun a ha hab => ?_⟩
    rw [hf a ha b hb]
    exact hab
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 (dist_nonneg : 0 ≤ d)) hcont
  suffices hbound : u t₀ ≤ B by
    intro t ht
    obtain ⟨i, hi, h⟩ := hwit t
    exact ⟨i, hi, by linarith [show u t ≤ u t₀ from hmax ht]⟩
  refine hB _ fun k hk => ?_
  set D := u t₀ with hD
  have hD0 : 0 ≤ D := Metric.infDist_nonneg
  have hDc : ∀ i, i ≤ n → D ≤ dist (f t₀) (c i) := fun i hi =>
    Metric.infDist_le_dist_of_mem ⟨i, hi, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  have hD2 : |S| + 2 < D := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  -- the points at distance `2 D` on either side
  set a := max 0 (t₀ - 2 * D) with ha
  set b := min d (t₀ + 2 * D) with hb
  have hat : a ≤ t₀ := max_le ht₀.1 (by linarith)
  have htb : t₀ ≤ b := le_min ht₀.2 (by linarith)
  have haI : a ∈ Icc 0 d := ⟨le_max_left _ _, hat.trans ht₀.2⟩
  have hbI : b ∈ Icc 0 d := ⟨ht₀.1.trans htb, min_le_left _ _⟩
  have hend : ∀ s, s ∈ Icc 0 d → (s = 0 ∨ s = d ∨ 2 * D ≤ |s - t₀|) →
      ∃ i, i ≤ n ∧ dist (f s) (c i) ≤ D ∧
        ∀ r ∈ Icc 0 (dist (f s) (c i)), ∀ g : ℝ → X, g 0 = f s →
          dist (g 0) (g r) ≤ dist (f s) (c i) → D ≤ dist (f t₀) (g r) := by
    rintro s hs h
    rcases h with rfl | rfl | h
    · refine ⟨0, n.zero_le, by rw [hf0, dist_self]; exact hD0, fun r hr g hg hgr => ?_⟩
      rw [hf0, dist_self] at hgr
      rw [hf0] at hg
      have h1 := hDc 0 n.zero_le
      rw [hg] at hgr
      have h2 := dist_triangle (f t₀) (g r) (c 0)
      linarith [dist_comm (g r) (c 0)]
    · refine ⟨n, le_rfl, by rw [hf1, dist_self]; exact hD0, fun r hr g hg hgr => ?_⟩
      rw [hf1, dist_self] at hgr
      rw [hf1] at hg
      have h1 := hDc n le_rfl
      rw [hg] at hgr
      have h2 := dist_triangle (f t₀) (g r) (c n)
      linarith [dist_comm (g r) (c n)]
    · obtain ⟨i, hi, hdi⟩ := hwit s
      have hle : dist (f s) (c i) ≤ D := hdi.le.trans (hmax hs)
      refine ⟨i, hi, hle, fun r hr g hg hgr => ?_⟩
      rw [hg] at hgr
      have h2 := dist_triangle (f t₀) (g r) (f s)
      rw [hf t₀ ht₀ s hs, abs_sub_comm] at h2
      linarith [dist_comm (g r) (f s)]
  obtain ⟨ia, hia, hda, hga⟩ := hend a haI (by
    rcases le_total 0 (t₀ - 2 * D) with h | h
    · refine Or.inr (Or.inr ?_)
      rw [ha, max_eq_right h, show t₀ - 2 * D - t₀ = -(2 * D) by ring, abs_neg]
      exact le_abs_self _
    · exact Or.inl (by rw [ha, max_eq_left h]))
  obtain ⟨ib, hib, hdb, hgb⟩ := hend b hbI (by
    rcases le_total d (t₀ + 2 * D) with h | h
    · exact Or.inr (Or.inl (by rw [hb, min_eq_left h]))
    · refine Or.inr (Or.inr ?_)
      rw [hb, min_eq_right h, add_sub_cancel_left]
      exact le_abs_self _)
  obtain ⟨ga, hga0, hga1, hga'⟩ := hseg (f a) (c ia)
  obtain ⟨gb, hgb0, hgb1, hgb'⟩ := hseg (f b) (c ib)
  obtain ⟨Na, hNa1, hNa2⟩ : ∃ N : ℕ, dist (f a) (c ia) ≤ N ∧ (N : ℝ) ≤ D + 1 :=
    ⟨⌈dist (f a) (c ia)⌉₊, Nat.le_ceil _,
      by linarith [Nat.ceil_lt_add_one (dist_nonneg (x := f a) (y := c ia))]⟩
  obtain ⟨Nb, hNb1, hNb2⟩ : ∃ N : ℕ, dist (f b) (c ib) ≤ N ∧ (N : ℝ) ≤ D + 1 :=
    ⟨⌈dist (f b) (c ib)⌉₊, Nat.le_ceil _,
      by linarith [Nat.ceil_lt_add_one (dist_nonneg (x := f b) (y := c ib))]⟩
  -- the part of the chain between them
  set m := max ia ib - min ia ib with hm
  have hm' : (m : ℝ) ≤ L * (6 * D) + |C| := by
    have h1 := hqg (min ia ib) (max ia ib) min_le_max (max_le hia hib)
    have h2 : dist (c (min ia ib)) (c (max ia ib)) = dist (c ia) (c ib) := by
      rcases le_total ia ib with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, dist_comm]
    rw [h2] at h1
    have h3 : dist (c ia) (c ib) ≤ 6 * D := by
      have h4 := dist_triangle4 (c ia) (f a) (f b) (c ib)
      rw [hf a haI b hbI] at h4
      have := dist_comm (c ia) (f a)
      have h5 : |a - b| ≤ 4 * D := by
        rw [abs_sub_le_iff]
        constructor <;>
          linarith [le_max_right 0 (t₀ - 2 * D), min_le_right d (t₀ + 2 * D)]
      linarith
    have := le_abs_self C
    nlinarith
  let mid : ℕ → X := fun j => if ia ≤ ib then c (ia + j) else c (ia - j)
  let w : ℕ → X := fun j =>
    if j ≤ Na then ga (min (j : ℝ) (dist (f a) (c ia)))
    else if j ≤ Na + m then mid (j - Na)
    else gb (min ((Na + m + Nb - j : ℕ) : ℝ) (dist (f b) (c ib)))
  have hw0 : w 0 = f a := by simp [w, hga0]
  have hwNa : w Na = mid 0 := by
    simp [w, min_eq_right hNa1, hga1, mid]
  have hmidm : mid m = c ib := by
    simp only [mid]
    split_ifs with h <;> congr 1 <;> omega
  have hwmid : ∀ j, j ≤ m → w (Na + j) = mid j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hwNa
    · simp only [w]
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have hwb : ∀ j, Na + m ≤ j → w j = gb (min ((Na + m + Nb - j : ℕ) : ℝ) (dist (f b) (c ib))) := by
    intro j hj
    rcases hj.lt_or_eq with hj' | rfl
    · simp only [w]
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [hwmid m le_rfl, hmidm, Nat.add_sub_cancel_left, min_eq_right hNb1, hgb1]
  set N := Na + m + Nb with hN
  have hwN : w N = f b := by
    rw [hwb N (by omega)]
    simp [hN, hgb0, dist_nonneg]
  have hstepseg : ∀ (g : ℝ → X) (ℓ : ℝ), 0 ≤ ℓ →
      (∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, dist (g s) (g t) = |s - t|) → ∀ i : ℕ,
      dist (g (min (i : ℝ) ℓ)) (g (min ((i : ℝ) + 1) ℓ)) ≤ 1 := by
    intro g ℓ hℓ hg i
    rw [hg _ ⟨le_min i.cast_nonneg hℓ, min_le_right _ _⟩ _
      ⟨le_min (by positivity) hℓ, min_le_right _ _⟩]
    calc |min (i : ℝ) ℓ - min ((i : ℝ) + 1) ℓ| ≤ |(i : ℝ) - ((i : ℝ) + 1)| := by
          refine le_trans (abs_min_sub_min_le_max _ _ _ _) ?_
          simp
      _ = 1 := by simp
  have hstep : ∀ j, j < N → dist (w j) (w (j + 1)) ≤ |S| + 1 := by
    intro j hj
    rcases lt_or_ge j Na with h1 | h1
    · simp only [w]
      rw [if_pos h1.le, if_pos (show j + 1 ≤ Na by omega), Nat.cast_add_one]
      linarith [hstepseg ga _ dist_nonneg hga' j, abs_nonneg S]
    · rcases lt_or_ge j (Na + m) with h2 | h2
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [hwmid i (by omega), Nat.add_assoc, hwmid (i + 1) (by omega)]
        simp only [mid]
        have := le_abs_self S
        split_ifs with h
        · have := hc (ia + i) (by omega)
          rw [Nat.add_assoc] at this
          linarith
        · have := hc (ia - (i + 1)) (by omega)
          rw [show ia - (i + 1) + 1 = ia - i by omega, dist_comm] at this
          linarith
      · rw [hwb j h2, hwb (j + 1) (by omega), dist_comm]
        have h3 := hstepseg gb _ dist_nonneg hgb' (Na + m + Nb - (j + 1))
        rw [← Nat.cast_add_one, show Na + m + Nb - (j + 1) + 1 = Na + m + Nb - j by omega] at h3
        linarith [abs_nonneg S]
  -- every point of the new chain is far from the middle point
  have hfar : ∀ j, j ≤ N → D ≤ dist (f t₀) (w j) := by
    intro j hj
    rcases le_or_gt j Na with h1 | h1
    · simp only [w]
      rw [if_pos h1]
      have hmem : min (j : ℝ) (dist (f a) (c ia)) ∈ Icc 0 (dist (f a) (c ia)) :=
        ⟨le_min j.cast_nonneg dist_nonneg, min_le_right _ _⟩
      refine hga _ hmem ga hga0 ?_
      rw [hga' 0 ⟨le_rfl, dist_nonneg⟩ _ hmem, zero_sub, abs_neg, abs_of_nonneg hmem.1]
      exact hmem.2
    · rcases le_or_gt j (Na + m) with h2 | h2
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1.le
        rw [hwmid i (by omega)]
        simp only [mid]
        split_ifs with h <;> exact hDc _ (by omega)
      · rw [hwb j h2.le]
        have hmem : min ((Na + m + Nb - j : ℕ) : ℝ) (dist (f b) (c ib)) ∈
            Icc 0 (dist (f b) (c ib)) :=
          ⟨le_min (Nat.cast_nonneg _) dist_nonneg, min_le_right _ _⟩
        refine hgb _ hmem gb hgb0 ?_
        rw [hgb' 0 ⟨le_rfl, dist_nonneg⟩ _ hmem, zero_sub, abs_neg, abs_of_nonneg hmem.1]
        exact hmem.2
  have hzero : product (f t₀) (w 0) (w N) = 0 := by
    rw [hw0, hwN, product, hf t₀ ht₀ a haI, hf t₀ ht₀ b hbI, hf a haI b hbI,
      abs_of_nonneg (show 0 ≤ t₀ - a by linarith), abs_of_nonpos (show t₀ - b ≤ 0 by linarith),
      abs_of_nonpos (show a - b ≤ 0 by linarith)]
    ring
  have hNk : N ≤ 2 ^ k := by
    have h : (N : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      rw [hN]
      push_cast
      nlinarith
    exact_mod_cast h
  obtain ⟨i, hi, hnear⟩ := exists_near_chain hδ (f t₀) (S := |S| + 1) (by positivity) k N w
    hNk hstep
  rw [hzero] at hnear
  linarith [hfar i hi, mul_comm (δ / 2) (k : ℝ)]

/-- The Morse lemma: a quasi-geodesic chain with steps at most `S` and a segment joining its ends
are within a bound `R` of each other; `R` depends on `δ`, `S` and the constants alone. -/
theorem exists_morse_bound
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ f : ℝ → X, f 0 = a ∧ f (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (f s) (f t) = |s - t|)
    (S : ℝ) {L C : ℝ} (hL : 0 ≤ L) :
    ∃ R : ℝ, ∀ (n : ℕ) (c : ℕ → X), (∀ i, i < n → dist (c i) (c (i + 1)) ≤ S) →
      (∀ i j, i ≤ j → j ≤ n → ((j - i : ℕ) : ℝ) ≤ L * dist (c i) (c j) + C) →
      ∀ f : ℝ → X, f 0 = c 0 → f (dist (c 0) (c n)) = c n →
        (∀ s ∈ Icc 0 (dist (c 0) (c n)), ∀ t ∈ Icc 0 (dist (c 0) (c n)),
          dist (f s) (f t) = |s - t|) →
        (∀ t ∈ Icc 0 (dist (c 0) (c n)), ∃ i, i ≤ n ∧ dist (f t) (c i) ≤ R) ∧
          ∀ i, i ≤ n → ∃ t ∈ Icc 0 (dist (c 0) (c n)), dist (c i) (f t) ≤ R := by
  obtain ⟨R, hR⟩ := exists_segment_near_chain hδ hδ0 hseg S (L := L) (C := C) hL
  refine ⟨|R| + |S| * (L * (2 * |R| + 1) + |C| + 1),
    fun n c hc hqg f hf0 hf1 hf => ⟨fun t ht => ?_, fun i hi => ?_⟩⟩
  · obtain ⟨j, hj, hd⟩ := hR n c hc hqg f hf0 hf1 hf t ht
    exact ⟨j, hj, by
      nlinarith [le_abs_self R, abs_nonneg C,
        mul_nonneg (abs_nonneg S)
          (show 0 ≤ L * (2 * |R| + 1) + |C| + 1 by positivity)]⟩
  -- the indices of the chain points near two points of the segment a unit apart
  set d := dist (c 0) (c n) with hd
  set N := ⌈d⌉₊ with hN
  have hmem : ∀ k : ℕ, min (k : ℝ) d ∈ Icc 0 d := fun k =>
    ⟨le_min k.cast_nonneg dist_nonneg, min_le_right _ _⟩
  choose j hjn hjd using fun k : ℕ => hR n c hc hqg f hf0 hf1 hf _ (hmem k)
  let j' : ℕ → ℕ := fun k => if k = 0 then 0 else if N < k then n else j k
  have hj' : ∀ k, j' k ≤ n ∧ dist (f (min (k : ℝ) d)) (c (j' k)) ≤ |R| := by
    intro k
    simp only [j']
    split_ifs with h0 h1
    · subst h0
      simp [hf0, hd]
    · have : d ≤ k := (Nat.le_ceil d).trans (by exact_mod_cast h1.le)
      simp [min_eq_right this, hf1]
    · exact ⟨hjn k, (hjd k).trans (le_abs_self R)⟩
  have hj0 : j' 0 = 0 := rfl
  have hjN : j' (N + 1) = n := by simp [j']
  have hex : ∃ k, i ≤ j' k := ⟨N + 1, hjN.symm ▸ hi⟩
  classical
  have hk := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, hj0, Nat.le_zero] at hk
    subst hk
    exact ⟨0, ⟨le_rfl, dist_nonneg⟩, by rw [hf0, dist_self]; positivity⟩
  obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [hk'] at hk
  have hlt : j' k < i := not_le.1 (Nat.find_min hex (by omega))
  set p := j' k with hp
  set q := j' (k + 1) with hq
  have hpq : dist (c p) (c q) ≤ 2 * |R| + 1 := by
    have h1 := dist_triangle4 (c p) (f (min (k : ℝ) d)) (f (min ((k + 1 : ℕ) : ℝ) d)) (c q)
    rw [hf _ (hmem k) _ (hmem (k + 1))] at h1
    have := dist_comm (c p) (f (min (k : ℝ) d))
    have h2 : |min (k : ℝ) d - min ((k + 1 : ℕ) : ℝ) d| ≤ 1 := by
      refine le_trans (abs_min_sub_min_le_max _ _ _ _) ?_
      simp
    linarith [(hj' k).2, (hj' (k + 1)).2]
  have hgap : ((i - p : ℕ) : ℝ) ≤ L * (2 * |R| + 1) + |C| + 1 := by
    have h1 := hqg p q (hlt.le.trans hk) (hj' (k + 1)).1
    have h2 : ((i - p : ℕ) : ℝ) ≤ ((q - p : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hk p
    nlinarith [le_abs_self C]
  refine ⟨min (k : ℝ) d, hmem k, ?_⟩
  have hwalk : ∀ r, p + r ≤ i → dist (c p) (c (p + r)) ≤ r * |S| := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      refine le_trans (dist_triangle _ (c (p + r)) _) ?_
      have := hc (p + r) (by omega)
      have := le_abs_self S
      have := ih (by omega)
      push_cast
      rw [← Nat.add_assoc]
      linarith
  have h3 := hwalk (i - p) (by omega)
  rw [Nat.add_sub_cancel' hlt.le] at h3
  have h4 := dist_triangle (c i) (c p) (f (min (k : ℝ) d))
  have h5 := (hj' k).2
  have h6 : ((i - p : ℕ) : ℝ) * |S| ≤ |S| * (L * (2 * |R| + 1) + |C| + 1) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hgap (abs_nonneg S)
  linarith [dist_comm (c i) (c p), dist_comm (c p) (f (min (k : ℝ) d))]

end Metric.FourPoint
