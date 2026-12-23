/-
A closed family of lines with two ends is uniformly quasi-geodesic.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.Between
import Mathlib.Order.Interval.Finset.Basic

/-!
# Families of lines

Consider sequences of points of a space with the four-point condition, indexed by the integers, with
bounded steps, that run from one end to another one.  If limits of translates of such sequences are
sequences of the same kind, then they are quasi-geodesics with uniform constants: a long detour
would have a point at which its translates converge to a sequence with only one end.

## Main definitions

* `FurtherNotions.FlowSpace.IsLineFamily C L`: such a family of sequences.

## Main results

* `FurtherNotions.FlowSpace.IsLineFamily.exists_product_le_uniform`
* `FurtherNotions.FlowSpace.IsLineFamily.exists_abs_sub_le`
-/

open Filter Metric.FourPoint

namespace FurtherNotions.FlowSpace

variable {X : Type*} [PseudoMetricSpace X] {δ L : ℝ} {C : Set (ℤ → X)} {c : ℤ → X}

/-- A family of sequences with steps at most `L`, each with two ends, that contains the shifts of
its members and, up to isometry, a limit of each sequence of members. The limit is one as in a
discrete group: on every window infinitely many of the members have exactly its distances. -/
structure IsLineFamily (C : Set (ℤ → X)) (L : ℝ) : Prop where
  shift : ∀ c ∈ C, ∀ j : ℤ, (fun k => c (j + k)) ∈ C
  dist_succ_le : ∀ c ∈ C, ∀ k, dist (c k) (c (k + 1)) ≤ L
  exists_limit : ∀ c : ℕ → ℤ → X, (∀ n, c n ∈ C) → ∃ c' ∈ C, ∀ N : ℤ, ∃ᶠ n in atTop,
    ∀ i j : ℤ, |i| ≤ N → |j| ≤ N → dist (c n i) (c n j) = dist (c' i) (c' j)
  exists_product_le : ∀ c ∈ C, ∃ M, ∀ i k, i ≤ 0 → 0 ≤ k → product (c 0) (c i) (c k) ≤ M
  exists_le_dist : ∀ c ∈ C, ∀ R, ∃ T, ∀ k : ℤ, T ≤ |k| → R ≤ dist (c 0) (c k)

/-- If `a` and `b` are far from `o` in different directions, then one of them sees two points with a
large product at `o` under a larger product. -/
theorem product_add_one_le (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) {o a b p q : X}
    (ha : 2 * δ + 1 + 2 * product o a b ≤ dist o a) (hb : 2 * δ + 1 + 2 * product o a b ≤ dist o b)
    (hpq : product o a b + δ < product o p q) :
    product o p q + 1 ≤ product a p q ∨ product o p q + 1 ≤ product b p q := by
  have h0 := delta_nonneg hδ o
  have key : ∀ z, 2 * δ + 1 + 2 * product o a b ≤ dist o z →
      product o z q ≤ product o a b + δ / 2 → product o p q + 1 ≤ product z p q := fun z hz h => by
    have h1 : product z p q = product o p q + dist o z - product o z p - product o z q := by
      simp only [product, dist_comm z]
      ring
    rcases min_le_iff.1 (min_product_le hδ o z p q) with h2 | h2 <;> linarith
  refine (min_le_iff.1 (min_product_le hδ o a q b)).imp (key a ha) fun h => key b hb ?_
  rwa [product_comm]

namespace IsLineFamily

theorem dist_le (h : IsLineFamily C L) (hc : c ∈ C) (i j : ℤ) :
    dist (c i) (c j) ≤ L * |(i : ℝ) - j| := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, abs_sub_comm]
    exact this j i (le_of_not_ge hij)
  obtain ⟨n, rfl⟩ := Int.le.dest hij
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h.dist_succ_le c hc (i + n)
    have h2 := dist_triangle (c i) (c (i + n)) (c (i + n + 1))
    have h3 := ih (by omega)
    push_cast at h3 ⊢
    rw [abs_of_nonpos (by linarith)] at h3 ⊢
    rw [← add_assoc]
    linarith

theorem nonneg (h : IsLineFamily C L) (hc : c ∈ C) : 0 ≤ L :=
  dist_nonneg.trans (h.dist_succ_le c hc 0)

/-- In bounded time a sequence goes far in two different directions. -/
theorem exists_far (h : IsLineFamily C L) (κ : ℝ) : ∃ T : ℤ, 0 ≤ T ∧ ∀ c ∈ C, ∃ t, 0 ≤ t ∧ t ≤ T ∧
    κ + 2 * product (c 0) (c (-t)) (c t) ≤ dist (c 0) (c (-t)) ∧
      κ + 2 * product (c 0) (c (-t)) (c t) ≤ dist (c 0) (c t) := by
  by_contra! h0
  choose c hc hfar using fun n : ℕ => h0 n (Int.natCast_nonneg n)
  obtain ⟨c', hc', hlim⟩ := h.exists_limit c hc
  obtain ⟨M, hM⟩ := h.exists_product_le c' hc'
  obtain ⟨T, hT⟩ := h.exists_le_dist c' hc' (κ + 2 * M)
  set t := max T 0
  have ht : 0 ≤ t := le_max_right _ _
  obtain ⟨n, hn, hnt⟩ := ((hlim t).and_eventually (eventually_ge_atTop t.toNat)).exists
  have h1 := hn 0 t (by simpa using ht) (abs_of_nonneg ht).le
  have h2 := hn 0 (-t) (by simpa using ht) (by rw [abs_neg, abs_of_nonneg ht])
  have h3 := hn (-t) t (by rw [abs_neg, abs_of_nonneg ht]) (abs_of_nonneg ht).le
  have h4 : product (c n 0) (c n (-t)) (c n t) = product (c' 0) (c' (-t)) (c' t) := by
    simp only [product, h1, h2, h3]
  have h5 := hM (-t) t (by omega) ht
  have h6 := hT t ((le_max_left _ _).trans (le_abs_self _))
  have h7 := hT (-t) ((le_max_left _ _).trans ((le_abs_self _).trans_eq (abs_neg t).symm))
  have h8 := hfar n t ht (by omega) (by rw [h4, h2]; linarith)
  rw [h4, h1] at h8
  linarith

/-- **The sequences make no long detours**, with a bound for the whole family. -/
theorem exists_product_le_uniform (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (h : IsLineFamily C L) :
    ∃ D, 0 ≤ D ∧ ∀ c ∈ C, ∀ i j k, i ≤ j → j ≤ k → product (c j) (c i) (c k) ≤ D := by
  obtain ⟨T, hT0, hT⟩ := h.exists_far (2 * δ + 1)
  refine ⟨max 0 (L * T + δ), le_max_left _ _, fun c hc i j k hij hjk => ?_⟩
  by_contra! hD
  have hL := h.nonneg hc
  have h0 := delta_nonneg hδ (c 0)
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (Finset.Icc i k)
    (fun j => product (c j) (c i) (c k)) ⟨j, Finset.mem_Icc.2 ⟨hij, hjk⟩⟩
  have hs' := Finset.mem_Icc.1 hs
  have h1 : L * T + δ < product (c s) (c i) (c k) :=
    ((le_max_right _ _).trans_lt hD).trans_le (hmax j (Finset.mem_Icc.2 ⟨hij, hjk⟩))
  -- the ends of the window are far away
  have h2 : ∀ a b : ℤ, L * T + δ < dist (c a) (c b) → T < |a - b| := fun a b hab => by
    by_contra! hle
    have h3 := h.dist_le hc a b
    have h4 : |(a : ℝ) - b| ≤ T := by exact_mod_cast hle
    nlinarith
  have h3 := h2 s i (h1.trans_le (product_le_dist _ _ _))
  have h4 := h2 s k (h1.trans_le (by rw [product_comm]; exact product_le_dist _ _ _))
  rw [abs_of_nonneg (by omega)] at h3
  rw [abs_of_nonpos (by omega)] at h4
  obtain ⟨t, ht0, htT, ha, hb⟩ := hT _ (h.shift c hc s)
  simp only [add_zero] at ha hb
  have h5 : product (c s) (c (s + -t)) (c (s + t)) ≤ L * T := by
    refine (product_le_dist _ _ _).trans ((h.dist_le hc _ _).trans
      (mul_le_mul_of_nonneg_left ?_ hL))
    push_cast
    rw [sub_add_cancel_left, neg_neg, abs_of_nonneg (by exact_mod_cast ht0)]
    exact_mod_cast htT
  rcases product_add_one_le hδ ha hb (p := c i) (q := c k) (by linarith) with h6 | h6
  · linarith [hmax (s + -t) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]
  · linarith [hmax (s + t) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)]

/-- In bounded time every sequence goes far from its start and stays there. -/
theorem exists_forall_le_dist (h : IsLineFamily C L) {D : ℝ}
    (hD : ∀ c ∈ C, ∀ i j k, i ≤ j → j ≤ k → product (c j) (c i) (c k) ≤ D) (R : ℝ) :
    ∃ T : ℕ, ∀ c ∈ C, ∀ n : ℕ, T ≤ n → R ≤ dist (c 0) (c n) := by
  by_contra! h0
  choose c hc n hn hR using h0
  obtain ⟨c', hc', hlim⟩ := h.exists_limit c hc
  obtain ⟨T, hT⟩ := h.exists_le_dist c' hc' (D + R)
  set t := max T 0
  have ht : 0 ≤ t := le_max_right _ _
  obtain ⟨N, hN, hNt⟩ := ((hlim t).and_eventually (eventually_ge_atTop t.toNat)).exists
  have h1 := hN 0 t (by simpa using ht) (abs_of_nonneg ht).le
  have h2 := hT t ((le_max_left _ _).trans (le_abs_self _))
  have h3 := hn N
  have h4 := hD (c N) (hc N) 0 t (n N) ht (by omega)
  have h5 := product_le_dist (c N 0) (c N (n N)) (c N t)
  have h6 := product_add_product (c N t) (c N 0) (c N (n N))
  have h7 := hR N
  rw [product_comm] at h5
  rw [dist_comm (c N t)] at h6
  linarith

/-- **The sequences are quasi-geodesics**, with constants for the whole family. -/
theorem exists_abs_sub_le (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (h : IsLineFamily C L) :
    ∃ a, 0 ≤ a ∧ ∀ c ∈ C, ∀ i j : ℤ, |(i : ℝ) - j| ≤ a * (dist (c i) (c j) + 1) := by
  obtain ⟨D, hD0, hD⟩ := h.exists_product_le_uniform hδ
  obtain ⟨T, hT⟩ := h.exists_forall_le_dist hD (2 * D + 1)
  have hstep : ∀ n : ℕ, ∀ c ∈ C, (n : ℝ) ≤ dist (c 0) (c ((n * (T + 1) : ℕ))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro c hc
      have h1 := ih c hc
      have h2 := hT _ (h.shift c hc (n * (T + 1) : ℕ)) (T + 1) (by omega)
      have h3 := hD c hc 0 (n * (T + 1) : ℕ) ((n + 1) * (T + 1) : ℕ) (by positivity) (by
        push_cast
        nlinarith)
      rw [add_zero, ← Nat.cast_add, ← Nat.succ_mul] at h2
      simp only [product, dist_comm _ (c 0)] at h3
      push_cast at h1 h2 h3 ⊢
      linarith
  refine ⟨(T + 1) * (1 + |L| * T), by positivity, fun c hc i j => ?_⟩
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, abs_sub_comm]
    exact this j i (le_of_not_ge hij)
  obtain ⟨k, rfl⟩ := Int.le.dest hij
  obtain ⟨n, r, hr, rfl⟩ : ∃ n r, r ≤ T ∧ k = n * (T + 1) + r :=
    ⟨k / (T + 1), k % (T + 1), Nat.lt_succ_iff.1 (k.mod_lt T.succ_pos), (Nat.div_add_mod' k _).symm⟩
  have h1 := hstep n _ (h.shift c hc i)
  have h2 := h.dist_le hc (i + (n * (T + 1) : ℕ)) (i + (n * (T + 1) + r : ℕ))
  have h3 := dist_triangle_right (c i) (c (i + (n * (T + 1) : ℕ))) (c (i + (n * (T + 1) + r : ℕ)))
  have hr' : (r : ℝ) ≤ T := Nat.cast_le.2 hr
  rw [add_zero] at h1
  have h4 : L * |((i + (n * (T + 1) : ℕ) : ℤ) : ℝ) - (i + (n * (T + 1) + r : ℕ) : ℤ)| ≤
      |L| * T := by
    refine mul_le_mul (le_abs_self L) ?_ (abs_nonneg _) (abs_nonneg L)
    push_cast
    rw [show (i : ℝ) + n * (T + 1) - (i + (n * (T + 1) + r)) = -r by ring, abs_neg, Nat.abs_cast]
    exact hr'
  set d := dist (c i) (c (i + (n * (T + 1) + r : ℕ)))
  have h5 : (n : ℝ) ≤ d + |L| * T := by linarith
  push_cast
  rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
  have hd : 0 ≤ d := dist_nonneg
  have hLT : 0 ≤ |L| * T := by positivity
  calc (n : ℝ) * (T + 1) + r ≤ (T + 1) * (n + 1) := by linarith
    _ ≤ (T + 1) * ((1 + |L| * T) * (d + 1)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by ring

end IsLineFamily

end FurtherNotions.FlowSpace
