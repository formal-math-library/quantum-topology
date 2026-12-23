/-
Segments, small balls and products of sets with the midpoint inequality.
-/
import Canon.Lemmas.Geometry.CATZero.Midpoint
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Segments in CAT(0) sets

A closed set with midpoints in a complete space has segments, obtained by halving, and a proper
space with approximate midpoints has midpoints. A set with the midpoint inequality keeps it when
cut by a closed ball about one of its points and under products with the `L²` distance.

## Main results

* `Metric.exists_isMidpoint_of_approx`: approximate midpoints give midpoints.
* `Metric.exists_segment`: midpoints give segments.
* `Metric.hasGeodesics_of_approx`: approximate midpoints in a proper space give geodesics.
* `Metric.exists_uniform_isCATZeroSet`: balls of one radius along a compact set.
* `Metric.IsCATZeroSet.of_sq_dist_eq`: products.
-/

open Set Filter
open scoped Topology

namespace Metric

section Pseudo

variable {X : Type*} [PseudoMetricSpace X] {s : Set X}

/-- Where distances are proportional to the differences of the times, the middle time gives a
midpoint. -/
theorem isMidpoint_of_dist_eq {c : ℝ → X} {v a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, dist (c u) (c w) = v * |u - w|) :
    IsMidpoint (c ((a + b) / 2)) (c a) (c b) := by
  have hm : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  constructor
  · rw [h a ha _ hm, h a ha b hb, show a - (a + b) / 2 = (a - b) / 2 by ring, abs_div, abs_two]
    ring
  · rw [h _ hm b hb, h a ha b hb, show (a + b) / 2 - b = (a - b) / 2 by ring, abs_div, abs_two]
    ring

/-- A closed ball about a point of the set cuts out a set with the midpoint inequality. -/
theorem IsCATZeroSet.inter_closedBall (hs : IsCATZeroSet s) {x : X} (hx : x ∈ s) (r : ℝ) :
    IsCATZeroSet (s ∩ closedBall x r) where
  exists_midpoint y hy z hz := by
    obtain ⟨m, hm, hmid⟩ := hs.exists_midpoint y hy.1 z hz.1
    refine ⟨m, ⟨hm, mem_closedBall'.2 ?_⟩, hmid⟩
    have h1 := mem_closedBall'.1 hy.2
    have hr : 0 ≤ r := dist_nonneg.trans h1
    refine le_of_pow_le_pow_left₀ two_ne_zero hr ?_
    linarith [hs.sq_dist_le x hx y hy.1 z hz.1 m hm hmid, pow_le_pow_left₀ dist_nonneg h1 2,
      pow_le_pow_left₀ dist_nonneg (mem_closedBall'.1 hz.2) 2, sq_nonneg (dist y z)]
  sq_dist_le a ha y hy z hz m hm := hs.sq_dist_le a ha.1 y hy.1 z hz.1 m hm.1

/-- A smaller closed ball with the same centre keeps the midpoint inequality. -/
theorem IsCATZeroSet.closedBall_mono {x : X} {r r' : ℝ} (hs : IsCATZeroSet (closedBall x r))
    (hr' : 0 ≤ r') (h : r' ≤ r) : IsCATZeroSet (closedBall x r') := by
  have := hs.inter_closedBall (mem_closedBall_self (hr'.trans h)) r'
  rwa [inter_eq_right.2 (closedBall_subset_closedBall h)] at this

/-- About the points of a compact set the closed balls of one radius have the midpoint
inequality. -/
theorem exists_uniform_isCATZeroSet {K : Set X} (h : ∀ x ∈ K, ∃ r > 0, IsCATZeroSet (ball x r))
    (hK : IsCompact K) : ∃ ρ > 0, ∀ x ∈ K, IsCATZeroSet (closedBall x ρ) := by
  choose r hr0 hr using h
  obtain ⟨δ, hδ, hsub⟩ := lebesgue_number_lemma_of_metric hK
    (fun y : K => isOpen_ball (x := (y : X)) (ε := r y y.2)) fun y hy =>
      mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr0 y hy)⟩
  refine ⟨δ / 2, half_pos hδ, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hsub x hx
  have hxy : closedBall x (δ / 2) ⊆ ball (y : X) (r y y.2) :=
    (closedBall_subset_ball (half_lt_self hδ)).trans hy
  have := (hr y y.2).inter_closedBall (hy (mem_ball_self hδ)) (δ / 2)
  rwa [inter_eq_right.2 hxy] at this

variable {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z] {t : Set Y} {u : Set Z}

/-- A set carried onto a product of two sets with the midpoint inequality, the squares of the
distances adding up, has the midpoint inequality. -/
theorem IsCATZeroSet.of_sq_dist_eq (hs : IsCATZeroSet s) (ht : IsCATZeroSet t) {f : Z → X}
    {g : Z → Y}
    (hdist : ∀ p ∈ u, ∀ q ∈ u, dist p q ^ 2 = dist (f p) (f q) ^ 2 + dist (g p) (g q) ^ 2)
    (hmaps : ∀ p ∈ u, f p ∈ s ∧ g p ∈ t)
    (hsurj : ∀ a ∈ s, ∀ b ∈ t, ∃ p ∈ u, f p = a ∧ g p = b) : IsCATZeroSet u where
  exists_midpoint y hy z hz := by
    obtain ⟨m₁, hm₁, h₁, h₁'⟩ := hs.exists_midpoint _ (hmaps y hy).1 _ (hmaps z hz).1
    obtain ⟨m₂, hm₂, h₂, h₂'⟩ := ht.exists_midpoint _ (hmaps y hy).2 _ (hmaps z hz).2
    obtain ⟨o, ho, rfl, rfl⟩ := hsurj m₁ hm₁ m₂ hm₂
    refine ⟨o, ho, ?_, ?_⟩ <;>
      refine (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg zero_le_two)).1 ?_
    · rw [hdist y hy o ho, h₁, h₂, div_pow, div_pow, div_pow, hdist y hy z hz]
      ring
    · rw [hdist o ho z hz, h₁', h₂', div_pow, div_pow, div_pow, hdist y hy z hz]
      ring
  sq_dist_le x hx y hy z hz m hm hmid := by
    have e := hdist y hy z hz
    have e₁ := hdist y hy m hm
    have e₂ := hdist m hm z hz
    rw [hmid.1, div_pow, e] at e₁
    rw [hmid.2, div_pow, e] at e₂
    have ta := pow_le_pow_left₀ dist_nonneg (dist_triangle (f y) (f m) (f z)) 2
    have tb := pow_le_pow_left₀ dist_nonneg (dist_triangle (g y) (g m) (g z)) 2
    -- the midpoint is one in each factor
    have za : dist (f y) (f m) = dist (f m) (f z) := by
      nlinarith [sq_nonneg (dist (f y) (f m) - dist (f m) (f z)),
        sq_nonneg (dist (g y) (g m) - dist (g m) (g z))]
    have zb : dist (g y) (g m) = dist (g m) (g z) := by
      nlinarith [sq_nonneg (dist (f y) (f m) - dist (f m) (f z)),
        sq_nonneg (dist (g y) (g m) - dist (g m) (g z))]
    have ma : dist (f m) (f z) = dist (f y) (f z) / 2 := by
      refine (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg zero_le_two)).1 ?_
      rw [za] at ta e₁
      rw [zb] at tb e₁
      nlinarith
    have mb : dist (g m) (g z) = dist (g y) (g z) / 2 := by
      refine (sq_eq_sq₀ dist_nonneg (div_nonneg dist_nonneg zero_le_two)).1 ?_
      rw [za] at ta e₁
      rw [zb] at tb e₁
      nlinarith
    have ha := hs.sq_dist_le _ (hmaps x hx).1 _ (hmaps y hy).1 _ (hmaps z hz).1 _ (hmaps m hm).1
      ⟨za.trans ma, ma⟩
    have hb := ht.sq_dist_le _ (hmaps x hx).2 _ (hmaps y hy).2 _ (hmaps z hz).2 _ (hmaps m hm).2
      ⟨zb.trans mb, mb⟩
    rw [hdist x hx m hm, hdist x hx y hy, hdist x hx z hz, e]
    linarith

end Pseudo

variable {X : Type*} [PseudoMetricSpace X] {s : Set X}

/-- In a proper space approximate midpoints give midpoints. -/
theorem exists_isMidpoint_of_approx [ProperSpace X]
    (h : ∀ y z : X, ∀ ε > 0, ∃ m, dist y m ≤ dist y z / 2 + ε ∧ dist m z ≤ dist y z / 2 + ε)
    (y z : X) : ∃ m, IsMidpoint m y z := by
  obtain ⟨m₀, hm₀, -⟩ := h y z 1 one_pos
  obtain ⟨m, -, hmin⟩ := (isCompact_closedBall y (dist y z / 2 + 1)).exists_isMinOn
    ⟨m₀, mem_closedBall'.2 hm₀⟩
    ((continuous_const.dist continuous_id).max (continuous_id.dist continuous_const)).continuousOn
      (f := fun m => max (dist y m) (dist m z))
  have key : ∀ ε > 0, max (dist y m) (dist m z) ≤ dist y z / 2 + ε := fun ε hε => by
    obtain ⟨o, ho, ho'⟩ := h y z (min ε 1) (lt_min hε one_pos)
    have hle := min_le_left ε 1
    have := min_le_right ε 1
    have hmo : max (dist y m) (dist m z) ≤ max (dist y o) (dist o z) :=
      hmin (mem_closedBall'.2 (show dist y o ≤ dist y z / 2 + 1 by linarith))
    exact hmo.trans (max_le (by linarith) (by linarith))
  have hmax := le_of_forall_pos_le_add key
  have h1 : dist y m ≤ dist y z / 2 := (le_max_left _ _).trans hmax
  have h2 : dist m z ≤ dist y z / 2 := (le_max_right _ _).trans hmax
  have h3 := dist_triangle y m z
  exact ⟨m, le_antisymm h1 (by linarith), le_antisymm h2 (by linarith)⟩

/-- **A closed set with midpoints in a complete space has segments.** -/
theorem exists_segment [CompleteSpace X] (hc : IsClosed s)
    (hmid : ∀ y ∈ s, ∀ z ∈ s, ∃ m ∈ s, IsMidpoint m y z) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ c : ℝ → X, c 0 = x ∧ c 1 = y ∧ (∀ t ∈ Icc (0 : ℝ) 1, c t ∈ s) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, dist (c a) (c b) = dist x y * |a - b| := by
  choose M hMs hM using fun a b : s => hmid a a.2 b b.2
  let P : ℕ → ℕ → s := fun n => Nat.rec (motive := fun _ => ℕ → s)
    (fun k => if k = 0 then ⟨x, hx⟩ else ⟨y, hy⟩)
    (fun _ p k => if Even k then p (k / 2) else ⟨M (p (k / 2)) (p (k / 2 + 1)), hMs _ _⟩) n
  set D := dist x y with hD
  have hstep : ∀ n k, dist (P n k) (P n (k + 1)) ≤ D / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro k
      rcases k with _ | k <;> simp [P, hD, Subtype.dist_eq, dist_nonneg]
    | succ n ih =>
      intro k
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have e1 : (j + j) / 2 = j := by omega
        have e2 : (j + j + 1) / 2 = j := by omega
        have o : ¬ Even (j + j + 1) := by simp [parity_simps]
        have o' : Even (j + j) := ⟨j, rfl⟩
        simp only [P, Subtype.dist_eq, e1, e2, o, o', if_true, if_false]
        rw [(hM (P n j) (P n (j + 1))).1, pow_succ, ← div_div]
        exact div_le_div_of_nonneg_right (ih j) zero_le_two
      · have e1 : (2 * j + 1) / 2 = j := by omega
        have e2 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
        have o : ¬ Even (2 * j + 1) := by simp [parity_simps]
        have o' : Even (2 * j + 1 + 1) := by simp [parity_simps]
        simp only [P, Subtype.dist_eq, e1, e2, o, o', if_true, if_false]
        rw [(hM (P n j) (P n (j + 1))).2, pow_succ, ← div_div]
        exact div_le_div_of_nonneg_right (ih j) zero_le_two
  have hnext : ∀ n k, dist (P n (k / 2)) (P (n + 1) k) ≤ D / 2 ^ (n + 1) := fun n k => by
    rcases Nat.even_or_odd k with he | ho
    · have : P (n + 1) k = P n (k / 2) := if_pos he
      rw [this, dist_self]
      exact div_nonneg dist_nonneg (by positivity)
    · have hno : ¬ Even k := Nat.not_even_iff_odd.2 ho
      have hk : 2 * (k / 2) + 1 = k := by rcases ho with ⟨j, rfl⟩; omega
      have h := hstep (n + 1) (2 * (k / 2))
      have e : (2 * (k / 2)) / 2 = k / 2 := by omega
      rwa [hk, show P (n + 1) (2 * (k / 2)) = P n (k / 2) from
        (if_pos (even_two_mul _)).trans (congrArg (P n) e)] at h
  let γ : ℕ → ℝ → X := fun n t => Subtype.val (P n ⌊t * 2 ^ n⌋₊)
  have hγ : ∀ t n, dist (γ n t) (γ (n + 1) t) ≤ D / 2 * (1 / 2) ^ n := fun t n => by
    have e : ⌊t * 2 ^ (n + 1)⌋₊ / 2 = ⌊t * 2 ^ n⌋₊ := by
      rw [← Nat.floor_div_ofNat, pow_succ]
      congr 1
      ring
    have h := hnext n ⌊t * 2 ^ (n + 1)⌋₊
    rw [e] at h
    refine h.trans_eq ?_
    rw [pow_succ, div_pow, one_pow]
    field_simp
  choose c hlim using fun t => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) (D / 2) (by norm_num) (hγ t))
  have hends : ∀ n, Subtype.val (P n 0) = x ∧ Subtype.val (P n (2 ^ n)) = y := fun n => by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      constructor
      · simpa [P] using ih.1
      · have e : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; omega
        have he : Even (2 ^ (n + 1)) := by simp [parity_simps]
        simpa [P, e, he] using ih.2
  have h0 : dist (c 0) x = 0 := tendsto_nhds_unique ((hlim 0).dist tendsto_const_nhds)
    (tendsto_const_nhds.congr fun n => by simp [γ, (hends n).1])
  have h1 : dist (c 1) y = 0 := tendsto_nhds_unique ((hlim 1).dist tendsto_const_nhds)
    (tendsto_const_nhds.congr fun n => by
      simp only [γ, one_mul]
      rw [show ((2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) by norm_num, Nat.floor_natCast, (hends n).2,
        dist_self])
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b → dist (c a) (c b) ≤ D * (b - a) := fun a b ha hab => by
    have hz : Tendsto (fun n => D * (b - a) + D * (1 / 2) ^ n) atTop (𝓝 (D * (b - a))) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul D).const_add (D * (b - a))
    refine le_of_tendsto_of_tendsto' ((hlim a).dist (hlim b)) hz fun n => ?_
    have hij : ⌊a * 2 ^ n⌋₊ ≤ ⌊b * 2 ^ n⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right hab (by positivity))
    have hsum := dist_le_Ico_sum_dist (fun k => Subtype.val (P n k)) hij
    refine hsum.trans ((Finset.sum_le_card_nsmul _ _ (D / 2 ^ n) fun k _ => hstep n k).trans ?_)
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij]
    have hb : (⌊b * 2 ^ n⌋₊ : ℝ) ≤ b * 2 ^ n :=
      Nat.floor_le (mul_nonneg (ha.trans hab) (by positivity))
    have ha' : a * 2 ^ n < ⌊a * 2 ^ n⌋₊ + 1 := Nat.lt_floor_add_one _
    refine (mul_le_mul_of_nonneg_right (show _ ≤ (b - a) * 2 ^ n + 1 by linarith)
      (div_nonneg dist_nonneg (by positivity))).trans_eq ?_
    rw [div_pow, one_pow, hD]
    field_simp
  have heq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → dist (c a) (c b) = D * (b - a) :=
    fun a b ha hab hb => le_antisymm (hle a b ha hab) (by
      have t1 := dist_triangle x (c a) y
      have t2 := dist_triangle (c a) (c b) y
      have u1 := hle 0 a le_rfl ha
      have u2 := hle b 1 (ha.trans hab) hb
      have v1 := dist_triangle x (c 0) (c a)
      have v2 := dist_triangle (c b) (c 1) y
      rw [dist_comm x (c 0)] at v1
      rw [sub_zero] at u1
      linarith)
  let d : ℝ → X := fun t => if t = 0 then x else if t = 1 then y else c t
  have hd : ∀ t, dist (d t) (c t) = 0 := fun t => by
    simp only [d]
    split_ifs with e e'
    · rw [e, dist_comm, h0]
    · rw [e', dist_comm, h1]
    · exact dist_self _
  refine ⟨d, if_pos rfl, by simp [d], fun t _ => ?_, fun a ha b hb => ?_⟩
  · simp only [d]
    split_ifs
    · exact hx
    · exact hy
    · exact hc.mem_of_tendsto (hlim t) (.of_forall fun n => Subtype.coe_prop _)
  rw [le_antisymm (a := dist (d a) (d b)) (b := dist (c a) (c b))
    (by linarith [dist_triangle4 (d a) (c a) (c b) (d b), hd a, hd b, dist_comm (d b) (c b)])
    (by linarith [dist_triangle4 (c a) (d a) (d b) (c b), hd a, hd b, dist_comm (d a) (c a)])]
  rcases le_total a b with hab | hab
  · rw [heq a b ha.1 hab hb.2, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hab)]
  · rw [dist_comm, heq b a hb.1 hab ha.2, abs_of_nonneg (sub_nonneg.2 hab)]

/-- A complete space with midpoints has geodesics. -/
theorem hasGeodesics_of_isMidpoint [CompleteSpace X]
    (h : ∀ y z : X, ∃ m, IsMidpoint m y z) : HasGeodesics X := fun x y => by
  obtain ⟨c, h0, h1, -, hc⟩ := exists_segment (s := univ) isClosed_univ
    (fun y _ z _ => (h y z).imp fun _ hm => ⟨trivial, hm⟩) (mem_univ x) (mem_univ y)
  exact ⟨c, h0, h1, hc⟩

/-- A proper space with approximate midpoints has geodesics. -/
theorem hasGeodesics_of_approx [ProperSpace X]
    (h : ∀ y z : X, ∀ ε > 0, ∃ m, dist y m ≤ dist y z / 2 + ε ∧ dist m z ≤ dist y z / 2 + ε) :
    HasGeodesics X :=
  hasGeodesics_of_isMidpoint (exists_isMidpoint_of_approx h)

end Metric
