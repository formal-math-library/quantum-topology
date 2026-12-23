import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centred geodesic triangles are slim

In a connected graph, if every geodesic triangle has a vertex within distance `k` of each of its
three sides, then each side of a geodesic triangle lies in the `7k`-neighbourhood of the other
two.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

/-- Along a geodesic walk, the distance from the start to the `i`-th vertex is `i`. -/
theorem Walk.dist_getVert_of_length_eq_dist (g : G.Walk x y) (hg : g.length = G.dist x y)
    (hG : G.Connected) {i : ℕ} (hi : i ≤ g.length) :
    G.dist x (g.getVert i) = i ∧ G.dist (g.getVert i) y = g.length - i := by
  have h1 := dist_le (g.take i)
  have h2 := dist_le (g.drop i)
  have h3 : G.dist x y ≤ _ := hG.dist_triangle (v := g.getVert i)
  simp only [take_length, drop_length] at h1 h2
  omega

/-- Along a geodesic walk, the distance between two of its vertices is the difference of their
indices. -/
theorem Walk.dist_getVert_getVert_of_length_eq_dist (g : G.Walk x y)
    (hg : g.length = G.dist x y) (hG : G.Connected) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ g.length) :
    G.dist (g.getVert i) (g.getVert j) = j - i := by
  obtain ⟨hxi, -⟩ := g.dist_getVert_of_length_eq_dist hg hG (hij.trans hj)
  obtain ⟨hxj, -⟩ := g.dist_getVert_of_length_eq_dist hg hG hj
  have h1 : G.dist x (g.getVert j) ≤ _ := hG.dist_triangle (v := g.getVert i)
  have h2 := dist_le ((g.take j).drop i)
  simp only [drop_length, take_length, take_getVert, min_eq_right hij] at h2
  omega

/-- If geodesic triangles are `k`-centred, then two geodesics with a common start and ends at
distance at most `2k` stay close: each vertex of the first is within `7k` of the second. -/
theorem exists_dist_le_of_centred (hG : G.Connected) {k : ℕ}
    (hk : ∀ (x y z : V) (p : G.Walk x y) (q : G.Walk x z) (r : G.Walk y z),
      p.length = G.dist x y → q.length = G.dist x z → r.length = G.dist y z →
      ∃ c, (∃ u ∈ p.support, G.dist c u ≤ k) ∧ (∃ v ∈ q.support, G.dist c v ≤ k) ∧
        ∃ w ∈ r.support, G.dist c w ≤ k)
    {x u v : V} (p : G.Walk x u) (q : G.Walk x v) (hp : p.length = G.dist x u)
    (hq : q.length = G.dist x v) (huv : G.dist u v ≤ 2 * k) {t : ℕ} (ht : t ≤ p.length) :
    ∃ w ∈ q.support, G.dist (p.getVert t) w ≤ 7 * k := by
  obtain ⟨r, hr⟩ := hG.exists_walk_length_eq_dist (p.getVert t) v
  obtain ⟨hxt, htu⟩ := p.dist_getVert_of_length_eq_dist hp hG ht
  have hpt : (p.take t).length = G.dist x (p.getVert t) := by
    rw [Walk.take_length, hxt, min_eq_left ht]
  obtain ⟨c, ⟨a, ha, hca⟩, ⟨b, hb, hcb⟩, ⟨d, hd, hcd⟩⟩ := hk _ _ _ _ q r hpt hq hr
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hb
  obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hd
  refine ⟨_, Walk.getVert_mem_support _ j, ?_⟩
  obtain ⟨hxi, hit⟩ := (p.take t).dist_getVert_of_length_eq_dist hpt hG hi
  obtain ⟨hxj, hjv⟩ := q.dist_getVert_of_length_eq_dist hq hG hj
  obtain ⟨htl, hlv⟩ := r.dist_getVert_of_length_eq_dist hr hG hl
  simp only [Walk.take_length, min_eq_left ht] at hi hit
  have hAB : G.dist ((p.take t).getVert i) (q.getVert j) ≤ 2 * k := by
    linarith [hG.dist_triangle (u := (p.take t).getVert i) (v := c) (w := q.getVert j),
      G.dist_comm (u := (p.take t).getVert i) (v := c)]
  have hBD : G.dist (q.getVert j) (r.getVert l) ≤ 2 * k := by
    linarith [hG.dist_triangle (u := q.getVert j) (v := c) (w := r.getVert l),
      G.dist_comm (u := q.getVert j) (v := c)]
  have hAD : G.dist ((p.take t).getVert i) (r.getVert l) ≤ 2 * k := by
    linarith [hG.dist_triangle (u := (p.take t).getVert i) (v := c) (w := r.getVert l),
      G.dist_comm (u := (p.take t).getVert i) (v := c)]
  have h1 : G.dist x (q.getVert j) ≤ _ := hG.dist_triangle (v := (p.take t).getVert i)
  have h2 : G.dist x u ≤ _ := hG.dist_triangle (v := v)
  have h3 : G.dist (p.getVert t) v ≤ _ := hG.dist_triangle (v := u)
  have h4 : G.dist ((p.take t).getVert i) (p.getVert t) ≤ _ := hG.dist_triangle (v := r.getVert l)
  have h5 : G.dist (q.getVert j) v ≤ _ := hG.dist_triangle (v := r.getVert l)
  have h6 : G.dist (p.getVert t) (q.getVert j) ≤ _ := hG.dist_triangle (v := (p.take t).getVert i)
  rw [G.dist_comm (u := v) (v := u)] at h2
  rw [G.dist_comm (u := r.getVert l) (v := p.getVert t)] at h4
  rw [G.dist_comm (u := p.getVert t) (v := (p.take t).getVert i)] at h6
  omega

/-- If every geodesic triangle of a connected graph is `k`-centred, then every geodesic triangle
is `7k`-slim: each vertex of a side is within `7k` of one of the other two sides. -/
theorem exists_dist_le_union_of_centred (hG : G.Connected) {k : ℕ}
    (hk : ∀ (x y z : V) (p : G.Walk x y) (q : G.Walk x z) (r : G.Walk y z),
      p.length = G.dist x y → q.length = G.dist x z → r.length = G.dist y z →
      ∃ c, (∃ u ∈ p.support, G.dist c u ≤ k) ∧ (∃ v ∈ q.support, G.dist c v ≤ k) ∧
        ∃ w ∈ r.support, G.dist c w ≤ k)
    {x y z : V} (p : G.Walk x y) (q : G.Walk x z) (r : G.Walk y z)
    (hp : p.length = G.dist x y) (hq : q.length = G.dist x z) (hr : r.length = G.dist y z)
    {a : V} (ha : a ∈ p.support) :
    ∃ w, (w ∈ q.support ∨ w ∈ r.support) ∧ G.dist a w ≤ 7 * k := by
  obtain ⟨c, ⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩, ⟨w, hw, hcw⟩⟩ := hk x y z p q r hp hq hr
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hw
  obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp ha
  rcases le_total t i with hti | hit
  · have hpi : (p.take i).length = G.dist x (p.getVert i) := by
      rw [Walk.take_length, (p.dist_getVert_of_length_eq_dist hp hG hi).1, min_eq_left hi]
    have hqj : (q.take j).length = G.dist x (q.getVert j) := by
      rw [Walk.take_length, (q.dist_getVert_of_length_eq_dist hq hG hj).1, min_eq_left hj]
    have hd : G.dist (p.getVert i) (q.getVert j) ≤ 2 * k := by
      linarith [hG.dist_triangle (u := p.getVert i) (v := c) (w := q.getVert j),
        G.dist_comm (u := p.getVert i) (v := c)]
    obtain ⟨s, hs, hts⟩ := exists_dist_le_of_centred hG hk _ _ hpi hqj hd (t := t)
      (by rw [Walk.take_length]; omega)
    obtain ⟨n, rfl, -⟩ := Walk.mem_support_iff_exists_getVert.mp hs
    simp only [Walk.take_getVert, min_eq_right hti] at hts
    exact ⟨_, Or.inl (Walk.getVert_mem_support _ _), hts⟩
  · have hpi : (p.drop i).reverse.length = G.dist y (p.getVert i) := by
      rw [Walk.length_reverse, Walk.drop_length, dist_comm,
        (p.dist_getVert_of_length_eq_dist hp hG hi).2]
    have hrl : (r.take l).length = G.dist y (r.getVert l) := by
      rw [Walk.take_length, (r.dist_getVert_of_length_eq_dist hr hG hl).1, min_eq_left hl]
    have hd : G.dist (p.getVert i) (r.getVert l) ≤ 2 * k := by
      linarith [hG.dist_triangle (u := p.getVert i) (v := c) (w := r.getVert l),
        G.dist_comm (u := p.getVert i) (v := c)]
    obtain ⟨s, hs, hts⟩ := exists_dist_le_of_centred hG hk _ _ hpi hrl hd (t := p.length - t)
      (by rw [Walk.length_reverse, Walk.drop_length]; omega)
    obtain ⟨n, rfl, -⟩ := Walk.mem_support_iff_exists_getVert.mp hs
    rw [Walk.getVert_reverse, Walk.drop_getVert, Walk.drop_length,
      show i + (p.length - i - (p.length - t)) = t by omega, Walk.take_getVert] at hts
    exact ⟨_, Or.inr (Walk.getVert_mem_support _ _), hts⟩

end SimpleGraph
