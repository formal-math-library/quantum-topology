/-
Centred triangles in a graph give slim triangles in its realisation.
-/
import Canon.Combinatorics.SimpleGraph.Hyperbolic
import Canon.Lemmas.Geometry.Hyperbolic.Graph.Centred
import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphGeodesic

/-!
# Slim triangles in the realisation

* `SimpleGraph.MetricGraph.isSlimHyperbolic_of_isCentredHyperbolic`: the realisation of a graph
  with `k`-centred triangles is geodesic with `(19 ⌊k⌋ + 15)`-slim triangles.
-/

open Set
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a graph with `k`-centred triangles a vertex whose distances to the ends of a geodesic
exceed its length by at most six is within `4k + 3` of that geodesic. -/
theorem exists_dist_le_of_near_geodesic (hG : G.Connected) {k : ℕ}
    (hk : ∀ (x y z : V) (p : G.Walk x y) (q : G.Walk x z) (r : G.Walk y z),
      p.length = G.dist x y → q.length = G.dist x z → r.length = G.dist y z →
      ∃ c, (∃ u ∈ p.support, G.dist c u ≤ k) ∧ (∃ v ∈ q.support, G.dist c v ≤ k) ∧
        ∃ w ∈ r.support, G.dist c w ≤ k)
    {a b w : V} (g : G.Walk a b) (hg : g.length = G.dist a b)
    (h : G.dist a w + G.dist w b ≤ G.dist a b + 6) :
    ∃ i ≤ g.length, G.dist w (g.getVert i) ≤ 4 * k + 3 := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist a w
  obtain ⟨r, hr⟩ := hG.exists_walk_length_eq_dist b w
  obtain ⟨c, ⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩, ⟨v', hv', hcv'⟩⟩ := hk _ _ _ g q r hg hq hr
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hv'
  obtain ⟨haj, hjw⟩ := q.dist_getVert_of_length_eq_dist hq hG hj
  obtain ⟨hbl, hlw⟩ := r.dist_getVert_of_length_eq_dist hr hG hl
  refine ⟨i, hi, ?_⟩
  have h1 : G.dist a b ≤ G.dist a (q.getVert j) + G.dist (q.getVert j) b := hG.dist_triangle
  have h2 : G.dist (q.getVert j) b ≤ G.dist (q.getVert j) (r.getVert l) + G.dist (r.getVert l) b :=
    hG.dist_triangle
  have h3 : G.dist (q.getVert j) (r.getVert l) ≤ G.dist (q.getVert j) c + G.dist c (r.getVert l) :=
    hG.dist_triangle
  have h4 : G.dist w (g.getVert i) ≤ G.dist w c + G.dist c (g.getVert i) := hG.dist_triangle
  have h5 : G.dist w c ≤ G.dist w (q.getVert j) + G.dist (q.getVert j) c := hG.dist_triangle
  have h6 : G.dist w c ≤ G.dist w (r.getVert l) + G.dist (r.getVert l) c := hG.dist_triangle
  rw [G.dist_comm (u := q.getVert j) (v := c)] at h3 h5
  rw [G.dist_comm (u := r.getVert l) (v := c)] at h6
  rw [G.dist_comm (u := r.getVert l) (v := b)] at h2
  rw [G.dist_comm (u := w) (v := q.getVert j)] at h5
  rw [G.dist_comm (u := w) (v := r.getVert l)] at h6
  rw [G.dist_comm (u := w) (v := b)] at h
  omega

namespace MetricGraph

/-- Two vertices near two points are nearly as far apart as the points. -/
theorem abs_dist_sub_le (hG : G.Connected) {x y : MetricGraph G} {a b : V} {r : ℝ} (hr : 0 ≤ r)
    (hx : EDist.edist x (ofVertex a) ≤ 1) (hy : EDist.edist y (ofVertex b) ≤ 1)
    (hxy : EDist.edist x y = ENNReal.ofReal r) : |(G.dist a b : ℝ) - r| ≤ 2 := by
  have hab : EDist.edist (ofVertex a : MetricGraph G) (ofVertex b)
      = ENNReal.ofReal (G.dist a b : ℝ) := by
    rw [edist_ofVertex hG, ENNReal.ofReal_natCast]
  have hd : (0 : ℝ) ≤ G.dist a b := Nat.cast_nonneg _
  have h2 : ∀ {t : ℝ}, 0 ≤ t → 1 + ENNReal.ofReal t + 1 = ENNReal.ofReal (t + 2) := fun ht => by
    rw [ENNReal.ofReal_add ht zero_le_two, ENNReal.ofReal_ofNat, add_comm 1, add_assoc,
      one_add_one_eq_two]
  rw [abs_sub_le_iff]
  constructor
  · have := edist_triangle4 (ofVertex a : MetricGraph G) x y (ofVertex b)
    rw [hab, hxy, PseudoEMetricSpace.edist_comm (ofVertex a) x] at this
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1
      ((this.trans (add_le_add (add_le_add hx le_rfl) hy)).trans_eq (h2 hr))
    linarith
  · have := edist_triangle4 x (ofVertex a : MetricGraph G) (ofVertex b) y
    rw [hab, hxy, PseudoEMetricSpace.edist_comm (ofVertex b) y] at this
    have := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1
      ((this.trans (add_le_add (add_le_add hx le_rfl) hy)).trans_eq (h2 hd))
    linarith

/-- Along a geodesic of the realisation: a vertex near a point of it lies within `4k + 3` of a
geodesic walk between vertices near its ends, and its distance from the first of them is within
two of the parameter. -/
theorem exists_shadow (hG : G.Connected) {k : ℕ}
    (hk : ∀ (x y z : V) (p : G.Walk x y) (q : G.Walk x z) (r : G.Walk y z),
      p.length = G.dist x y → q.length = G.dist x z → r.length = G.dist y z →
      ∃ c, (∃ u ∈ p.support, G.dist c u ≤ k) ∧ (∃ v ∈ q.support, G.dist c v ≤ k) ∧
        ∃ w ∈ r.support, G.dist c w ≤ k)
    {x y : MetricGraph G} {γ : ℝ → MetricGraph G} {L : ℝ} (hγ : EMetric.IsGeodesic γ L x y)
    {a b w : V} (hx : EDist.edist x (ofVertex a) ≤ 1) (hy : EDist.edist y (ofVertex b) ≤ 1)
    (g : G.Walk a b) (hg : g.length = G.dist a b) {s : ℝ} (hs : s ∈ Icc 0 L)
    (hw : EDist.edist (γ s) (ofVertex w) ≤ 1) :
    |(g.length : ℝ) - L| ≤ 2 ∧ |(G.dist a w : ℝ) - s| ≤ 2 ∧
      ∃ i ≤ g.length, G.dist w (g.getVert i) ≤ 4 * k + 3 := by
  obtain ⟨hL, h0, hLy, hiso⟩ := hγ
  have d0 := hiso 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩
  have d1 := hiso 0 ⟨le_rfl, hL⟩ s hs
  have d2 := hiso s hs L ⟨hL, le_rfl⟩
  rw [h0, hLy, zero_sub, abs_neg, abs_of_nonneg hL] at d0
  rw [h0, zero_sub, abs_neg, abs_of_nonneg hs.1] at d1
  rw [hLy, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)] at d2
  have e0 := abs_dist_sub_le hG hL hx hy d0
  have e1 := abs_dist_sub_le hG hs.1 hx hw d1
  have e2 := abs_dist_sub_le hG (sub_nonneg.2 hs.2) hw hy d2
  refine ⟨by rwa [hg], e1, exists_dist_le_of_near_geodesic hG hk g hg ?_⟩
  rw [abs_le] at e0 e1 e2
  exact_mod_cast (by linarith : (G.dist a w : ℝ) + G.dist w b ≤ G.dist a b + 6)

/-- Each vertex of a geodesic walk is close to a geodesic of the realisation with nearby ends. -/
theorem exists_edist_le_of_mem_support (hG : G.Connected) {k : ℕ}
    (hk : ∀ (x y z : V) (p : G.Walk x y) (q : G.Walk x z) (r : G.Walk y z),
      p.length = G.dist x y → q.length = G.dist x z → r.length = G.dist y z →
      ∃ c, (∃ u ∈ p.support, G.dist c u ≤ k) ∧ (∃ v ∈ q.support, G.dist c v ≤ k) ∧
        ∃ w ∈ r.support, G.dist c w ≤ k)
    {x y : MetricGraph G} {γ : ℝ → MetricGraph G} {L : ℝ} (hγ : EMetric.IsGeodesic γ L x y)
    {a b u : V} (hx : EDist.edist x (ofVertex a) ≤ 1) (hy : EDist.edist y (ofVertex b) ≤ 1)
    (g : G.Walk a b) (hg : g.length = G.dist a b) (hu : u ∈ g.support) :
    ∃ q ∈ γ '' Icc 0 L, EDist.edist (ofVertex u) q ≤ ((8 * k + 11 : ℕ) : ℝ≥0∞) := by
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hu
  have hL : (0 : ℝ) ≤ L := hγ.1
  have hs : min (j : ℝ) L ∈ Icc 0 L := ⟨le_min (Nat.cast_nonneg _) hL, min_le_right _ _⟩
  obtain ⟨w, hw⟩ := exists_edist_ofVertex_le_one (γ (min (j : ℝ) L))
  obtain ⟨e0, e1, i, hi, hwi⟩ := exists_shadow hG hk hγ hx hy g hg hs hw
  refine ⟨_, mem_image_of_mem γ hs, ?_⟩
  obtain ⟨hai, -⟩ := g.dist_getVert_of_length_eq_dist hg hG hi
  have h1 : G.dist a w ≤ G.dist a (g.getVert i) + G.dist (g.getVert i) w := hG.dist_triangle
  have h2 : G.dist a (g.getVert i) ≤ G.dist a w + G.dist w (g.getVert i) := hG.dist_triangle
  have h3 : G.dist (g.getVert j) w ≤ G.dist (g.getVert j) (g.getVert i) + G.dist (g.getVert i) w :=
    hG.dist_triangle
  rw [G.dist_comm (u := g.getVert i) (v := w), hai] at h1
  rw [hai] at h2
  rw [G.dist_comm (u := g.getVert i) (v := w)] at h3
  rw [abs_le] at e0 e1
  have hj' : (j : ℝ) ≤ g.length := by exact_mod_cast hj
  have h4 : G.dist a w ≤ j + 4 ∧ j ≤ G.dist a w + 4 := by
    constructor
    · exact_mod_cast (by linarith [min_le_left (j : ℝ) L] : (G.dist a w : ℝ) ≤ j + 4)
    · rcases le_total (j : ℝ) L with h | h
      · rw [min_eq_left h] at e1
        exact_mod_cast (by linarith : (j : ℝ) ≤ G.dist a w + 4)
      · rw [min_eq_right h] at e1
        exact_mod_cast (by linarith : (j : ℝ) ≤ G.dist a w + 4)
  have h5 : G.dist (g.getVert j) (g.getVert i) ≤ 4 * k + 7 := by
    rcases le_total i j with hij | hij
    · rw [G.dist_comm, g.dist_getVert_getVert_of_length_eq_dist hg hG hij hj]
      omega
    · rw [g.dist_getVert_getVert_of_length_eq_dist hg hG hij hi]
      omega
  refine (PseudoEMetricSpace.edist_triangle _ (ofVertex w) _).trans ?_
  rw [edist_ofVertex hG, PseudoEMetricSpace.edist_comm (ofVertex w)]
  refine (add_le_add (Nat.cast_le.2 (by omega : G.dist (g.getVert j) w ≤ 8 * k + 10)) hw).trans ?_
  exact_mod_cast le_refl (8 * k + 11)

/-- A graph whose geodesic triangles are `k`-centred has a geodesic realisation with
`(19 ⌊k⌋ + 15)`-slim triangles. -/
theorem isSlimHyperbolic_of_isCentredHyperbolic {k : ℝ} (h : G.IsCentredHyperbolic k) :
    EMetric.IsSlimHyperbolic (MetricGraph G) ((19 * ⌊k⌋₊ + 15 : ℕ) : ℝ) := by
  obtain ⟨hG, hc⟩ := h
  have hk : ∀ (x y z : V) (p : G.Walk x y) (q : G.Walk x z) (r : G.Walk y z),
      p.length = G.dist x y → q.length = G.dist x z → r.length = G.dist y z →
      ∃ c, (∃ u ∈ p.support, G.dist c u ≤ ⌊k⌋₊) ∧ (∃ v ∈ q.support, G.dist c v ≤ ⌊k⌋₊) ∧
        ∃ w ∈ r.support, G.dist c w ≤ ⌊k⌋₊ := by
    intro x y z p q r hp hq hr
    obtain ⟨c, ⟨u, hu, hcu⟩, ⟨w, hw, hcw⟩, ⟨v, hv, hcv⟩⟩ := hc x y z p r q.reverse hp hr
      (by rw [Walk.length_reverse, hq, dist_comm])
    exact ⟨c, ⟨u, hu, Nat.le_floor hcu⟩,
      ⟨v, by simpa using hv, Nat.le_floor hcv⟩, ⟨w, hw, Nat.le_floor hcw⟩⟩
  refine ⟨exists_isGeodesic hG, fun x y z α β γ A B C hα hβ hγ s hs => ?_⟩
  obtain ⟨a, hxa⟩ := exists_edist_ofVertex_le_one x
  obtain ⟨b, hyb⟩ := exists_edist_ofVertex_le_one y
  obtain ⟨c, hzc⟩ := exists_edist_ofVertex_le_one z
  obtain ⟨w, hw⟩ := exists_edist_ofVertex_le_one (α s)
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist a c
  obtain ⟨r, hr⟩ := hG.exists_walk_length_eq_dist b c
  obtain ⟨-, -, i, hi, hwi⟩ := exists_shadow hG hk hα hxa hyb p hp hs hw
  obtain ⟨v, hv, hiv⟩ := exists_dist_le_union_of_centred hG hk p q r hp hq hr
    (p.getVert_mem_support i)
  obtain ⟨t, ht, hvt⟩ : ∃ t ∈ β '' Icc 0 B ∪ γ '' Icc 0 C,
      EDist.edist (ofVertex v) t ≤ ((8 * ⌊k⌋₊ + 11 : ℕ) : ℝ≥0∞) := by
    rcases hv with hv | hv
    · obtain ⟨t, ht, h⟩ := exists_edist_le_of_mem_support hG hk hγ hzc hxa q.reverse
        (by rw [Walk.length_reverse, hq, dist_comm]) (by simpa using hv)
      exact ⟨t, Or.inr ht, h⟩
    · obtain ⟨t, ht, h⟩ := exists_edist_le_of_mem_support hG hk hβ hyb hzc r hr hv
      exact ⟨t, Or.inl ht, h⟩
  refine ⟨t, ht, (edist_triangle4 (α s) (ofVertex w) (ofVertex v) t).trans ?_⟩
  have hwv : G.dist w v ≤ G.dist w (p.getVert i) + G.dist (p.getVert i) v := hG.dist_triangle
  rw [edist_ofVertex hG, ENNReal.ofReal_natCast]
  refine (add_le_add (add_le_add hw
    (Nat.cast_le.2 (by omega : G.dist w v ≤ 11 * ⌊k⌋₊ + 3))) hvt).trans (le_of_eq ?_)
  push_cast
  ring

end MetricGraph

end SimpleGraph
