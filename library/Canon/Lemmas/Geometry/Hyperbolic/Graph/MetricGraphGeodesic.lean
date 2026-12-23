/-
Geodesics in the metric realisation of a connected graph.
-/
import Canon.Combinatorics.SimpleGraph.MetricGraph
import Canon.Geometry.Metric.SlimTriangles
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith

/-!
# The realisation of a connected graph is geodesic

A broken line between two points is at least as long as a standard route: a piece of the edge of
the first point, a shortest edge-path and a piece of the edge of the last point.  As there are
only four standard routes through given edges, one of them is a geodesic.

* `SimpleGraph.MetricGraph.exists_isGeodesic`: geodesics exist.
* `SimpleGraph.MetricGraph.edist_ofVertex`: between vertices the metric is the graph distance.
-/

open Set
open scoped ENNReal

namespace SimpleGraph.MetricGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Real-valued half-sum of coordinate differences. -/
noncomputable def edgeGap (p q : MetricGraph G) : ℝ :=
  ((p.1 - q.1).sum fun _ r => |r|) / 2

/-- The gap of coordinates is nonnegative. -/
theorem edgeGap_nonneg (p q : MetricGraph G) : 0 ≤ edgeGap p q :=
  div_nonneg (sum_abs_nonneg _) zero_le_two

/-- The gap vanishes on the diagonal. -/
theorem edgeGap_self (p : MetricGraph G) : edgeGap p p = 0 := by
  simp [edgeGap]

/-- The gap is symmetric. -/
theorem edgeGap_comm (p q : MetricGraph G) : edgeGap p q = edgeGap q p :=
  (ENNReal.ofReal_eq_ofReal_iff (edgeGap_nonneg _ _) (edgeGap_nonneg _ _)).1
    (halfTotal_comm p q)

/-- The gap satisfies the triangle inequality. -/
theorem edgeGap_triangle (p q r : MetricGraph G) :
    edgeGap p r ≤ edgeGap p q + edgeGap q r := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (edgeGap_nonneg _ _) (edgeGap_nonneg _ _)),
    ENNReal.ofReal_add (edgeGap_nonneg _ _) (edgeGap_nonneg _ _)]
  exact halfTotal_triangle p q r

/-- A closed edge does not depend on the order of its ends. -/
theorem closedEdge_comm (u v : V) : closedEdge u v = closedEdge v u := by
  ext p
  constructor <;> rintro ⟨t, ⟨h0, h1⟩, rfl⟩ <;>
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, by simp [add_comm]⟩

/-- The first end of an edge lies on it. -/
theorem left_mem_closedEdge (u v : V) : Finsupp.single u (1 : ℝ) ∈ closedEdge u v :=
  ⟨0, by simp, by simp⟩

/-- The second end of an edge lies on it. -/
theorem right_mem_closedEdge (u v : V) : Finsupp.single v (1 : ℝ) ∈ closedEdge u v :=
  ⟨1, by simp, by simp⟩

/-- The only vertices on an edge are its ends. -/
theorem eq_or_eq_of_single_mem_closedEdge {u v w : V}
    (h : Finsupp.single w (1 : ℝ) ∈ closedEdge u v) : w = u ∨ w = v := by
  classical
  obtain ⟨t, -, ht⟩ := h
  by_contra! hc
  simpa [Finsupp.single_eq_of_ne hc.1, Finsupp.single_eq_of_ne hc.2] using
    DFunLike.congr_fun ht w

/-- A point of an edge that is not a vertex lies on no other edge. -/
theorem closedEdge_eq_of_mem {u v u' v' : V} {p : V →₀ ℝ} (h : p ∈ closedEdge u v)
    (h' : p ∈ closedEdge u' v') (hp : ∀ w, p ≠ Finsupp.single w 1) :
    closedEdge u' v' = closedEdge u v := by
  classical
  obtain ⟨t, -, rfl⟩ := h
  obtain ⟨t', -, ht'⟩ := h'
  have huv : u ≠ v := by
    rintro rfl
    exact hp u (by simp)
  have ht0 : t ≠ 0 := fun e => hp u (by simp [e])
  have ht1 : t ≠ 1 := fun e => hp v (by simp [e])
  have hu : u = u' ∨ u = v' := by
    by_contra! hc
    refine ht1 (sub_eq_zero.1 ?_).symm
    simpa [Finsupp.single_eq_of_ne hc.1, Finsupp.single_eq_of_ne hc.2,
      Finsupp.single_eq_of_ne huv] using (DFunLike.congr_fun ht' u).symm
  have hv : v = u' ∨ v = v' := by
    by_contra! hc
    refine ht0 ?_
    simpa [Finsupp.single_eq_of_ne hc.1, Finsupp.single_eq_of_ne hc.2,
      Finsupp.single_eq_of_ne huv.symm] using (DFunLike.congr_fun ht' v).symm
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  all_goals first
    | rfl
    | exact closedEdge_comm _ _
    | exact absurd rfl huv

/-- Points in a common edge whose first point is not a vertex share that point's edge. -/
theorem inCommonEdge_trans {p r q : V →₀ ℝ} (h : G.InCommonEdge p r) (h' : G.InCommonEdge r q)
    (hr : ∀ w, r ≠ Finsupp.single w 1) : G.InCommonEdge p q := by
  obtain ⟨u, v, huv, hp, hr₁⟩ := h
  obtain ⟨u', v', -, hr₂, hq⟩ := h'
  exact ⟨u, v, huv, hp, closedEdge_eq_of_mem hr₁ hr₂ hr ▸ hq⟩

/-- Being in a common edge is symmetric. -/
theorem inCommonEdge_symm {p q : V →₀ ℝ} (h : G.InCommonEdge p q) : G.InCommonEdge q p := by
  obtain ⟨u, v, huv, hp, hq⟩ := h
  exact ⟨u, v, huv, hq, hp⟩

/-- The ends of an edge are in a common edge with each of its points. -/
theorem inCommonEdge_end {p : MetricGraph G} {u v a : V} (huv : u = v ∨ G.Adj u v)
    (hp : p.1 ∈ closedEdge u v) (ha : a = u ∨ a = v) :
    G.InCommonEdge p.1 (Finsupp.single a 1) := by
  refine ⟨u, v, huv, hp, ?_⟩
  rcases ha with rfl | rfl
  exacts [left_mem_closedEdge _ _, right_mem_closedEdge _ _]

/-- On an edge with distinct ends the gap is the difference of the parameters. -/
theorem edgeGap_eq_abs {p q : MetricGraph G} {u v : V} (hne : u ≠ v) {s t : ℝ}
    (hp : Finsupp.single u (1 - s) + Finsupp.single v s = p.1)
    (hq : Finsupp.single u (1 - t) + Finsupp.single v t = q.1) : edgeGap p q = |s - t| := by
  classical
  rw [edgeGap, Finsupp.sum_of_support_subset _ (s := {u, v}) ?_ _ (by simp), Finset.sum_pair hne]
  · simp [← hp, ← hq, Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm,
      abs_sub_comm t]
  · intro x hx
    by_contra hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact Finsupp.mem_support_iff.1 hx
      (by simp [← hp, ← hq, Finsupp.single_eq_of_ne hc.1, Finsupp.single_eq_of_ne hc.2])

/-- The gap between two distinct vertices is one. -/
theorem edgeGap_ofVertex {a b : V} (h : a ≠ b) :
    edgeGap (ofVertex a : MetricGraph G) (ofVertex b) = 1 :=
  (edgeGap_eq_abs h (s := 0) (t := 1) (by simp [ofVertex]) (by simp [ofVertex])).trans (by simp)

/-- Two vertices in a common edge are equal or adjacent, so their graph distance is at most
their gap. -/
theorem dist_le_edgeGap {a b : V}
    (h : G.InCommonEdge (Finsupp.single a 1) (Finsupp.single b 1)) :
    (G.dist a b : ℝ) ≤ edgeGap (ofVertex a : MetricGraph G) (ofVertex b) := by
  rcases eq_or_ne a b with rfl | hab
  · simp [edgeGap_self]
  obtain ⟨u, v, huv, ha, hb⟩ := h
  have hadj : G.Adj a b := by
    rcases eq_or_eq_of_single_mem_closedEdge ha with rfl | rfl <;>
      rcases eq_or_eq_of_single_mem_closedEdge hb with rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact huv.resolve_left hab
      | exact (huv.resolve_left hab.symm).symm
  simp [edgeGap_ofVertex hab, dist_eq_one_iff_adj.2 hadj]

/-- The length of a broken line is the sum of its gaps. -/
theorem brokenLength_eq (n : ℕ) (x : ℕ → MetricGraph G) :
    brokenLength n x = ENNReal.ofReal (∑ i ∈ Finset.range n, edgeGap (x i) (x (i + 1))) :=
  (ENNReal.ofReal_sum_of_nonneg fun _ _ => edgeGap_nonneg _ _).symm

/-- A broken line is at least as long as a standard route between its ends. -/
theorem exists_route_le (hG : G.Connected) {p : MetricGraph G} (x : ℕ → MetricGraph G)
    (h0 : x 0 = p) : ∀ n : ℕ, (∀ i < n, G.InCommonEdge (x i).1 (x (i + 1)).1) →
      (G.InCommonEdge p.1 (x n).1 ∧
          edgeGap p (x n) ≤ ∑ i ∈ Finset.range n, edgeGap (x i) (x (i + 1))) ∨
        ∃ a b : V, G.InCommonEdge p.1 (Finsupp.single a 1) ∧
          G.InCommonEdge (Finsupp.single b 1) (x n).1 ∧
          edgeGap p (ofVertex a) + G.dist a b + edgeGap (ofVertex b) (x n) ≤
            ∑ i ∈ Finset.range n, edgeGap (x i) (x (i + 1))
  | 0, _ => Or.inl ⟨h0.symm ▸ p.2, by simp [h0, edgeGap_self]⟩
  | n + 1, hs => by
    have hn := hs n (Nat.lt_succ_self n)
    have htri := edgeGap_triangle p (x n) (x (n + 1))
    rw [Finset.sum_range_succ]
    rcases exists_route_le hG x h0 n (fun i hi => hs i (hi.trans (Nat.lt_succ_self n))) with
      ⟨hc, hle⟩ | ⟨a, b, ha, hb, hle⟩
    · by_cases hpx : G.InCommonEdge p.1 (x (n + 1)).1
      · exact Or.inl ⟨hpx, by linarith⟩
      obtain ⟨c, hxc⟩ : ∃ c, (x n).1 = Finsupp.single c 1 := by
        by_contra! hc'
        exact hpx (inCommonEdge_trans hc hn hc')
      have e : x n = ofVertex c := Subtype.ext hxc
      refine Or.inr ⟨c, c, hxc ▸ hc, hxc ▸ hn, ?_⟩
      rw [dist_self, Nat.cast_zero, add_zero, ← e]
      linarith
    · by_cases hv : ∃ c, (x n).1 = Finsupp.single c 1
      · obtain ⟨c, hxc⟩ := hv
        have e : x n = ofVertex c := Subtype.ext hxc
        have hbc := dist_le_edgeGap (hxc ▸ hb : G.InCommonEdge (Finsupp.single b 1) (Finsupp.single c 1))
        rw [← e] at hbc
        have htd : (G.dist a c : ℝ) ≤ G.dist a b + G.dist b c := by
          exact_mod_cast hG.dist_triangle
        refine Or.inr ⟨a, c, ha, hxc ▸ hn, ?_⟩
        rw [← e]
        linarith
      · refine Or.inr ⟨a, b, ha, inCommonEdge_trans hb hn (not_exists.1 hv), ?_⟩
        have := edgeGap_triangle (ofVertex b) (x n) (x (n + 1))
        linarith

/-- A vertex in a common edge with a point can be traded for an end of a given edge of that
point without lengthening a route. -/
theorem exists_end_route_le (hG : G.Connected) {p : MetricGraph G} {u v a : V} (b : V)
    (hp : p.1 ∈ closedEdge u v) (ha : G.InCommonEdge p.1 (Finsupp.single a 1)) :
    ∃ a₀, (a₀ = u ∨ a₀ = v) ∧
      edgeGap p (ofVertex a₀) + G.dist a₀ b ≤ edgeGap p (ofVertex a) + G.dist a b := by
  by_cases hc : a = u ∨ a = v
  · exact ⟨a, hc, le_rfl⟩
  obtain ⟨c, hpc⟩ : ∃ c, p.1 = Finsupp.single c 1 := by
    by_contra! hv
    obtain ⟨u', v', -, hp', ha'⟩ := ha
    exact hc (eq_or_eq_of_single_mem_closedEdge (closedEdge_eq_of_mem hp hp' hv ▸ ha'))
  have e : p = ofVertex c := Subtype.ext hpc
  refine ⟨c, eq_or_eq_of_single_mem_closedEdge (hpc ▸ hp), ?_⟩
  have h1 := dist_le_edgeGap (hpc ▸ ha : G.InCommonEdge (Finsupp.single c 1) (Finsupp.single a 1))
  have h2 : (G.dist c b : ℝ) ≤ G.dist c a + G.dist a b := by exact_mod_cast hG.dist_triangle
  rw [e, edgeGap_self]
  linarith

/-- Points `p`, `q` are joined by a path of length `L` that does not increase distances. -/
def JoinedBy (p q : MetricGraph G) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ γ : ℝ → MetricGraph G, γ 0 = p ∧ γ L = q ∧
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, EDist.edist (γ s) (γ t) ≤ ENNReal.ofReal |s - t|

/-- Every point is joined to itself by a constant path. -/
theorem JoinedBy.refl (p : MetricGraph G) : JoinedBy p p 0 :=
  ⟨le_rfl, fun _ => p, rfl, rfl, fun _ _ _ _ => by simp⟩

/-- Joining paths concatenate. -/
theorem JoinedBy.trans {p q r : MetricGraph G} {L M : ℝ} (h : JoinedBy p q L)
    (h' : JoinedBy q r M) : JoinedBy p r (L + M) := by
  obtain ⟨hL, α, hα0, hαL, hα⟩ := h
  obtain ⟨hM, β, hβ0, hβM, hβ⟩ := h'
  refine ⟨add_nonneg hL hM, fun t => if t ≤ L then α t else β (t - L), by simp [hL, hα0], ?_, ?_⟩
  · rcases hM.eq_or_lt with e | e
    · simp [← e, hαL, ← hβM, hβ0]
    · simp [e, hβM]
  · have key : ∀ s ∈ Icc 0 (L + M), ∀ t ∈ Icc 0 (L + M), s ≤ L → L < t →
        EDist.edist (α s) (β (t - L)) ≤ ENNReal.ofReal |s - t| := by
      intro s hs t ht hsL htL
      refine (PseudoEMetricSpace.edist_triangle _ q _).trans ?_
      have h1 := hα s ⟨hs.1, hsL⟩ L ⟨hL, le_rfl⟩
      have h2 := hβ 0 ⟨le_rfl, hM⟩ (t - L) ⟨by linarith, by linarith [ht.2]⟩
      rw [hαL] at h1
      rw [hβ0] at h2
      refine (add_le_add h1 h2).trans ?_
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    intro s hs t ht
    dsimp only
    split_ifs with h1 h2 h2
    · exact hα s ⟨hs.1, h1⟩ t ⟨ht.1, h2⟩
    · exact key s hs t ht h1 (not_le.1 h2)
    · rw [PseudoEMetricSpace.edist_comm, abs_sub_comm]
      exact key t ht s hs h2 (not_le.1 h1)
    · refine (hβ _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩).trans ?_
      simp

/-- Points of one closed edge are joined by a path as long as their gap. -/
theorem joinedBy_of_inCommonEdge {p q : MetricGraph G} (h : G.InCommonEdge p.1 q.1) :
    JoinedBy p q (edgeGap p q) := by
  classical
  obtain ⟨u, v, huv, ⟨s, hs, hp⟩, ⟨t, ht, hq⟩⟩ := h
  rcases eq_or_ne u v with rfl | hne
  · have hpq : p = q := Subtype.ext (by simp [← hp, ← hq])
    subst hpq
    rw [edgeGap_self]
    exact JoinedBy.refl p
  let pt : Icc (0 : ℝ) 1 → MetricGraph G := fun r =>
    ⟨Finsupp.single u (1 - r.1) + Finsupp.single v r.1, u, v, huv, ⟨r, r.2, rfl⟩, ⟨r, r.2, rfl⟩⟩
  have gap : ∀ r r' : Icc (0 : ℝ) 1, edgeGap (pt r) (pt r') = |r.1 - r'.1| := fun r r' =>
    edgeGap_eq_abs hne rfl rfl
  have hle : ∀ r r' : Icc (0 : ℝ) 1, EDist.edist (pt r) (pt r') ≤ ENNReal.ofReal |r.1 - r'.1| :=
    fun r r' => by
      refine (pathEDist_le (n := 1) (x := fun i => if i = 0 then pt r else pt r')
        ⟨rfl, rfl, fun i hi => ?_⟩).trans_eq ?_
      · obtain rfl : i = 0 := by omega
        simpa using ⟨u, v, huv, ⟨r.1, r.2, rfl⟩, ⟨r'.1, r'.2, rfl⟩⟩
      · refine (brokenLength_eq (G := G) 1 fun i => if i = 0 then pt r else pt r').trans ?_
        simp [gap]
  have hpe : p = pt ⟨s, hs⟩ := Subtype.ext hp.symm
  have hqe : q = pt ⟨t, ht⟩ := Subtype.ext hq.symm
  rw [hpe, hqe, gap]
  let σ : ℝ := if s ≤ t then 1 else -1
  have hσ : s + σ * |s - t| = t ∧ |σ| = 1 := by
    by_cases hst : s ≤ t
    · simp [σ, hst, abs_of_nonpos (sub_nonpos.2 hst)]
    · simp [σ, hst, abs_of_pos (sub_pos.2 (not_le.1 hst))]
  refine ⟨abs_nonneg _, fun τ => pt (projIcc 0 1 zero_le_one (s + σ * τ)), ?_, ?_, ?_⟩
  · simp [projIcc_of_mem _ hs]
  · simp [hσ.1, projIcc_of_mem _ ht]
  · intro τ _ τ' _
    refine (hle _ _).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [coe_projIcc]
    refine ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)).trans_eq (b := |σ * τ - σ * τ'|) ?_
    · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
      simp
    · rw [← mul_sub, abs_mul, hσ.2, one_mul]

/-- A walk joins its ends by a path as long as the walk. -/
theorem joinedBy_of_walk {a b : V} (w : G.Walk a b) :
    JoinedBy (ofVertex a : MetricGraph G) (ofVertex b) w.length := by
  induction w with
  | nil => simpa using JoinedBy.refl (ofVertex _ : MetricGraph G)
  | @cons x y z h w ih =>
    have h1 := joinedBy_of_inCommonEdge (p := ofVertex x) (q := ofVertex y)
      ⟨x, y, Or.inr h, left_mem_closedEdge x y, right_mem_closedEdge x y⟩
    rw [edgeGap_ofVertex h.ne] at h1
    simpa [add_comm] using h1.trans ih

/-- Any two points of the realisation of a connected graph are joined by a geodesic. -/
theorem exists_isGeodesic (hG : G.Connected) (p q : MetricGraph G) :
    ∃ (γ : ℝ → MetricGraph G) (L : ℝ), EMetric.IsGeodesic γ L p q := by
  classical
  obtain ⟨u, v, huv, hp, -⟩ := p.2
  obtain ⟨u', v', huv', hq, -⟩ := q.2
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := Finset.exists_min_image ({u, v} ×ˢ {u', v'} : Finset (V × V))
    (fun e => edgeGap p (ofVertex e.1) + G.dist e.1 e.2 + edgeGap (ofVertex e.2) q)
    ⟨(u, u'), by simp⟩
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hab
  set L₁ := edgeGap p (ofVertex a) + G.dist a b + edgeGap (ofVertex b) q with hL₁
  have hj₁ : JoinedBy p q L₁ := by
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist a b
    have hb : G.InCommonEdge q.1 (Finsupp.single b 1) := inCommonEdge_end huv' hq hab.2
    exact ((joinedBy_of_inCommonEdge (q := ofVertex a) (inCommonEdge_end huv hp hab.1)).trans
      (hw ▸ joinedBy_of_walk w)).trans
        (joinedBy_of_inCommonEdge (p := ofVertex b) (inCommonEdge_symm hb))
  let L := if G.InCommonEdge p.1 q.1 then min (edgeGap p q) L₁ else L₁
  have hj : JoinedBy p q L := by
    by_cases h : G.InCommonEdge p.1 q.1
    · simp only [L, if_pos h]
      rcases min_choice (edgeGap p q) L₁ with e | e <;> rw [e]
      exacts [joinedBy_of_inCommonEdge h, hj₁]
    · simpa only [L, if_neg h] using hj₁
  have hlow : ENNReal.ofReal L ≤ EDist.edist p q := by
    refine le_iInf fun n => le_iInf fun x => le_iInf fun ⟨h0, hn, hs⟩ => ?_
    refine le_of_le_of_eq ?_ (brokenLength_eq (G := G) n x).symm
    refine ENNReal.ofReal_le_ofReal ?_
    rcases exists_route_le hG x h0 n hs with ⟨hc, hle⟩ | ⟨a', b', ha', hb', hle⟩
    · rw [hn] at hc hle
      simp only [L, if_pos hc]
      exact (min_le_left _ _).trans hle
    · rw [hn] at hb' hle
      obtain ⟨a₀, ha₀, h₁⟩ := exists_end_route_le hG b' hp ha'
      obtain ⟨b₀, hb₀, h₂⟩ := exists_end_route_le hG a₀ hq (inCommonEdge_symm hb')
      rw [edgeGap_comm q, edgeGap_comm q, dist_comm, dist_comm (u := b')] at h₂
      have h₃ := hmin (a₀, b₀) (by simp [ha₀, hb₀])
      have h₄ : L ≤ L₁ := by
        simp only [L]
        split_ifs
        exacts [min_le_right _ _, le_rfl]
      simp only at h₃
      linarith
  obtain ⟨hL, γ, hγ0, hγL, hγ⟩ := hj
  refine ⟨γ, L, hL, hγ0, hγL, ?_⟩
  have key : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
      ENNReal.ofReal (t - s) ≤ EDist.edist (γ s) (γ t) := by
    intro s hs t ht hst
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hγ 0 ⟨le_rfl, hL⟩ s hs
    have h3 := hγ t ht L ⟨hL, le_rfl⟩
    rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hs.1] at h1
    rw [hγL, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h3
    have h2 : EDist.edist p q < ENNReal.ofReal L := by
      calc EDist.edist p q ≤ EDist.edist p (γ s) + EDist.edist (γ s) (γ t) + EDist.edist (γ t) q := edist_triangle4 _ _ _ _
        _ ≤ ENNReal.ofReal s + EDist.edist (γ s) (γ t) + ENNReal.ofReal (L - t) := by gcongr
        _ < ENNReal.ofReal s + ENNReal.ofReal (t - s) + ENNReal.ofReal (L - t) :=
          ENNReal.add_lt_add_right ENNReal.ofReal_ne_top
            (ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hlt)
        _ = ENNReal.ofReal L := by
          rw [← ENNReal.ofReal_add hs.1 (sub_nonneg.2 hst), ← ENNReal.ofReal_add
            (by linarith [hs.1]) (sub_nonneg.2 ht.2)]
          ring_nf
    exact h2.not_ge hlow
  intro s hs t ht
  refine le_antisymm (hγ s hs t ht) ?_
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact key s hs t ht h
  · rw [abs_of_nonneg (sub_nonneg.2 h), PseudoEMetricSpace.edist_comm]
    exact key t ht s hs h

/-- Between vertices the metric of the realisation of a connected graph is the graph distance. -/
theorem edist_ofVertex (hG : G.Connected) (a b : V) :
    EDist.edist (ofVertex a : MetricGraph G) (ofVertex b) = G.dist a b := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist a b
    obtain ⟨h0, γ, hγ0, hγL, hγ⟩ := hw ▸ joinedBy_of_walk w
    have := hγ 0 ⟨le_rfl, h0⟩ _ ⟨h0, le_rfl⟩
    simpa [hγ0, hγL] using this
  · refine le_iInf fun n => le_iInf fun x => le_iInf fun ⟨h0, hn, hs⟩ => ?_
    refine le_of_le_of_eq ?_ (brokenLength_eq (G := G) n x).symm
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases exists_route_le hG x h0 n hs with ⟨hc, hle⟩ | ⟨a', b', ha', hb', hle⟩
    · rw [hn] at hc hle
      exact (dist_le_edgeGap hc).trans hle
    · rw [hn] at hb' hle
      have h1 := dist_le_edgeGap ha'
      have h2 := dist_le_edgeGap hb'
      have h3 : (G.dist a b : ℝ) ≤ G.dist a a' + G.dist a' b' + G.dist b' b := by
        exact_mod_cast hG.dist_triangle.trans
          (Nat.add_le_add_right (hG.dist_triangle (v := a')) _)
      linarith

/-- Every point is within one of a vertex. -/
theorem exists_edist_ofVertex_le_one (p : MetricGraph G) :
    ∃ a : V, EDist.edist p (ofVertex a) ≤ 1 := by
  classical
  obtain ⟨u, v, huv, ⟨t, ht, hp⟩, -⟩ := p.2
  refine ⟨u, ?_⟩
  obtain ⟨h0, γ, hγ0, hγL, hγ⟩ := joinedBy_of_inCommonEdge (q := ofVertex u)
    (inCommonEdge_end huv ⟨t, ht, hp⟩ (Or.inl rfl))
  have h1 := hγ 0 ⟨le_rfl, h0⟩ _ ⟨h0, le_rfl⟩
  rw [hγ0, hγL, zero_sub, abs_neg, abs_of_nonneg h0] at h1
  refine h1.trans (ENNReal.ofReal_le_one.2 ?_)
  rcases eq_or_ne u v with rfl | hne
  · simp [edgeGap, ofVertex, ← hp]
  rw [edgeGap_eq_abs hne (t := 0) hp (by simp [ofVertex]), sub_zero, abs_of_nonneg ht.1]
  exact ht.2

end SimpleGraph.MetricGraph
