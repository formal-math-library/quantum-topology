/-
A graph with slim triangles in its realisation has centred triangles.
-/
import Canon.Combinatorics.SimpleGraph.Hyperbolic
import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphGeodesic

/-!
# Slim triangles give centred triangles

If the realisation of a connected graph has `δ`-slim triangles, every vertex of a geodesic
edge-path lies near one of the other two sides, and where the nearest side changes there is a
centre.

* `SimpleGraph.MetricGraph.isCentredHyperbolic_of_isSlimHyperbolic`.
-/

open Set
open scoped ENNReal

namespace SimpleGraph.MetricGraph

variable {V : Type*} {G : SimpleGraph V} {δ : ℝ}

/-- Every vertex of a geodesic edge-path lies on a geodesic of the realisation between its ends,
at its index. -/
theorem exists_isGeodesic_through (hG : G.Connected) {x y : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) {i : ℕ} (hi : i ≤ p.length) :
    ∃ α : ℝ → MetricGraph G, EMetric.IsGeodesic α p.length (ofVertex x) (ofVertex y) ∧
      α i = ofVertex (p.getVert i) := by
  obtain ⟨h0, α, hα0, hαi, hα⟩ := joinedBy_of_walk (p.take i)
  obtain ⟨h0', β, hβ0, hβL, hβ⟩ := joinedBy_of_walk (p.drop i)
  rw [Walk.take_length, min_eq_left hi] at h0 hαi hα
  rw [Walk.drop_length, Nat.cast_sub hi] at h0' hβL hβ
  set γ : ℝ → MetricGraph G := fun t => if t ≤ i then α t else β (t - i)
  have hlip : ∀ s ∈ Icc 0 (p.length : ℝ), ∀ t ∈ Icc 0 (p.length : ℝ), s ≤ t →
      EDist.edist (γ s) (γ t) ≤ ENNReal.ofReal (t - s) := by
    intro s hs t ht hst
    simp only [γ]
    split_ifs with h1 h2 h2
    · refine (hα s ⟨hs.1, h1⟩ t ⟨ht.1, h2⟩).trans_eq ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    · refine (PseudoEMetricSpace.edist_triangle _ (ofVertex (p.getVert i)) _).trans ?_
      have k1 := hα s ⟨hs.1, h1⟩ i ⟨Nat.cast_nonneg i, le_rfl⟩
      have k2 := hβ 0 ⟨le_rfl, h0'⟩ (t - i) ⟨by linarith, by linarith [ht.2]⟩
      rw [hαi] at k1
      rw [hβ0] at k2
      refine (add_le_add k1 k2).trans ?_
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · exact absurd (hst.trans h2) h1
    · refine (hβ _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩).trans_eq ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      ring_nf
  have hγ0 : γ 0 = ofVertex x := by simp [γ, hα0]
  have hγL : γ p.length = ofVertex y := by
    rcases hi.lt_or_eq with h | h
    · simp [γ, h.not_ge, hβL]
    · have e : p.getVert i = y := by rw [h, Walk.getVert_length]
      simp [γ, ← h, hαi, e]
  refine ⟨γ, ⟨Nat.cast_nonneg _, hγ0, hγL, fun s hs t ht => ?_⟩, by simp [γ, hαi]⟩
  have hend : EDist.edist (γ 0) (γ (p.length : ℝ)) = ENNReal.ofReal p.length := by
    rw [hγ0, hγL, edist_ofVertex hG, hp, ENNReal.ofReal_natCast]
  have key : ∀ s ∈ Icc 0 (p.length : ℝ), ∀ t ∈ Icc 0 (p.length : ℝ), s ≤ t →
      EDist.edist (γ s) (γ t) = ENNReal.ofReal (t - s) := by
    intro s hs t ht hst
    refine le_antisymm (hlip s hs t ht hst) (not_lt.1 fun hlt => ?_)
    have := calc
      EDist.edist (γ 0) (γ (p.length : ℝ))
          ≤ EDist.edist (γ 0) (γ s) + EDist.edist (γ s) (γ t) + EDist.edist (γ t) (γ p.length) :=
            edist_triangle4 _ _ _ _
      _ < ENNReal.ofReal (s - 0) + ENNReal.ofReal (t - s) + ENNReal.ofReal (p.length - t) :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (hlip t ht _ ⟨Nat.cast_nonneg _, le_rfl⟩ ht.2))
            (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
              (hlip 0 ⟨le_rfl, Nat.cast_nonneg _⟩ s hs hs.1))
              (hlip 0 ⟨le_rfl, Nat.cast_nonneg _⟩ s hs hs.1) hlt)
            (hlip t ht _ ⟨Nat.cast_nonneg _, le_rfl⟩ ht.2)
      _ = ENNReal.ofReal p.length := by
          rw [← ENNReal.ofReal_add (by linarith [hs.1]) (sub_nonneg.2 hst),
            ← ENNReal.ofReal_add (by linarith [hs.1]) (sub_nonneg.2 ht.2)]
          ring_nf
    exact this.ne hend
  rcases le_total s t with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact key s hs t ht h
  · rw [abs_of_nonneg (sub_nonneg.2 h), PseudoEMetricSpace.edist_comm]
    exact key t ht s hs h

/-- With slim triangles a geodesic between two vertices stays near every geodesic edge-path
between them. -/
theorem exists_edist_support_le (hG : G.Connected) (hδ : 0 ≤ δ)
    (h : EMetric.IsSlimHyperbolic (MetricGraph G) δ) {x y : V} {α : ℝ → MetricGraph G} {A : ℝ}
    (hα : EMetric.IsGeodesic α A (ofVertex x) (ofVertex y)) (p : G.Walk x y)
    (hp : p.length = G.dist x y) {t : ℝ} (ht : t ∈ Icc 0 A) :
    ∃ v ∈ p.support, EDist.edist (α t) (ofVertex v) ≤ ENNReal.ofReal (2 * δ + 1) := by
  obtain ⟨hA, hα0, hαA, hαd⟩ := hα
  have hAd : A = p.length := by
    have := hαd 0 ⟨le_rfl, hA⟩ A ⟨hA, le_rfl⟩
    rw [hα0, hαA, edist_ofVertex hG, zero_sub, abs_neg, abs_of_nonneg hA, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) hA] at this
    rw [hp, ← this]
  set j := ⌊t⌋₊
  have hj : j ≤ p.length := Nat.floor_le_of_le (by rw [← hAd]; exact ht.2)
  obtain ⟨β, hβ, hβj⟩ := exists_isGeodesic_through hG p hp hj
  -- the bigon with a constant third side
  have hconst : EMetric.IsGeodesic (fun _ : ℝ => ofVertex x) 0 (ofVertex x : MetricGraph G)
      (ofVertex x) := ⟨le_rfl, rfl, rfl, fun s hs t ht => by simp [le_antisymm hs.2 hs.1, le_antisymm ht.2 ht.1]⟩
  obtain ⟨hB, hβ0, hβA, hβd⟩ := hβ
  have hrev : EMetric.IsGeodesic (fun s => β (p.length - s)) p.length (ofVertex y)
      (ofVertex x : MetricGraph G) := ⟨hB, by simp [hβA], by simp [hβ0], fun s hs t ht => by
    rw [hβd _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      abs_sub_comm]
    ring_nf⟩
  obtain ⟨q, hq, hqd⟩ := h.2 _ _ _ α _ _ A p.length 0 ⟨hA, hα0, hαA, hαd⟩ hrev hconst t ht
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (0 : ℝ) p.length, q = β u := by
    rcases hq with ⟨s, hs, rfl⟩ | ⟨s, -, rfl⟩
    · exact ⟨_, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, hB⟩, hβ0.symm⟩
  refine ⟨p.getVert j, p.getVert_mem_support j, ?_⟩
  -- the parameters differ by at most `δ`
  have hut : |t - u| ≤ δ := by
    have e1 := hαd 0 ⟨le_rfl, hA⟩ t ht
    have e2 := hβd 0 ⟨le_rfl, hB⟩ u hu
    rw [hα0, zero_sub, abs_neg, abs_of_nonneg ht.1] at e1
    rw [hβ0, zero_sub, abs_neg, abs_of_nonneg hu.1] at e2
    have t1 := PseudoEMetricSpace.edist_triangle (ofVertex x : MetricGraph G) (β u) (α t)
    have t2 := PseudoEMetricSpace.edist_triangle (ofVertex x : MetricGraph G) (α t) (β u)
    rw [e1, e2] at t1
    rw [e1, e2] at t2
    rw [PseudoEMetricSpace.edist_comm (β u)] at t1
    have t1' := t1.trans (add_le_add le_rfl hqd)
    have t2' := t2.trans (add_le_add le_rfl hqd)
    rw [← ENNReal.ofReal_add hu.1 hδ, ENNReal.ofReal_le_ofReal_iff (by linarith [hu.1])] at t1'
    rw [← ENNReal.ofReal_add ht.1 hδ, ENNReal.ofReal_le_ofReal_iff (by linarith [ht.1])] at t2'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [← hβj]
  refine (PseudoEMetricSpace.edist_triangle _ (β u) _).trans ((add_le_add hqd
    (hβd u hu j ⟨Nat.cast_nonneg _, Nat.cast_le.2 hj⟩).le).trans ?_)
  rw [← ENNReal.ofReal_add hδ (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Nat.floor_le ht.1
  have h2 := (Nat.lt_floor_add_one t).le
  have h3 := abs_le.1 hut
  have : |u - (j : ℝ)| ≤ δ + 1 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- Slim triangles in the realisation give centred triangles, with a linear constant. -/
theorem isCentredHyperbolic_of_isSlimHyperbolic (hG : G.Connected) (hδ : 0 ≤ δ)
    (h : EMetric.IsSlimHyperbolic (MetricGraph G) δ) : G.IsCentredHyperbolic (3 * δ + 2) := by
  classical
  refine ⟨hG, fun x y z p q r hp hq hr => ?_⟩
  -- vertices of `p` are near another side
  have near : ∀ i ≤ p.length, (∃ v ∈ q.support, (G.dist (p.getVert i) v : ℝ) ≤ 3 * δ + 1) ∨
      ∃ v ∈ r.support, (G.dist (p.getVert i) v : ℝ) ≤ 3 * δ + 1 := by
    intro i hi
    obtain ⟨α, hα, hαi⟩ := exists_isGeodesic_through hG p hp hi
    obtain ⟨β, hβ, -⟩ := exists_isGeodesic_through hG q hq (Nat.zero_le _)
    obtain ⟨γ, hγ, -⟩ := exists_isGeodesic_through hG r hr (Nat.zero_le _)
    obtain ⟨w, hw, hwd⟩ := h.2 _ _ _ α β γ _ _ _ hα hβ hγ (i : ℝ)
      ⟨Nat.cast_nonneg _, Nat.cast_le.2 hi⟩
    rw [hαi] at hwd
    have fin : ∀ {v : V}, EDist.edist w (ofVertex v) ≤ ENNReal.ofReal (2 * δ + 1) →
        (G.dist (p.getVert i) v : ℝ) ≤ 3 * δ + 1 := fun {v} hv => by
      have := (PseudoEMetricSpace.edist_triangle (ofVertex (p.getVert i)) w (ofVertex v)).trans
        (add_le_add hwd hv)
      rw [edist_ofVertex hG, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add hδ (by linarith),
        ENNReal.ofReal_le_ofReal_iff (by linarith)] at this
      linarith
    rcases hw with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨v, hv, hvd⟩ := exists_edist_support_le hG hδ h hβ q hq hs
      exact Or.inl ⟨v, hv, fin hvd⟩
    · obtain ⟨v, hv, hvd⟩ := exists_edist_support_le hG hδ h hγ r hr hs
      exact Or.inr ⟨v, hv, fin hvd⟩
  -- the first one near `q`
  have hex : ∃ i, i ≤ p.length ∧ ∃ v ∈ q.support, (G.dist (p.getVert i) v : ℝ) ≤ 3 * δ + 1 :=
    ⟨p.length, le_rfl, y, q.start_mem_support, by simp; linarith⟩
  obtain ⟨hi, v, hv, hvd⟩ := Nat.find_spec hex
  refine ⟨p.getVert (Nat.find hex), ⟨p.getVert (Nat.find hex), p.getVert_mem_support _,
      by simp only [dist_self, Nat.cast_zero]; linarith⟩,
    ⟨v, hv, by linarith⟩, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · exact ⟨x, r.end_mem_support, by simp [h0]; linarith⟩
  · have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    obtain ⟨w, hw, hwd⟩ := (near _ (by omega)).resolve_left fun hc =>
      Nat.find_min hex hlt ⟨by omega, hc⟩
    refine ⟨w, hw, ?_⟩
    have hadj : G.Adj (p.getVert (Nat.find hex - 1)) (p.getVert (Nat.find hex - 1 + 1)) :=
      p.adj_getVert_succ (by omega)
    rw [Nat.sub_add_cancel h0] at hadj
    have ht : (G.dist (p.getVert (Nat.find hex)) w : ℝ) ≤
        G.dist (p.getVert (Nat.find hex)) (p.getVert (Nat.find hex - 1)) +
          G.dist (p.getVert (Nat.find hex - 1)) w := by exact_mod_cast hG.dist_triangle
    rw [dist_eq_one_iff_adj.2 hadj.symm] at ht
    push_cast at ht
    linarith

end SimpleGraph.MetricGraph
