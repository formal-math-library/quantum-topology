/-
First properties of knotted trivalent graphs in the 3-sphere.
-/
import Canon.Knot.TrivalentGraph
import Canon.Lemmas.Knot.TrivalentGraph.Strip

/-!
# Knotted trivalent graphs: first properties

Lemmas on `Knot.KnottedTrivalentGraph` for its tests: the count of edges and vertices, the
embeddings of the pieces, the reduction of a closed band to one turn, and the boundary of a
closed band, which is connected exactly when the band closes up with a half turn.
-/

open Set Metric

namespace Knot.KTG

variable (Γ : KnottedTrivalentGraph)

/-- Every vertex is an end of edges three times, so twice the number of edges is three times
the number of vertices. -/
theorem two_mul_nE : 2 * Γ.nE = 3 * Γ.nV := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv Γ.ends)
  rw [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  have h3 : ∀ v, Fintype.card {p // Γ.ends p = v} = 3 := fun v ↦ by
    rw [← Nat.card_eq_fintype_card]; exact Γ.card_ends v
  simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

/-- A closed band closes up after one turn: the point `(t + 1, s)` is the point
`(t, twist * s)`. -/
theorem ring_add_one (j : Fin Γ.nC) (t : ℝ) (s : Icc (-1 : ℝ) 1) :
    Γ.ring j (t + 1, s) = Γ.ring j (t, flipSide (Γ.twist j) s) :=
  Γ.ring_periodic j t s _ rfl

/-- Every point of a closed band is a point of its first turn. -/
theorem exists_ring_eq (j : Fin Γ.nC) (q : ℝ × Icc (-1 : ℝ) 1) :
    ∃ t₀ ∈ Ico (0 : ℝ) 1, ∃ s₀, (s₀ = q.2 ∨ s₀ = flipSide (Γ.twist j) q.2) ∧
      Γ.ring j q = Γ.ring j (t₀, s₀) :=
  exists_fundamental (fun t s => Γ.ring j (t, s)) (flipSide (Γ.twist j))
    (flipSide_involutive _) (fun t s => ring_add_one Γ j t s) q.1 q.2

/-- The disc of a vertex is an embedded closed disc. -/
theorem isClosedEmbedding_disc (v : Fin Γ.nV) : Topology.IsClosedEmbedding (Γ.disc v) :=
  (Γ.disc v).continuous.isClosedEmbedding fun p q h =>
    (Prod.mk.inj (Γ.injective_disc (a₁ := (v, p)) (a₂ := (v, q)) h)).2

/-- The band of an edge is an embedded closed band. -/
theorem isClosedEmbedding_band (i : Fin Γ.nE) : Topology.IsClosedEmbedding (Γ.band i) :=
  (Γ.band i).continuous.isClosedEmbedding fun p q h =>
    (Prod.mk.inj (Γ.injective_band (a₁ := (i, p)) (a₂ := (i, q)) h)).2

/-- The discs of two vertices are disjoint. -/
theorem disjoint_range_disc {v w : Fin Γ.nV} (h : v ≠ w) :
    Disjoint (range (Γ.disc v)) (range (Γ.disc w)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact h (Prod.mk.inj (Γ.injective_disc (a₁ := (v, p)) (a₂ := (w, q)) hq.symm)).1

/-- The bands of two edges are disjoint. -/
theorem disjoint_range_band {i k : Fin Γ.nE} (h : i ≠ k) :
    Disjoint (range (Γ.band i)) (range (Γ.band k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact h (Prod.mk.inj (Γ.injective_band (a₁ := (i, p)) (a₂ := (k, q)) hq.symm)).1

/-- A band meets a disc only in a boundary point of the disc and at one of the two ends of the
band, and the disc is the disc of the vertex at that end. -/
theorem norm_eq_one_of_disc_eq_band {v : Fin Γ.nV} {p : closedBall (0 : ℝ × ℝ) 1}
    {i : Fin Γ.nE} {q : unitInterval × Icc (-1 : ℝ) 1} (h : Γ.disc v p = Γ.band i q) :
    ‖(p : ℝ × ℝ)‖ = 1 ∧ ∃ b : Bool, q.1 = (if b then 1 else 0) ∧ v = Γ.ends (i, b) := by
  have hb : ∃ b : Bool, q.1 = if b then 1 else 0 := by
    rcases Γ.disc_eq_band v p i q h with h0 | h1
    · exact ⟨false, by simpa using h0⟩
    · exact ⟨true, by simpa using h1⟩
  obtain ⟨b, hb⟩ := hb
  obtain ⟨p', hp', hd⟩ := Γ.band_end i b q.2
  have hq : Γ.band i q = Γ.band i (if b then 1 else 0, q.2) := by
    rw [← hb]
  have := Γ.injective_disc (a₁ := (v, p)) (a₂ := (Γ.ends (i, b), p')) ((h.trans hq).trans hd.symm)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  exact ⟨hp', b, hb, rfl⟩

/-- Exactly three ends of bands lie on the disc of a vertex. -/
theorem card_band_end_mem_range_disc (v : Fin Γ.nV) :
    Nat.card {q : Fin Γ.nE × Bool //
      Γ.band q.1 (if q.2 then 1 else 0, ⟨0, by norm_num⟩) ∈ range (Γ.disc v)} = 3 := by
  rw [← Γ.card_ends v]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
  obtain ⟨p', -, hd⟩ := Γ.band_end q.1 q.2 ⟨0, by norm_num⟩
  constructor
  · rintro ⟨p, hp⟩
    exact (Prod.mk.inj (Γ.injective_disc (a₁ := (v, p)) (a₂ := (Γ.ends (q.1, q.2), p'))
      (hp.trans hd.symm))).1.symm
  · rintro rfl
    exact ⟨p', hd⟩

/-- Twice around a closed band is once around its parametrisation. -/
theorem ring_add_two (j : Fin Γ.nC) (t : ℝ) (s : Icc (-1 : ℝ) 1) :
    Γ.ring j (t + 2, s) = Γ.ring j (t, s) := by
  have : t + 2 = t + 1 + 1 := by ring
  rw [this, ring_add_one, ring_add_one, flipSide_involutive _ s]

/-- A closed band is a compact subset of the sphere. -/
theorem isCompact_range_ring (j : Fin Γ.nC) : IsCompact (range (Γ.ring j)) := by
  have : range (Γ.ring j) = Γ.ring j '' (Icc (0 : ℝ) 1 ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨t₀, ht₀, s₀, -, hq⟩ := exists_ring_eq Γ j q
      exact ⟨(t₀, s₀), ⟨⟨ht₀.1, ht₀.2.le⟩, mem_univ _⟩, hq.symm⟩
    · rintro ⟨q, -, rfl⟩
      exact ⟨q, rfl⟩
  rw [this]
  exact (isCompact_Icc.prod isCompact_univ).image (Γ.ring j).continuous

/-- A closed band is disjoint from the disc of every vertex. -/
theorem disjoint_range_disc_range_ring (v : Fin Γ.nV) (j : Fin Γ.nC) :
    Disjoint (range (Γ.disc v)) (range (Γ.ring j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Γ.disc_ne_ring v p j q hq.symm

/-- A closed band is disjoint from the band of every edge. -/
theorem disjoint_range_band_range_ring (i : Fin Γ.nE) (j : Fin Γ.nC) :
    Disjoint (range (Γ.band i)) (range (Γ.ring j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Γ.band_ne_ring i p j q hq.symm

/-- The closed bands of two closed components are disjoint. -/
theorem disjoint_range_ring {j k : Fin Γ.nC} (h : j ≠ k) :
    Disjoint (range (Γ.ring j)) (range (Γ.ring k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
  obtain ⟨t₀, ht₀, s₀, -, e⟩ := exists_ring_eq Γ j q
  obtain ⟨t₁, ht₁, s₁, -, e'⟩ := exists_ring_eq Γ k q'
  have := Γ.injOn_ring (x₁ := (j, (t₀, s₀))) (x₂ := (k, (t₁, s₁))) ht₀ ht₁
    (e.symm.trans (hq'.symm.trans e'))
  exact h (Prod.mk.inj this).1

/-- A closed band is injective on its first turn. -/
theorem injOn_ring_apply (j : Fin Γ.nC) : InjOn (Γ.ring j) {q | q.1 ∈ Ico (0 : ℝ) 1} :=
  fun _ hp _ hq h => (Prod.mk.inj (Γ.injOn_ring (x₁ := (j, _)) (x₂ := (j, _)) hp hq h)).2

/-- The sign of a closed band is `1` exactly when the band repeats after one turn as it is. -/
theorem twist_eq_one_iff (j : Fin Γ.nC) :
    Γ.twist j = 1 ↔ ∀ t s, Γ.ring j (t + 1, s) = Γ.ring j (t, s) := by
  constructor
  · intro h t s
    rw [ring_add_one, h, flipSide_one]
  · intro h
    rcases Int.units_eq_one_or (Γ.twist j) with h1 | h1
    · exact h1
    · exfalso
      have e := (ring_add_one Γ j 0 ⟨1, by norm_num⟩).symm.trans (h 0 ⟨1, by norm_num⟩)
      have := injOn_ring_apply Γ j (x₁ := (0, flipSide (Γ.twist j) ⟨1, by norm_num⟩))
        (x₂ := (0, ⟨1, by norm_num⟩)) ⟨le_rfl, zero_lt_one⟩ ⟨le_rfl, zero_lt_one⟩ e
      have h2 := congrArg (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) this
      simp only [coe_flipSide, h1] at h2
      norm_num at h2

/-- The boundary of a closed band that closes up with a half turn is connected: a Möbius band
has one boundary circle. -/
theorem isConnected_ring_boundary_of_twist_eq_neg_one (j : Fin Γ.nC) (h : Γ.twist j = -1) :
    IsConnected (Γ.ring j '' {q | |(q.2 : ℝ)| = 1}) :=
  isConnected_strip_boundary (Γ.ring j) fun t s => by rw [ring_add_one, h]

/-- The boundary of a closed band that closes up without a half turn is not connected: an
annulus has two boundary circles. -/
theorem not_isPreconnected_ring_boundary_of_twist_eq_one (j : Fin Γ.nC) (h : Γ.twist j = 1) :
    ¬ IsPreconnected (Γ.ring j '' {q | |(q.2 : ℝ)| = 1}) :=
  not_isPreconnected_strip_boundary (Γ.ring j)
    (fun t s => by rw [ring_add_one, h, flipSide_one]) (injOn_ring_apply Γ j)

end Knot.KTG
