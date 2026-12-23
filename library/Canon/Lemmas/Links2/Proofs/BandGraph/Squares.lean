/-
Graphs of squares and bands as ribbon graphs.
-/
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Basic
import Canon.Published2.BandGraph

/-!
# Graphs of squares and bands as ribbon graphs

A band graph of an oriented surface, `Canon.Skein.BandModel.IsBandGraph`, consists of smooth squares
and of smooth bands that leave them through the middles of their four sides.  It is a ribbon graph
in the sense of `Published2.BandGraph`, with the same vertices and edges, and one in which at most
four ends of edges are at each vertex.  Which ribbon graphs arise, and which squares and bands are a
band graph, is the subject of `Canon.Lemmas.Links2.Proofs.BandGraph.Comparison`.

## Main definitions and results

* `Published2.Links.BandGraph.ofSquares`: the ribbon graph of a graph of squares and bands.
* `Published2.Links.BandGraph.surface_ofSquares`: the surface of the ribbon graph.
* `Published2.Links.BandGraph.card_ends_ofSquares_le`: the valences are at most four.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BandGraph

open Canon.Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Canon.ManifoldOrientation I F} {G : BandData F}

/-- A pair of coordinates as a point of the plane. -/
abbrev pt (p : ℝ × ℝ) : Plane := !₂[p.1, p.2]

/-- A point of the plane and its coordinates. -/
theorem pt_coordinates (p : Plane) : pt (p 0, p 1) = p := by
  ext i; fin_cases i <;> rfl

/-- The coordinates of a point are determined. -/
theorem pt_injective {p q : ℝ × ℝ} (h : pt p = pt q) : p = q :=
  Prod.ext (by simpa using congrArg (· 0) h) (by simpa using congrArg (· 1) h)

/-- The coordinates of the points of the square. -/
theorem mem_vertexSquare_iff {p : ℝ × ℝ} :
    pt p ∈ vertexSquare ↔ p ∈ closedBall (0 : ℝ × ℝ) 1 := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, vertexSquare, mem_ofPred_eq,
    Fin.forall_fin_two]
  rfl

/-- The square lies in its box. -/
theorem mem_vertexBox {p : ℝ × ℝ} (hp : p ∈ closedBall (0 : ℝ × ℝ) 1) : pt p ∈ vertexBox :=
  fun i => (mem_vertexSquare_iff.2 hp i).trans_lt (by norm_num)

/-- The coordinates across a narrower band. -/
theorem abs_mul_lt {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |c * s| < 1 := by
  rw [abs_mul, abs_of_pos hc.1]
  exact (mul_le_of_le_one_right hc.1.le (abs_le.2 hs)).trans_lt hc.2

/-- The narrower band lies in the box of the band. -/
theorem mem_bandBox {l : ℝ} (hl : 1 ≤ l) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : pt (l * p.1, c * p.2) ∈ bandBox l := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hp
  refine ⟨?_, ?_, abs_mul_lt hc h2⟩
  · show -(1 / 2) < l * p.1
    nlinarith
  · show l * p.1 < l + 1 / 2
    nlinarith

/-- The points of the middle part of a band. -/
theorem exists_eq_pt {l : ℝ} (hl : 1 ≤ l) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {p : Plane}
    (hp : p 0 ∈ Icc 0 l ∧ |p 1| ≤ c) :
    ∃ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, pt (l * q.1, c * q.2) = p := by
  have hl' : 0 < l := by linarith
  refine ⟨(p 0 / l, p 1 / c), ⟨⟨div_nonneg hp.1.1 hl'.le, (div_le_one hl').2 hp.1.2⟩,
    abs_le.1 ?_⟩, ?_⟩
  · rw [abs_div, abs_of_pos hc.1]
    exact (div_le_one hc.1).2 hp.2
  · ext i
    fin_cases i
    exacts [mul_div_cancel₀ _ hl'.ne', mul_div_cancel₀ _ hc.1.ne']

/-- The side of its square at which an end of a band is. -/
abbrev endSide (G : BandData F) (e : Fin G.numEdges) (b : Bool) : Fin 4 :=
  if b then G.tgtSide e else G.srcSide e

/-- The square at an end of a band. -/
abbrev endVertex (G : BandData F) (e : Fin G.numEdges) (b : Bool) : Fin G.numVertices :=
  if b then G.tgt e else G.src e

/-- The point `y` of the side `k` of the square `[-1, 1] × [-1, 1]`. -/
def sidePoint (k : Fin 4) (y : ℝ) : ℝ × ℝ := ![(1, y), (-y, 1), (-1, -y), (y, -1)] k

/-- The sides of the square are quarter turns of the right one. -/
theorem quarterTurn_one (k : Fin 4) (y : ℝ) : quarterTurn k !₂[1, y] = pt (sidePoint k y) := by
  fin_cases k <;> simp [quarterTurn, sidePoint]

/-- The sides are part of the boundary of the square. -/
theorem norm_sidePoint (k : Fin 4) {y : ℝ} (hy : |y| ≤ 1) : ‖sidePoint k y‖ = 1 := by
  fin_cases k <;> simp [Prod.norm_def, sidePoint, hy]

/-- The rectangle of a band contains its ends. -/
theorem end_mem_bandBox {l : ℝ} (hl : 1 ≤ l) (b : Bool) {s : ℝ} (hs : |s| < 1) :
    !₂[if b then l else 0, s] ∈ bandBox l := by
  refine ⟨?_, ?_, hs⟩ <;> cases b <;> simp <;> linarith

/-- The ends of the bands lie on the sides of the squares. -/
theorem band_end (h : IsBandGraph o G) (e : Fin G.numEdges) (b : Bool) {s : ℝ} (hs : |s| < 1) :
    G.band e !₂[if b then G.length e else 0, s] = G.disc (endVertex G e b)
      (pt (sidePoint (endSide G e b) (if b then -(G.width * s) else G.width * s))) := by
  have hm := end_mem_bandBox (h.one_le_length e) b hs
  rw [← quarterTurn_one]
  cases b
  · exact (h.band_start e _ hm (by simp)).trans (by simp [outPort, endVertex, endSide])
  · exact (h.band_end e _ hm (by simp)).trans (by simp [inPort, endVertex, endSide])

/-- The ends of the bands lie inside the sides. -/
theorem abs_width_lt (h : IsBandGraph o G) (b : Bool) {s : ℝ} (hs : |s| < 1) :
    |if b then -(G.width * s) else G.width * s| < 1 := by
  have h1 : |G.width * s| < 1 := by
    rw [abs_mul, abs_of_pos h.width_pos]
    nlinarith [h.width_pos, h.width_le, abs_nonneg s]
  cases b <;> simpa using h1

/-- **The ribbon graph of squares and bands.** The bands are cut to the half width `c`. -/
def ofSquares [T2Space F] (h : IsBandGraph o G) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Published2.BandGraph (Fin G.numVertices) (Fin G.numEdges) F where
  finite_vertices := inferInstance
  finite_edges := inferInstance
  ends := endVertex G
  disc v p := G.disc v (pt p)
  band e p := G.band e (pt (G.length e * p.1, c * p.2))
  continuousOn_disc v := (h.disc_patch v).smooth.continuousOn.comp (by fun_prop)
    fun _ => mem_vertexBox
  continuousOn_band e := (h.band_patch e).smooth.continuousOn.comp (by fun_prop)
    fun _ => mem_bandBox (h.one_le_length e) hc
  disc_injective v v' p hp p' hp' he := by
    obtain rfl : v = v' := by_contra fun hv => disjoint_left.1 (h.disc_disjoint hv)
      ⟨_, mem_vertexBox hp, rfl⟩ ⟨_, mem_vertexBox hp', he.symm⟩
    exact ⟨rfl, pt_injective ((h.disc_patch v).injOn (mem_vertexBox hp) (mem_vertexBox hp') he)⟩
  band_injective e e' p hp p' hp' he := by
    obtain rfl : e = e' := by_contra fun hv => disjoint_left.1 (h.band_disjoint hv)
      ⟨_, mem_bandBox (h.one_le_length _) hc hp, rfl⟩
      ⟨_, mem_bandBox (h.one_le_length _) hc hp', he.symm⟩
    have hl := h.one_le_length e
    have := pt_injective ((h.band_patch e).injOn (mem_bandBox hl hc hp) (mem_bandBox hl hc hp') he)
    simp only [Prod.mk.injEq] at this
    exact ⟨rfl, Prod.ext (mul_left_cancel₀ (by linarith) this.1) (mul_left_cancel₀ hc.1.ne' this.2)⟩
  band_end_mem e b s hs := by
    have hs' := abs_mul_lt hc hs
    refine ⟨_, mem_closedBall_zero_iff.2 (norm_sidePoint _ (abs_width_lt h b hs').le).le,
      (band_end h e b hs').symm.trans ?_⟩
    cases b <;> simp
  attach e v p hp q hq he := by
    have hl := h.one_le_length e
    obtain ⟨b, hb, rfl⟩ : ∃ b : Bool, p.1 = (if b then 1 else 0) ∧ v = endVertex G e b := by
      rcases h.band_square e v _ (mem_bandBox hl hc hp) ⟨_, mem_vertexSquare_iff.2 hq, he.symm⟩ with
        ⟨h0, rfl⟩ | ⟨h1, rfl⟩
      · replace h0 : G.length e * p.1 ≤ G.length e * 0 := h0.trans_eq (mul_zero _).symm
        exact ⟨false, (le_of_mul_le_mul_left h0 (by linarith)).antisymm hp.1.1, rfl⟩
      · replace h1 : G.length e * 1 ≤ G.length e * p.1 := (mul_one _).trans_le h1
        exact ⟨true, hp.1.2.antisymm (le_of_mul_le_mul_left h1 (by linarith)), rfl⟩
    refine ⟨by cases b <;> simp [hb], ?_⟩
    have hs := abs_mul_lt hc hp.2
    have hn := norm_sidePoint (endSide G e b) (abs_width_lt h b hs).le
    have h2 : G.length e * p.1 = if b then G.length e else 0 := by cases b <;> simp [hb]
    rw [h2, band_end h e b hs] at he
    rw [← hn]
    exact congrArg norm (pt_injective ((h.disc_patch _).injOn (mem_vertexBox hq)
      (mem_vertexBox (mem_closedBall_zero_iff.2 hn.le)) he.symm))

/-- The surface of the ribbon graph is the union of the squares and of the middle parts of the bands
between them. -/
theorem surface_ofSquares [T2Space F] (h : IsBandGraph o G) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    (ofSquares h hc).surface = (⋃ v, G.disc v '' vertexSquare) ∪
      ⋃ e, G.band e '' {p | p 0 ∈ Icc 0 (G.length e) ∧ |p 1| ≤ c} := by
  refine congrArg₂ _ (iUnion_congr fun v => Set.ext fun x => ⟨?_, ?_⟩)
    (iUnion_congr fun e => Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨pt p, mem_vertexSquare_iff.2 hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hp' := pt_coordinates p
    exact ⟨(p 0, p 1), mem_vertexSquare_iff.1 (hp'.symm ▸ hp), congrArg _ hp'⟩
  · rintro ⟨p, ⟨⟨h0, h1⟩, h2⟩, rfl⟩
    have hl := h.one_le_length e
    refine ⟨_, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · show 0 ≤ G.length e * p.1
      positivity
    · show G.length e * p.1 ≤ G.length e
      nlinarith
    · show |c * p.2| ≤ c
      rw [abs_mul, abs_of_pos hc.1]
      exact mul_le_of_le_one_right hc.1.le (abs_le.2 h2)
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, hq, h⟩ := exists_eq_pt (h.one_le_length e) hc hp
    exact ⟨q, hq, congrArg (G.band e) h⟩

/-- Different ends of bands at a square are at different sides. -/
theorem endSide_injective (h : IsBandGraph o G) {e e' : Fin G.numEdges} {b b' : Bool}
    (hv : endVertex G e b = endVertex G e' b') (hs : endSide G e b = endSide G e' b') :
    e = e' ∧ b = b' := by
  have h0 : |(0 : ℝ)| < 1 := by simp
  have h1 := end_mem_bandBox (h.one_le_length e) b h0
  have h3 := end_mem_bandBox (h.one_le_length e') b' h0
  -- the middles of the two ends
  have h2 := band_end h e b h0
  have h4 := band_end h e' b' h0
  simp only [mul_zero, neg_zero, ite_self] at h2 h4
  rw [hv, hs, ← h4] at h2
  obtain rfl : e = e' := by_contra fun hv => disjoint_left.1 (h.band_disjoint hv)
    ⟨_, h1, rfl⟩ ⟨_, h3, h2.symm⟩
  have h5 := congrArg (fun p : Plane => p 0) ((h.band_patch e).injOn h1 h3 h2)
  have hl := h.one_le_length e
  cases b <;> cases b' <;> simp at h5 ⊢ <;> linarith

/-- At most four ends of edges are at a vertex. -/
theorem card_ends_ofSquares_le [T2Space F] (h : IsBandGraph o G) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (v : Fin G.numVertices) :
    Nat.card {x : Fin G.numEdges × Bool // (ofSquares h hc).ends x.1 x.2 = v} ≤ 4 := by
  refine (Nat.card_le_card_of_injective (fun x => endSide G x.1.1 x.1.2) ?_).trans_eq (by simp)
  rintro ⟨⟨e, b⟩, rfl⟩ ⟨⟨e', b'⟩, he'⟩ hs
  obtain ⟨rfl, rfl⟩ := endSide_injective h (e := e) (e' := e') he'.symm hs
  rfl

end Published2.Links.BandGraph

end
