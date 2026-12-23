/-
A banded graph in the plane with a bivalent vertex.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.BallArc.Graph
import Canon.Lemmas.Skein.StripGraph.Subdivide

/-!
# Two edges across the disc

* `FurtherTheorems.GraphLikeBasis.BallArc.chain`: the edge of
  `FurtherTheorems.GraphLikeBasis.BallArc.graph`, cut by a bivalent vertex in the middle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.BallArc

/-- The parameters of the disc at an end or in the middle of the sheet. -/
def chainRange : Fin 3 → ℝ × ℝ := ![(-1, 0), (1 / 3, 2 / 3), (1, 2)]

/-- The sheet as a graph with two edges, from one univalent vertex to the other over a bivalent one
in the middle. -/
def chain : Skein.StripGraph (EuclideanSpace ℝ (Fin 2)) 3 2 where
  ends e b := if b then e.succ else e.castSucc
  disc v := sheet '' (Icc (chainRange v).1 (chainRange v).2 ×ˢ Icc (-1) 1)
  strip e q := graph.strip 0 (2 / 3 * e + 1 / 3 * q.1, q.2)
  valence_le := by decide
  disc_homeomorph v := nonempty_homeomorph_image_sheet (by
    fin_cases v <;> norm_num [chainRange])
  disjoint_disc v w hvw := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    obtain rfl := eq_of_sheet_eq hq'.2 hq.2 h
    have h1 := hq.1
    have h2 := hq'.1
    fin_cases v <;> fin_cases w <;> simp [chainRange] at hvw h1 h2 <;>
      linarith [h1.1, h1.2, h2.1, h2.2]
  contMDiffOn_strip e := (graph.strip_part_smooth 0 (by positivity) (by norm_num) (by
    fin_cases e <;> norm_num)).1
  mfderivWithin_strip_injective e := (graph.strip_part_smooth 0 (by positivity) (by norm_num) (by
    fin_cases e <;> norm_num)).2
  strip_injective e e' q hq q' hq' h := by
    obtain ⟨h2, h5⟩ := Prod.ext_iff.1 (eq_of_sheet_eq (q := (2 / 3 * (e : ℝ) + 1 / 3 * q.1, q.2))
      (q' := (2 / 3 * (e' : ℝ) + 1 / 3 * q'.1, q'.2)) hq.2 hq'.2 h)
    have h3 := hq.1
    have h4 := hq'.1
    refine ⟨?_, Prod.ext ?_ h5⟩ <;> fin_cases e <;> fin_cases e' <;>
      simp at h2 h3 h4 ⊢ <;> linarith [h3.1, h3.2, h4.1, h4.2]
  strip_inter_disc e v := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, q', hq', h⟩
      have h0 := eq_of_sheet_eq (q := q') (q' := (2 / 3 * (e : ℝ) + 1 / 3 * q.1, q.2)) hq'.2 hq.2 h
      obtain rfl : q' = _ := h0
      have h1 := hq.1
      have h2 := hq'.1
      have key : ∀ b : Bool, (if b then e.succ else e.castSucc) = v → q.1 = (if b then 1 else 0) →
          ∃ b : Bool, (if b then e.succ else e.castSucc) = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
            graph.strip 0 (2 / 3 * e + 1 / 3 * (if b then 1 else 0), s) =
              graph.strip 0 (2 / 3 * e + 1 / 3 * q.1, q.2) := fun b hb hq1 =>
        ⟨b, hb, q.2, hq.2, by rw [hq1]⟩
      fin_cases e <;> fin_cases v <;> simp [chainRange] at h1 h2 <;>
        first
          | exact key false rfl (by simp; linarith [h1.1, h1.2, h2.1, h2.2])
          | exact key true rfl (by simp; linarith [h1.1, h1.2, h2.1, h2.2])
          | (exfalso; linarith [h1.1, h1.2, h2.1, h2.2])
    · rintro ⟨b, rfl, s, hs, rfl⟩
      refine ⟨⟨(if b then 1 else 0, s), ⟨by cases b <;> simp, hs⟩, rfl⟩, _, ⟨?_, hs⟩, rfl⟩
      fin_cases e <;> cases b
      · show _ ∈ Icc (-1 : ℝ) 0
        norm_num
      · show _ ∈ Icc (1 / 3 : ℝ) (2 / 3)
        norm_num
      · show _ ∈ Icc (1 / 3 : ℝ) (2 / 3)
        norm_num
      · show _ ∈ Icc (1 : ℝ) 2
        norm_num

/-- The numbers of half-edges of the three vertices. -/
theorem card_halfEdges_chain (v : Fin 3) : (chain.halfEdges v).card = ![1, 2, 1] v := by
  simp only [Skein.StripGraph.halfEdges, chain]
  revert v
  decide

/-- Cutting the edge does not change the support. -/
theorem support_chain : chain.support = graph.support := by
  rw [support_graph]
  ext x
  simp only [Skein.StripGraph.support, mem_union, mem_iUnion]
  constructor
  · rintro (⟨v, q, hq, rfl⟩ | ⟨e, q, hq, rfl⟩)
    · refine ⟨q, ⟨?_, hq.2⟩, rfl⟩
      have h1 := hq.1
      fin_cases v <;> simp [chainRange] at h1 <;> constructor <;> linarith [h1.1, h1.2]
    · refine ⟨(2 / 3 * (e : ℝ) + 1 / 3 * q.1, q.2), ⟨?_, hq.2⟩, rfl⟩
      have h1 := hq.1
      fin_cases e <;> simp <;> constructor <;> linarith [h1.1, h1.2]
  · rintro ⟨q, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    rcases le_total q.1 0 with h | h
    · exact Or.inl ⟨0, q, ⟨⟨h1, h⟩, h3⟩, rfl⟩
    rcases le_total 1 q.1 with h' | h'
    · exact Or.inl ⟨2, q, ⟨⟨h', h2⟩, h3⟩, rfl⟩
    rcases le_total q.1 (1 / 3) with h4 | h4
    · refine Or.inr ⟨0, (3 * q.1, q.2), ⟨⟨by linarith, by linarith⟩, h3⟩, congrArg sheet ?_⟩
      ext <;> simp
    rcases le_total q.1 (2 / 3) with h5 | h5
    · exact Or.inl ⟨1, q, ⟨⟨h4, h5⟩, h3⟩, rfl⟩
    · refine Or.inr ⟨1, (3 * q.1 - 2, q.2), ⟨⟨by linarith, by linarith⟩, h3⟩,
        congrArg sheet (Prod.ext ?_ rfl)⟩
      simp
      ring

/-- The surface of the graph cut off at its points does not grow. -/
theorem pointSurface_chain_subset : chain.pointSurface ⊆ graph.pointSurface := by
  rw [pointSurface_graph]
  rintro x (hx | hx)
  · obtain ⟨v, hv, q, hq, rfl⟩ := mem_iUnion₂.1 hx
    refine ⟨q, ⟨?_, hq.2⟩, rfl⟩
    rw [card_halfEdges_chain] at hv
    have h1 := hq.1
    fin_cases v <;> simp [chainRange] at hv h1
    constructor <;> linarith [h1.1, h1.2]
  · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 hx
    refine ⟨(2 / 3 * (e : ℝ) + 1 / 3 * q.1, q.2), ⟨?_, hq.2⟩, rfl⟩
    have h1 := hq.1
    fin_cases e <;> simp <;> constructor <;> linarith [h1.1, h1.2]

end FurtherTheorems.GraphLikeBasis.BallArc
