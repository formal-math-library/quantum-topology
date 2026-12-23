/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionDefs
import Canon.Lemmas.FurtherTheorems.SLnInjective.TopPart
import Canon.Lemmas.Skein.SLnSkein.VertexCount

/-!
# Webs in standard position agree outside the upper parts of the faces

The part of a web in standard position near the edges of the triangulation is determined by the
directions of the strands at the ports and the list of the vertices.

## Main results

* `FurtherTheorems.SLnInjective.IsPlaced.agreeOutside`: two webs in standard position with the same
  strands and vertices agree outside the upper parts of the faces.
-/

open scoped Manifold ContDiff
open Set Skein Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S} {ε : F → Fin 3 → ℝ}
  {w : F → Fin 3 → List Bool} {v : F → List Bool} {W W' : FramedWeb (𝓡∂ 2) S n}

/-- A point of the surface is in an open face, on the boundary or on an interior edge. -/
theorem IsFaceCharts.mem_face_or_mem_edge (hk : IsFaceCharts o lam κ) (s : S) :
    (∃ f q, 0 < q 0 ∧ κ f q = s) ∨ s ∈ (𝓡∂ 2).boundary S ∨ s ∈ lam.interiorEdgeSet := by
  obtain ⟨f, x, rfl⟩ := lam.exists_faceMap_eq s
  by_cases hx : ∀ i, 0 < (x : Fin 3 → ℝ) i
  · obtain ⟨q, hq, h⟩ := (hk.image_eq f).symm.subset ⟨x, hx, rfl⟩
    exact Or.inl ⟨f, q, hq, h⟩
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have h0 : (x : Fin 3 → ℝ) (i + 1 + 2) = 0 := by
      rw [show i + 1 + 2 = i by fin_cases i <;> rfl]
      exact le_antisymm hi (x.2.1.1 i)
    have hmem := lam.faceMap_mem_edgeSet (f := f) h0
    by_cases hb : lam.IsBoundaryEdge (lam.side f (i + 1))
    · refine Or.inr (Or.inl ?_)
      rw [lam.boundary_eq_iUnion_edgeSet]
      exact mem_biUnion (show _ ∈ {e | lam.IsBoundaryEdge e} from hb) hmem
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨⟨_, hb⟩, hmem⟩))

/-- Outside the upper parts of the faces a point of a web in standard position has a neighbourhood
in which the other web is the same. -/
theorem IsPlaced.exists_mem_and_inter_eq (hk : IsFaceCharts o lam κ)
    (h : IsPlaced lam κ ε w v W) (h' : IsPlaced lam κ ε w v W') {p : S × ℝ} (hp : p ∈ W.carrier)
    (hpB : p ∉ ⋃ f, thickChart (κ f) (ε f) '' {q | 1 / 8 ≤ q 0}) :
    ∃ B, p ∈ B ∧ W.frames ∩ pairsOver B = W'.frames ∩ pairsOver B ∧
      (p ∈ W.vertices → p ∈ W'.vertices) := by
  rcases hk.mem_face_or_mem_edge p.1 with ⟨f, q, hq, hqp⟩ | hb | hi
  · have hpq : thickChart (κ f) (ε f) !₂[q 0, q 1, p.2 - heightTilt (ε f) (q 1)] = p := by
      refine Prod.ext ?_ (by simp [thickChart])
      rw [← hqp]
      exact congrArg (κ f) (by ext i; fin_cases i <;> rfl)
    have hq' : q 0 < 1 / 8 := by
      by_contra hc
      exact hpB (mem_iUnion.2 ⟨f, _, not_lt.1 hc, hpq⟩)
    have hmem : p ∈ thickChart (κ f) (ε f) '' {p | p 0 ∈ Ioo (0 : ℝ) (3 / 16)} :=
      ⟨_, ⟨hq, hq'.trans (by norm_num)⟩, hpq⟩
    refine ⟨_, hmem, (h.bottom f).1.trans (h'.bottom f).1.symm, fun hv => ?_⟩
    exact (((h.bottom f).2.1.trans (h'.bottom f).2.1.symm).subset ⟨hv, hmem⟩).1
  · obtain ⟨f, k, hfk, s, hs, hsp⟩ := h.boundary.ends p hp hb
    have hmem : p ∈ halfThickChart (κ f) (ε f) '' {p | p.1.1 ∈ portWindow k (3 / 16)} := by
      refine ⟨(⟨!₂[0, portPlace k + s], le_rfl⟩, p.2 - heightTilt (ε f) (portPlace k + s)), ?_,
        Prod.ext hsp.symm (by simp [halfThickChart])⟩
      exact ⟨by simp, by simpa using abs_lt.2 hs⟩
    refine ⟨_, hmem, (h.boundary.picture f k hfk).trans (h'.boundary.picture f k hfk).symm,
      fun hv => ?_⟩
    obtain ⟨nC, nE, c, e, s, -, -, hv', -⟩ := W.exists_param
    rw [hv'] at hv
    exact absurd hb (disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) hv.1)
  · obtain ⟨f, k, hfk, s, hs, hsp⟩ := h.interior.crossings p hp hi
    have hpq : thickChart (κ f) (ε f)
        !₂[0, portPlace k + s, p.2 - heightTilt (ε f) (portPlace k + s)] = p :=
      Prod.ext hsp.symm (by simp [thickChart])
    have hmem : p ∈ thickChart (κ f) (ε f) '' {p | !₂[p 0, p 1] ∈ portWindow k (3 / 16)} := by
      exact ⟨_, ⟨by simp, by simpa using abs_lt.2 hs⟩, hpq⟩
    refine ⟨_, hmem, (h.interior.picture f k hfk).1.trans (h'.interior.picture f k hfk).1.symm,
      fun hv => ?_⟩
    exact (((h.interior.picture f k hfk).2.1.trans
      (h'.interior.picture f k hfk).2.1.symm).subset ⟨hv, hmem⟩).1

/-- **The part of a web in standard position near the edges is determined by its strands and
vertices.**  Two webs in standard position with the same directions of the strands at the ports
and the same vertices, with the highest state at all end points, agree outside the upper parts of
the faces. -/
theorem IsPlaced.agreeOutside (hk : IsFaceCharts o lam κ) (h : IsPlaced lam κ ε w v W)
    (h' : IsPlaced lam κ ε w v W') (hs : HasHighestStates W) (hs' : HasHighestStates W') :
    FramedWeb.AgreeOutside (⋃ f, thickChart (κ f) (ε f) '' {p | 1 / 8 ≤ p 0}) W W' := by
  have key : ∀ {W W' : FramedWeb (𝓡∂ 2) S n}, IsPlaced lam κ ε w v W → IsPlaced lam κ ε w v W' →
      HasHighestStates W → HasHighestStates W' →
      W.frames \ pairsOver (⋃ f, thickChart (κ f) (ε f) '' {p | 1 / 8 ≤ p 0}) ⊆ W'.frames ∧
      W.vertices \ (⋃ f, thickChart (κ f) (ε f) '' {p | 1 / 8 ≤ p 0}) ⊆ W'.vertices ∧
      ∀ k, W.states k \ (⋃ f, thickChart (κ f) (ε f) '' {p | 1 / 8 ≤ p 0}) ⊆ W'.states k := by
    intro W W' h h' hs hs'
    have hfr : W.frames \ pairsOver (⋃ f, thickChart (κ f) (ε f) '' {p | 1 / 8 ≤ p 0}) ⊆
        W'.frames := fun x hx => by
      obtain ⟨B, hB, hfr, -⟩ := h.exists_mem_and_inter_eq hk h' (mem_image_of_mem _ hx.1) hx.2
      exact (hfr.subset ⟨hx.1, hB⟩).1
    refine ⟨hfr, fun p hp => ?_, fun k p hp => ?_⟩
    · obtain ⟨-, -, -, hv⟩ :=
        h.exists_mem_and_inter_eq hk h' (W.vertices_subset_carrier hp.1) hp.2
      exact hv hp.1
    · obtain ⟨⟨x, hx, rfl⟩, hb⟩ := W.states_subset hp.1
      obtain ⟨l, hl, -⟩ := W'.existsUnique_states (mem_image_of_mem _ (hfr ⟨hx, hp.2⟩)) hb
      have hk' : (k : ℕ) + 1 = n := by_contra fun hc => (hs k hc).subset hp.1
      have hl' : (l : ℕ) + 1 = n := by_contra fun hc => (hs' l hc).subset hl
      rwa [show k = l from Fin.ext (by omega)]
  obtain ⟨h₁, h₂, h₃⟩ := key h h' hs hs'
  obtain ⟨h₁', h₂', h₃'⟩ := key h' h hs' hs
  exact ⟨Subset.antisymm (fun x hx => ⟨h₁ hx, hx.2⟩) fun x hx => ⟨h₁' hx, hx.2⟩,
    Subset.antisymm (fun x hx => ⟨h₂ hx, hx.2⟩) fun x hx => ⟨h₂' hx, hx.2⟩, fun k =>
      Subset.antisymm (fun x hx => ⟨h₃ k hx, hx.2⟩) fun x hx => ⟨h₃' k hx, hx.2⟩⟩

end FurtherTheorems.SLnInjective
