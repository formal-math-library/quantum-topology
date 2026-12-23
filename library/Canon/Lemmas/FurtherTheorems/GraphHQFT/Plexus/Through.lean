/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Tetrahedron
import Canon.Lemmas.Triangulation.SimplexLocalHomology
import Canon.Triangulation.TwistedBoundary

/-!
# Paths through the simplices of a triangulation

A path through the inside of a top simplex of a triangulation is the image of a path in the standard
simplex.

## Main results

* `TriangulationB.Simplex.exists_toSingular_eq`: the coordinates of inner points.
* `TriangulationB.Simplex.exists_path_toSingular`: the path in the standard simplex.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace TriangulationB.Simplex

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {d : ℕ} (s : T.Simplex d)

variable {s} in
theorem exists_vertex_eq {v : Fin T.numVertices} (hv : v ∈ s.1) : ∃ i, s.vertex i = v := by
  have := (Finset.range_orderEmbOfFin s.1 s.2.2).symm ▸ Finset.mem_coe.2 hv
  exact this

theorem toSingular_vertex (i : Fin (d + 1)) :
    s.toSingular (stdSimplex.vertex i) = T.vertex (s.vertex i) := by
  refine congrArg T.toHomeomorph (Subtype.ext ?_)
  change (stdSimplex.map s.vertex (stdSimplex.vertex i) : Fin T.numVertices → ℝ) = _
  rw [stdSimplex.map_vertex, stdSimplex.vertex_coe]
  exact (AbstractSimplicialComplex.coe_vertex _ _).symm

/-- The coordinates of a point of a simplex in the triangulated space. -/
theorem symm_toSingular (y : stdSimplex ℝ (Fin (d + 1))) (i : Fin (d + 1)) :
    (T.toHomeomorph.symm (s.toSingular y)).1 (s.vertex i) = y i := by
  have h : T.toHomeomorph.symm (s.toSingular y) = ⟨stdSimplex.map s.vertex y, _⟩ :=
    T.toHomeomorph.symm_apply_apply _
  rw [h]
  exact s.map_vertex_apply y i

variable {s} in
/-- The coordinates at other vertices vanish. -/
theorem exists_vertex_eq_of_pos {y : stdSimplex ℝ (Fin (d + 1))} {v : Fin T.numVertices}
    (h : 0 < (T.toHomeomorph.symm (s.toSingular y)).1 v) : ∃ i, s.vertex i = v ∧ 0 < y i := by
  have hv : v ∈ s.1 := by
    by_contra hn
    have hz : (T.toHomeomorph.symm (s.toSingular y)).1 v = stdSimplex.map s.vertex y v :=
      congrFun (congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)) v
    rw [hz, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at h
    refine h.ne' (Finset.sum_eq_zero fun i hi => (hn ?_).elim)
    rw [← (Finset.mem_filter.1 hi).2]
    exact Finset.orderEmbOfFin_mem _ _ i
  obtain ⟨i, rfl⟩ := exists_vertex_eq hv
  exact ⟨i, rfl, s.symm_toSingular y i ▸ h⟩

/-- **The inner points** of a top simplex. -/
theorem exists_toSingular_eq (hdim : ∀ f ∈ T.faces, f.card ≤ d + 1) {x : M}
    (hx : ∀ v ∈ s.1, 0 < (T.toHomeomorph.symm x).1 v) :
    ∃ y, (∀ i, 0 < y i) ∧ s.toSingular y = x := by
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm x).2
  have hsf : s.1 ⊆ f := fun v hv => by
    by_contra h
    exact (hx v hv).ne' (hxf.2 v h)
  have h : s.1 = f := Finset.eq_of_subset_of_card_le hsf ((hdim f hf).trans s.2.2.ge)
  obtain ⟨y, hy⟩ := s.mem_range_toSingular (y := T.toHomeomorph.symm x) (h ▸ hxf)
  rw [T.toHomeomorph.apply_symm_apply] at hy
  refine ⟨y, fun i => ?_, hy⟩
  rw [← s.symm_toSingular, hy]
  exact hx _ (Finset.orderEmbOfFin_mem _ _ i)

/-- **Paths through a top simplex** are images of paths in the standard simplex. -/
theorem exists_path_toSingular (hdim : ∀ f ∈ T.faces, f.card ≤ d + 1)
    {a b : stdSimplex ℝ (Fin (d + 1))} (δ : Path (s.toSingular a) (s.toSingular b))
    (hδ : ∀ t ∈ Ioo (0 : I) 1, ∀ v ∈ s.1, 0 < (T.toHomeomorph.symm (δ t)).1 v) :
    ∃ p : Path a b, (∀ t, s.toSingular (p t) = δ t) ∧ ∀ t ∈ Ioo (0 : I) 1, ∀ i, 0 < p t i := by
  have h : ∀ t, δ t ∈ range s.toSingular := fun t => by
    by_cases ht : t ∈ Ioo (0 : I) 1
    · obtain ⟨y, -, hy⟩ := s.exists_toSingular_eq hdim (hδ t ht)
      exact ⟨y, hy⟩
    · have : t = 0 ∨ t = 1 := by
        rcases t.2.1.eq_or_lt with h | h
        · exact Or.inl (Subtype.ext h.symm)
        · exact Or.inr (Subtype.ext (t.2.2.eq_of_not_lt fun h' => ht ⟨h, h'⟩))
      rcases this with rfl | rfl
      · exact ⟨a, δ.source.symm⟩
      · exact ⟨b, δ.target.symm⟩
  have hemb := s.isEmbedding_toSingular
  choose p hp using h
  have hc : Continuous p := hemb.continuous_iff.2 (by
    rw [show s.toSingular ∘ p = δ from funext hp]
    exact δ.continuous)
  refine ⟨⟨⟨p, hc⟩, hemb.injective ((hp 0).trans δ.source), hemb.injective ((hp 1).trans δ.target)⟩,
    hp, fun t ht i => ?_⟩
  rw [← s.symm_toSingular]
  change 0 < (T.toHomeomorph.symm (s.toSingular (p t))).1 _
  rw [hp]
  exact hδ t ht _ (Finset.orderEmbOfFin_mem _ _ i)

end TriangulationB.Simplex
