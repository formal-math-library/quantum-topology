/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Exterior.SmoothModel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Region

/-!
# Exteriors of graphs are regular regions

A region that is the complement of the interior of a closed set, with triangles that are a closed
pattern on its boundary, is regular if the complement has half-space charts at the points of the
set, and the graph of the region lies in the set and misses the vertices.  The exterior of a cut
graph is an example.

## Main results

* `FurtherTheorems.GraphHQFT.Region.isRegular_of_compl_interior`
* `FurtherTheorems.GraphHQFT.CutGraph.isRegular`
-/

open Set FieldTheoryResults.DeltaSurface
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

universe v'

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}

/-- The points outside the interior of a set that are neither on the set nor on the boundary of the
manifold. -/
theorem compl_interior_diff {W : HQFT.Cobordism.{0} 2} (A : Set W.W) :
    (interior A)ᶜ \ ((interior A)ᶜ ∩ (A ∪ (𝓡∂ (2 + 1)).boundary W.W)) =
      Aᶜ ∩ (𝓡∂ (2 + 1)).interior W.W := by
  rw [sdiff_self_inter, ← ModelWithCorners.compl_boundary]
  ext q
  constructor
  · exact fun h => ⟨fun h' => h.2 (Or.inl h'), fun h' => h.2 (Or.inr h')⟩
  · exact fun h => ⟨fun h' => h.1 (interior_subset h'), fun h' => h'.elim h.1 h.2⟩

/-- **Exteriors are regular regions.** -/
theorem Region.isRegular_of_compl_interior {A : Set P.around.W} (hA : IsClosed A)
    (h : ∀ x : ↥(interior A)ᶜ, (x : P.around.W) ∈ A → x ∈ TopManifold.boundary 3 ↥(interior A)ᶜ)
    (hc : P.carrier = (interior A)ᶜ)
    (hr : P.rim = (interior A)ᶜ ∩ (A ∪ (𝓡∂ (2 + 1)).boundary P.around.W))
    (hp : ∃ (n : ℕ) (e : Fin n ≃ P.Index) (positive : Fin n → Bool)
      (mate : Fin n × Fin 3 → Fin n × Fin 3),
      IsClosedPattern (fun i => P.rimFace (e i)) positive mate)
    (hg : P.graph ⊆ A) (hv : ∀ i l, P.face i (stdSimplex.vertex l) ∉ P.graph) :
    P.IsRegular where
  nonempty_model := by
    obtain ⟨V, place, h₁, h₂, h₃, h₄, h₅⟩ := exists_smoothModel_compl_interior hA h
    exact ⟨⟨V, h₁, place, h₂, h₃.trans hc.symm, h₄.trans hr.symm, h₅⟩⟩
  isClosedPattern := hp
  inner_subset := by
    rw [hc, hr, compl_interior_diff]
    exact inter_subset_right
  isOpen_inner := by
    rw [hc, hr, compl_interior_diff]
    exact hA.isOpen_compl.inter ((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0))
  graph_inter_subset q hq := by
    rw [hr]
    exact ⟨hc ▸ hq.2, Or.inl (hg hq.1)⟩
  vertex_notMem := hv

/-- **Exteriors of cut graphs are regular regions.** -/
theorem CutGraph.isRegular (Γ : CutGraph P.around) (hc : P.carrier = Γ.exterior)
    (hr : P.rim = Γ.exterior ∩ (Γ.body ∪ (𝓡∂ (2 + 1)).boundary P.around.W))
    (hp : ∃ (n : ℕ) (e : Fin n ≃ P.Index) (positive : Fin n → Bool)
      (mate : Fin n × Fin 3 → Fin n × Fin 3),
      IsClosedPattern (fun i => P.rimFace (e i)) positive mate)
    (hg : P.graph ⊆ Γ.body) (hv : ∀ i l, P.face i (stdSimplex.vertex l) ∉ P.graph) :
    P.IsRegular :=
  Region.isRegular_of_compl_interior Γ.isCompact_body.isClosed Γ.mem_boundary_of_mem_body hc hr hp
    hg hv

end FurtherTheorems.GraphHQFT

end
