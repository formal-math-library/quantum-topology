/-
Closed foams in space as simple polyhedra with orientations and thicknesses.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamInSpace
import Canon.Lemmas.LinkPoly.FoamEvaluation.Proofs.SimplePolyhedron

/-!
# Closed foams in space

A closed foam in space is a simple polyhedron with orientations and thicknesses of its facets.  With
any triangulation of the polyhedron it is a foam in the sense of `GlFoam.Foam`.

## Main results

* `GlFoam.IsTriangulation.exists_isEmbedded`: closed foams in space.
-/

open Geometry

namespace GlFoam.IsTriangulation

open Triangulation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ} {L : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)}

/-- **Every closed foam in space is a closed foam.**  Let a simple polyhedron in space be
triangulated.  Let its triangles be oriented coherently across regular edges, and one against the
two others at every binding, and let `θ` be thicknesses of the facets for which this one is as thick
as the others together.  Then these are the data of a closed foam that lies in space, with the
cyclic orders of the left-hand rule. -/
theorem exists_isEmbedded (h : IsTriangulation L vertex id) (hL : IsSimpleSpine L.space)
    (htri : Function.Injective fun t => Set.range (vertex t))
    (hregular : ∀ s s', s ≠ s' → edge vertex s' = edge vertex s → IsRegular vertex s →
      tail vertex s' = head vertex s)
    (hbinding : ∀ s, IsBinding vertex s → ∃ a, edge vertex a = edge vertex s ∧
      ∀ b, edge vertex b = edge vertex s → b ≠ a → tail vertex b ≠ tail vertex a)
    {θ : Fin T → ℕ} (hpos : ∀ t, 0 < θ t) (hfacet : ∀ t t', RegularAdj vertex t t' → θ t = θ t')
    (hflow : ∀ a b c, b ≠ c → edge vertex b = edge vertex a → edge vertex c = edge vertex a →
      tail vertex b ≠ tail vertex a → tail vertex c ≠ tail vertex a → θ a.1 = θ b.1 + θ c.1) :
    ∃ (F : Foam ((ℝ × ℝ) × ℝ)) (h : F.numTriangles = T), F.IsClosed ∧ F.IsEmbedded id ∧
      (∀ t, F.vertex t = vertex (t.cast h)) ∧ ∀ t, F.thickness (F.facet t) = θ (t.cast h) := by
  have hlink := (h.isSimpleSpine_iff.1 hL).2
  have hmem (t) : ∃ s ∈ L.faces, (s : Set ((ℝ × ℝ) × ℝ)) = Set.range (vertex t) := by
    obtain ⟨s, hs⟩ := (Set.finite_range (vertex t)).exists_finset_coe
    exact ⟨s, (h.mem_faces_iff s).2
      ⟨by simpa [← Finset.coe_nonempty, hs] using Set.range_nonempty _, t, hs.le⟩, hs⟩
  have hind (t) : AffineIndependent ℝ (vertex t) := by
    obtain ⟨s, hs, hst⟩ := hmem t
    have hi : ∀ i, vertex t i ∈ s := fun i => by
      rw [← Finset.mem_coe, hst]
      exact ⟨i, rfl⟩
    exact (L.indep hs).comp_embedding ⟨fun i => ⟨vertex t i, hi i⟩, fun i j hij =>
      h.vertex_injective t (congrArg Subtype.val hij)⟩
  have hmeet (t t') : convexHull ℝ (Set.range (vertex t)) ∩ convexHull ℝ (Set.range (vertex t')) ⊆
      convexHull ℝ (Set.range (vertex t) ∩ Set.range (vertex t')) := by
    obtain ⟨s, hs, hst⟩ := hmem t
    obtain ⟨s', hs', hst'⟩ := hmem t'
    rw [← hst, ← hst']
    exact L.inter_subset_convexHull hs hs'
  obtain ⟨F, hF, h1, h2, h3⟩ := Foam.exists_isEmbedded_of_polyhedron hind hmeet htri
    (fun v hv => .inl (hlink v hv)) hregular hbinding hpos hfacet hflow
  refine ⟨F, hF, F.isClosed_iff_links.2 ?_, h1, h2, h3⟩
  subst hF
  obtain rfl : F.vertex = vertex := funext h2
  exact hlink

end GlFoam.IsTriangulation
