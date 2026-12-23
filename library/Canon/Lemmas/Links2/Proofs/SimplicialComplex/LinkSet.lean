/-
The link of a set of vertices in barycentric coordinates is the polyhedron of the official link.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.SolidTori
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The link in barycentric coordinates

The proofs take the link of a set `s` of vertices of a finite complex as a set of points, given by
their barycentric coordinates.  It is the polyhedron of the official link
`PreAbstractSimplicialComplex.link`: the linear isomorphism from the finitely supported functions on
the vertices to all functions takes the standard realisation of that link onto it.

## Main results

* `Published2.Links.SimplicialComplex.image_link_realization_space`
-/

open Geometry.SimplicialComplex

namespace Published2.Links.SimplicialComplex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every complex on a finite vertex set and every set `s` of vertices, the polyhedron of the
official link of `s` is the link of `s` in the sense of the proofs. -/
theorem image_link_realization_space (K : AbstractSimplicialComplex V) (s : Finset V) :
    Finsupp.linearEquivFunOnFinite ℝ ℝ V ''
        (K.toPreAbstractSimplicialComplex.link s).realization.space =
      Canon.CraneYetter.linkSet K s := by
  ext x
  rw [← (Finsupp.linearEquivFunOnFinite ℝ ℝ V).apply_symm_apply x,
    (Finsupp.linearEquivFunOnFinite ℝ ℝ V).injective.mem_set_image, mem_space_onFinsupp]
  generalize (Finsupp.linearEquivFunOnFinite ℝ ℝ V).symm x = w
  have hsum {t : Finset V} (ht : ∀ v, v ∉ t → w v = 0) : ∑ v ∈ t, w v = ∑ v, w v :=
    Finset.sum_subset (Finset.subset_univ t) fun v _ => ht v
  constructor
  · rintro ⟨t, ⟨-, hd, ht⟩, h0, h1, hw⟩
    exact ⟨⟨h0, (hsum hw).symm.trans h1⟩, fun v hv => hw v (Finset.disjoint_right.1 hd hv),
      t ∪ s, ht, Finset.subset_union_right,
      fun v hv => hw v fun h => hv (Finset.mem_union_left s h)⟩
  · rintro ⟨⟨h0, h1⟩, hs, f, hf, hsf, hw⟩
    have ht (v : V) (hv : v ∉ f \ s) : w v = 0 := by
      by_cases h : v ∈ s
      · exact hs v h
      · exact hw v fun hf => hv (Finset.mem_sdiff.2 ⟨hf, h⟩)
    refine ⟨f \ s, ⟨?_, Finset.sdiff_disjoint, ?_⟩, h0, (hsum ht).trans h1, ht⟩
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact zero_ne_one
        ((Finset.sum_eq_zero fun v _ => ht v (h ▸ Finset.notMem_empty v)).symm.trans h1)
    · rwa [Finset.sdiff_union_of_subset hsf]

end Published2.Links.SimplicialComplex
