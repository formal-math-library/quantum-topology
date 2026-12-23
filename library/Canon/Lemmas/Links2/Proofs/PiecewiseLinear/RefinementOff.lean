import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Punctured
import Canon.Published2.RelativeSubdivision
import Canon.Published2.Subcomplex

/-!
# Subdivisions away from some vertices

For a finite set `V` of points, the proofs use finite subdivisions `K'` of a complex `K` that have
the points of `V` as vertices and keep the faces of `K` without a vertex in `V`. Officially these
are the subdivisions relative to the subcomplex of these faces.

## Main definitions

* `Published2.Links.PiecewiseLinear.facesOff K V`: the subcomplex of the faces of `K` without a
  vertex in `V`.

## Main results

* `Published2.Links.PiecewiseLinear.isRefinementOff_iff`: the two notions of a subdivision agree.
* `Published2.Links.PiecewiseLinear.facesOff_eq_simplicesIn`: the subcomplex in official terms.
-/

open Geometry Geometry.SimplicialComplex
open Canon.Ends (IsRefinementOff)

namespace Published2.Links.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K K' : SimplicialComplex ℝ E}
  {V : Finset E}

/-- The subcomplex of the faces of `K` that have no vertex in `V`. -/
def facesOff (K : SimplicialComplex ℝ E) (V : Finset E) : SimplicialComplex ℝ E where
  faces := {t ∈ K.faces | Disjoint t V}
  isRelLowerSet_faces _ ht := ⟨K.nonempty_of_mem_faces ht.1, fun _ hs hne =>
    ⟨K.down_closed ht.1 hs hne, Finset.disjoint_of_subset_left hs ht.2⟩⟩
  indep ht := K.indep ht.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- **Subdivisions away from `V` are relative subdivisions.** In the proofs `K'` refines `K` off `V`
exactly if it is a finite complex with the points of `V` as vertices and it is officially a
subdivision of `K` relative to the faces without a vertex in `V`. -/
theorem isRefinementOff_iff : IsRefinementOff V K K' ↔
    K'.faces.Finite ∧ (∀ v ∈ V, {v} ∈ K'.faces) ∧
      RelativeSubdivision.IsSubdivisionRel K' K (facesOff K V) :=
  ⟨fun h => ⟨h.finite, h.vertex, ⟨h.space_eq, h.exists_face, fun _ _ =>
    h.finite.subset (Set.sep_subset _ _)⟩, fun _ ht => ht.1, fun _ ht => h.mem_faces _ ht.1 ht.2⟩,
    fun ⟨h₁, h₂, h₃, _, h₄⟩ => ⟨h₁, h₂, h₃.1, h₃.2.1, fun _ ht hd => h₄ ⟨ht, hd⟩⟩⟩

/-- If the points of `V` are vertices of `K`, the faces without a vertex in `V` are officially the
simplices of `K` in the complement of `V`. -/
theorem facesOff_eq_simplicesIn (hV : ∀ v ∈ V, {v} ∈ K.faces) :
    facesOff K V = Subcomplex.simplicesIn K (V : Set E)ᶜ := by
  ext t
  refine and_congr_right fun ht => ⟨fun h x hx hxV => ?_, fun h => ?_⟩
  · exact Finset.disjoint_left.1 h (mem_of_singleton_mem_faces (hV x hxV) ht hx) hxV
  · exact Finset.disjoint_left.2 fun x hx hxV => h (subset_convexHull ℝ _ hx) hxV

end Published2.Links.PiecewiseLinear
