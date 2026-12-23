/-
The sign cells of finitely many affine functions and the simplicial complex of their chains are the
official ones.
-/
import Canon.Lemmas.Port.Manifold.PL.SignComplex
import Canon.Published2.Arrangement.Derived

/-!
# Sign vectors, sign-closed sets and the complex of the sign cells

The proofs about polyhedra triangulate a set cut out by finitely many continuous affine functions:
they compare the sign vectors of points, take the vertices of the cells, and span a simplicial
complex by the means of the vertices of the cells of a chain.  Each of these notions is the official
one for the arrangement of the affine functions.

## Main statements

* `Published2.Links.Arrangement.signVector_eq`, `isSignFace_iff`: sign vectors and their faces.
* `Published2.Links.Arrangement.isSignClosed_iff`: sign-closed sets are the subcomplexes.
* `Published2.Links.Arrangement.signVertices_eq`: the vertices of a cell.
* `Published2.Links.Arrangement.signComplex_eq`: the complex of the cells is the derived
  subdivision.
-/

namespace Published2.Links.Arrangement

open Published2.Arrangement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The functions of a finite set of continuous affine functions, as a family of affine functions
indexed by the set. -/
def functions (L : Finset (E →ᴬ[ℝ] ℝ)) (ℓ : L) : E →ᵃ[ℝ] ℝ :=
  (ℓ.1 : E →ᵃ[ℝ] ℝ)

/-- The sign vector of a point for a finite set of continuous affine functions is the official sign
vector for the family of these functions. -/
theorem signVector_eq (L : Finset (E →ᴬ[ℝ] ℝ)) (x : E) :
    Port.signVector L x = signVector (functions L) x :=
  rfl

/-- The face relation between sign vectors used for polyhedra is the official one, for all sign
vectors. -/
theorem isSignFace_iff {ι : Type*} (σ τ : ι → SignType) : Port.IsSignFace σ τ ↔ IsFace σ τ :=
  forall_congr' fun _ => or_iff_not_imp_left

/-- A set is closed for the cells of finitely many continuous affine functions exactly when it is a
subcomplex of the official decomposition into cells. -/
theorem isSignClosed_iff (L : Finset (E →ᴬ[ℝ] ℝ)) (U : Set E) :
    Port.IsSignClosed L U ↔ IsSubcomplex (functions L) U :=
  forall₂_congr fun _ _ => forall_congr' fun _ => imp_congr (isSignFace_iff _ _) Iff.rfl

/-- The vertices of the closed cell of a point are the official ones. -/
theorem signVertices_eq (L : Finset (E →ᴬ[ℝ] ℝ)) (x : E) :
    Port.signVertices L x = vertices (functions L) x := by
  ext v
  refine and_congr (isSignFace_iff _ _) ⟨fun h => ?_, fun h z hz => ?_⟩
  · exact Set.Subset.antisymm (fun z hz => h z hz) (Set.singleton_subset_iff.2 rfl)
  · exact (h ▸ (show z ∈ {y | signVector (functions L) y = signVector (functions L) v} from hz) :
      z ∈ ({v} : Set E))

/-- The point chosen in each cell, given by its sign vector: the mean of the vertices of the
cell. -/
noncomputable def centre (L : Finset (E →ᴬ[ℝ] ℝ)) : (L → SignType) → E :=
  Function.extend (signVector (functions L)) (Port.cellCentre L) 0

/-- The point chosen in the cell of a point is the mean of the vertices of this cell. -/
theorem centre_signVector (L : Finset (E →ᴬ[ℝ] ℝ)) (x : E) :
    centre L (signVector (functions L) x) = Port.cellCentre L x :=
  Function.FactorsThrough.extend_apply (fun _ _ h => Port.cellCentre_congr h) 0 x

/-- For all finite sets of continuous affine functions and all sets `U`, the complex of the cells in
`U` is the official derived subdivision of the set of those points of `U` which are the mean of the
vertices of their cell. -/
theorem signComplex_eq_of_centres (L : Finset (E →ᴬ[ℝ] ℝ)) (U : Set E) :
    Port.signComplex L U =
      derivedSubdivision (functions L) {x ∈ U | Port.cellCentre L x = x} (centre L)
        fun x hx => by rw [centre_signVector, hx.2] := by
  refine Geometry.SimplicialComplex.ext ?_
  ext s
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun v _ => ?_) ?_)
  · refine ⟨fun h => ⟨v, h, (centre_signVector L v).trans h.2⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    rwa [centre_signVector, hx.2]
  · refine ⟨fun h u hu v hv _ => ?_, fun h u hu v hv => ?_⟩
    · exact (h u hu v hv).imp (isSignFace_iff _ _).1 (isSignFace_iff _ _).1
    · obtain rfl | huv := eq_or_ne u v
      · exact Or.inl (Port.IsSignFace.refl _)
      · exact (h hu hv huv).imp (isSignFace_iff _ _).2 (isSignFace_iff _ _).2

/-- For a bounded set `U` which is closed for the cells, the complex of the cells in `U` is the
official derived subdivision of `U`, where the point chosen in each cell is the mean of its
vertices. -/
theorem signComplex_eq {L : Finset (E →ᴬ[ℝ] ℝ)} {U : Set E} (hU : Port.IsSignClosed L U)
    (hb : Bornology.IsBounded U) :
    Port.signComplex L U =
      derivedSubdivision (functions L) U (centre L)
        fun x hx => by rw [centre_signVector]; exact hU.signVector_cellCentre hb hx := by
  rw [signComplex_eq_of_centres]
  refine Geometry.SimplicialComplex.ext ?_
  ext s
  refine and_congr Iff.rfl (and_congr (forall₂_congr fun v _ => ?_) Iff.rfl)
  refine ⟨fun ⟨x, hx, h⟩ => ⟨x, hx.1, h⟩, fun ⟨x, hx, h⟩ => ?_⟩
  have hv : signVector (functions L) v = signVector (functions L) x := by
    rw [← h, centre_signVector]
    exact hU.signVector_cellCentre hb hx
  refine ⟨v, ⟨hU x hx v ((isSignFace_iff _ _).2 ?_), ?_⟩, hv ▸ h⟩
  · exact fun i _ => congrFun hv i
  · rw [← centre_signVector, hv, h]

end Published2.Links.Arrangement
