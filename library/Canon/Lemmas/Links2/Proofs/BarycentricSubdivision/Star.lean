/-
Open stars of barycentres in the proofs and in the library.
-/
import Canon.Lemmas.Links2.Proofs.BarycentricSubdivision.FaceWeight
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Homeomorphism
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SubdivisionSide
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BarycentreRegions
import Canon.Published2.BarycentricSubdivision.Star

/-!
# Open stars in the barycentric subdivision

The proofs use the open star of the barycentre of a face twice.  For a finite complex in a vector
space it is `Canon.faceStar`, where the weight of the face is positive; for a triangulated space it
is `Canon.Triangulation.barycentreStar`, where the coordinates on the face are positive and exceed
the others.  Both are `Published2.BarycentricSubdivision.openStar`, once the polyhedron is carried
to the vector space or to the triangulated space.

## Main results

* `Published2.Links.BarycentricSubdivision.image_weightedSum_openStar`: complexes in vector spaces.
* `Published2.Links.BarycentricSubdivision.barycentreStar_eq`: triangulated spaces.
-/

open Geometry.SimplicialComplex Published2.BarycentricSubdivision Set

namespace Published2.Links.BarycentricSubdivision

/-- Open stars lie in the polyhedron of the complex. -/
theorem openStar_subset {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V)
    (s : Finset V) : openStar K s ⊆ K.realization.space := fun x hx => by
  by_contra h
  exact (show 0 < coordinate K x s from hx).ne' (coordinate_of_notMem h s)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : Geometry.SimplicialComplex ℝ E}

/-- **Stars in a vector space.**  For a finite complex in a vector space and every set `s` of its
points, the polyhedron of the abstract complex maps onto the polyhedron in the vector space, and the
open star of the barycentre of `s` onto `Canon.faceStar`. -/
theorem image_weightedSum_openStar (hK : K.faces.Finite) (s : Finset E) :
    weightedSum E '' openStar K.toPreAbstractSimplicialComplex s =
      Subtype.val '' Canon.faceStar hK s := by
  have key {y : E →₀ ℝ} (hy : y ∈ K.toPreAbstractSimplicialComplex.realization.space) :
      Canon.faceWeight hK s (weightedSum E y) = coordinate K.toPreAbstractSimplicialComplex y s :=
    faceWeight_eq_coordinate hK s _ fun v => (bary_weightedSum hy v).symm
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' := openStar_subset _ _ hy
    exact ⟨⟨_, image_weightedSum_space K ▸ mem_image_of_mem _ hy'⟩, hy.trans_eq (key hy').symm, rfl⟩
  · rintro ⟨⟨x, hx⟩, h, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (image_weightedSum_space K).ge hx
    exact ⟨y, h.trans_eq (key hy), rfl⟩

end

/-- **Stars in a triangulated space.**  For a nonempty set `s` of vertices the homeomorphism of the
triangulation maps the open star of the barycentre of `s` onto `Canon.Triangulation.barycentreStar`.
For the empty set this is the whole space. -/
theorem barycentreStar_eq {M : Type*} [TopologicalSpace M] (T : Canon.Triangulation M)
    {s : Finset (Fin T.numVertices)} (hs : s.Nonempty) :
    T.barycentreStar s = T.homeo '' {x | Finsupp.equivFunOnFinite.symm x.1 ∈
      openStar T.complex.toPreAbstractSimplicialComplex s} := by
  refine congrArg (T.homeo '' ·) (Set.ext fun x => ?_)
  have hx := (PiecewiseLinear.coe_mem_geometricRealization_iff T.complex
    (Finsupp.equivFunOnFinite.symm x.1)).1 x.2
  have h0 : ∀ i, 0 ≤ x.1 i := ((mem_space_onFinsupp_iff_support _ _).1 hx).1
  have hne : Nonempty s := hs.to_subtype
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  simp only [mem_ofPred_eq, openStar, coordinate_eq_iInf_sub_iSup hx hs,
    mul_pos_iff_of_pos_left hcard, lt_max_iff, lt_self_iff_false, false_or, sub_pos,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun v : s => x.1 v)
    rw [← hi]
    rcases isEmpty_or_nonempty {w // w ∉ s} with hw | hw
    · rw [Real.iSup_of_isEmpty]
      exact (h i i.2).1
    · obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun w : {w // w ∉ s} => x.1 w)
      rw [← hj]
      exact (h i i.2).2 j j.2
  · intro h i hi
    have h1 := h.trans_le (ciInf_le (finite_range _).bddBelow (⟨i, hi⟩ : s))
    exact ⟨(Real.iSup_nonneg fun w : {w // w ∉ s} => h0 w).trans_lt h1, fun j hj =>
      (le_ciSup (f := fun w : {w // w ∉ s} => x.1 w) (finite_range _).bddAbove ⟨j, hj⟩).trans_lt h1⟩

end Published2.Links.BarycentricSubdivision
