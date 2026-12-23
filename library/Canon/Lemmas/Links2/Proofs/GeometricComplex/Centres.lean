/-
Derived subdivisions and the choice of their centres, in the proofs and officially.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Derived
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.OpenStar
import Canon.Published2.DerivedSubdivision

/-!
# Derived subdivisions: the two definitions agree

The proofs describe the interior of a simplex by positive weights at all its vertices
(`Canon.openFace`); officially it consists of the points of the simplex that lie in no proper face.
For the simplices of a complex the two sets are equal.  Hence the two notions of a choice of a
centre in every simplex, the data of a derived subdivision, agree for all complexes and all maps,
and so do the derived subdivisions.

## Main results

* `Published2.Links.GeometricComplex.openFace_eq_simplexInterior`
* `Published2.Links.GeometricComplex.isCentreMap_iff`
* `Published2.Links.GeometricComplex.derived_eq`
-/

open Geometry

namespace Published2.Links.GeometricComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- **Interiors of simplices.**  The open face of the proofs on the vertices of a simplex of a
complex is the official interior of the simplex. -/
theorem openFace_eq_simplexInterior {s : Finset E} (hs : s ∈ K.faces) :
    Canon.openFace s = OpenStar.simplexInterior s := by
  ext x
  constructor
  · rintro ⟨w, hw, hw1, rfl⟩
    exact (BarycentricWeights.sum_mem_simplexInterior_iff hs hs hw hw1).2 rfl
  · intro hx
    obtain ⟨t, ht, w, hw, hw1, rfl⟩ := Canon.exists_face_mem_openFace K
      (SimplicialComplex.mem_space_iff.2 ⟨s, hs, hx.1⟩)
    obtain rfl := (BarycentricWeights.sum_mem_simplexInterior_iff ht hs hw hw1).1 hx
    exact ⟨w, hw, hw1, rfl⟩

/-- **Centres.**  A map chooses a centre of every simplex in the sense of the proofs exactly when it
does so officially. -/
theorem isCentreMap_iff {c : Finset E → E} :
    Canon.Ends.IsCentreMap K c ↔ DerivedSubdivision.IsCentreMap K c :=
  forall₂_congr fun _ hs => by rw [openFace_eq_simplexInterior hs]

/-- **Derived subdivisions.**  The derived subdivision of the proofs is the official one. -/
theorem derived_eq [DecidableEq E] {c : Finset E → E} (hc : Canon.Ends.IsCentreMap K c) :
    Canon.Ends.derived K c hc =
      DerivedSubdivision.derivedSubdivision K c (isCentreMap_iff.1 hc) := by
  refine SimplicialComplex.ext (Set.ext fun x => exists_congr fun C => ?_)
  constructor
  · rintro ⟨h, hne, rfl⟩
    exact ⟨hne, h.1, fun s hs t ht _ => h.2 s hs t ht, Finset.coe_image⟩
  · rintro ⟨hne, hC, h, hx⟩
    exact ⟨⟨hC, fun s hs t ht => h.total hs ht⟩, hne, Finset.coe_injective (by simp [hx])⟩

end Published2.Links.GeometricComplex
