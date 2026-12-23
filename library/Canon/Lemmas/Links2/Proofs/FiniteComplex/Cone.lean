/-
The cone over a complex: the notion of the proofs and the official one.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Cells
import Canon.Published2.SimplicialCone

/-!
# The cone over a complex

The proofs form the cone over a family of finite sets of vertices, `Canon.Stellar.coneOn`, among all
real functions on the vertices.  The official cone `Published2.SimplicialCone.cone` over an abstract
simplicial complex lies in the finitely supported functions.  Every function in the first cone has
finite support, and the two cones have the same members.

## Main results

* `Published2.Links.FiniteComplex.coneOn_eq`: the two cones agree.
-/

open Set

namespace Published2.Links.FiniteComplex

variable {V : Type*}

/-- **The cone over a complex.**  For every abstract simplicial complex, the cone of the proofs over
its simplices and the empty simplex consists of the members of the official cone, regarded as
functions on the vertices. -/
theorem coneOn_eq (K : PreAbstractSimplicialComplex V) :
    Canon.Stellar.coneOn (insert ∅ K.faces) =
      (fun x : V →₀ ℝ => ⇑x) '' Published2.SimplicialCone.cone K := by
  ext x
  constructor
  · rintro ⟨h0, s, hs, hx⟩
    refine ⟨Finsupp.onFinset s x hx, ⟨h0, ?_⟩, rfl⟩
    have hsub : (Finsupp.onFinset s x hx).support ⊆ s := Finsupp.support_onFinset_subset
    obtain h | h := (Finsupp.onFinset s x hx).support.eq_empty_or_nonempty
    · exact Or.inl h
    · obtain rfl | hs := hs
      · exact Or.inl (Finset.subset_empty.1 hsub)
      · exact Or.inr ((K.isRelLowerSet_faces hs).2 hsub h)
  · rintro ⟨x, ⟨h0, hx⟩, rfl⟩
    exact ⟨h0, x.support, hx, fun v hv => Finsupp.mem_support_iff.2 hv⟩

end Published2.Links.FiniteComplex
