/-
The functor from the pointed finite sets to Segal's category.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.Lemmas.Links2.Proofs.SegalGamma.FinPtd
import Canon.Published2.SegalGamma.Skeleton

/-!
# The functor from the pointed finite sets to Segal's category

A proof about relative nerves takes the skeletal category of pointed finite sets to its own form of
Segal's category. Along the isomorphism of this form with the official one, the functor of the proof
is the inverse of the official isomorphism from Segal's category to the pointed finite sets,
`Published2.SegalGamma.skeletonEquivalence`.

## Main results

* `toSegal_comp_fromCanonGamma`: the functor of the proof is the inverse of the official one.
* `skeletonEquivalence_comp_toSegal`: the official equivalence followed by the functor of the proof
  is the isomorphism of the two forms of Segal's category.
-/

universe u

open CategoryTheory HigherCat.Bridge InfinityCat
open Published2.SegalGamma (skeletonEquivalence)

namespace Published2.Links.SegalGamma

/-- The official equivalence from Segal's category to the pointed finite sets followed by the
functor of the proof is the isomorphism of the two forms of Segal's category. -/
theorem skeletonEquivalence_comp_toSegal :
    skeletonEquivalence.{u}.functor ⋙ FinPtd.toSegal = toCanonGamma := by
  change FinPtd.ofGamma ⋙ _ = _
  rw [ofGamma_eq]
  rfl

/-- The functor of the proof from the pointed finite sets to Segal's category is the inverse of the
official equivalence, along the isomorphism of the two forms of Segal's category. -/
theorem toSegal_comp_fromCanonGamma :
    FinPtd.toSegal.{u} ⋙ fromCanonGamma = skeletonEquivalence.inverse := by
  have h : FinPtd.toGamma.{u} ⋙ FinPtd.ofGamma.{u} ⋙ FinPtd.toSegal ⋙ fromCanonGamma =
      FinPtd.toGamma ⋙ toCanonGamma ⋙ fromCanonGamma :=
    congrArg (fun F ↦ FinPtd.toGamma ⋙ F ⋙ fromCanonGamma) skeletonEquivalence_comp_toSegal.{u}
  rw [toCanonGamma_comp_fromCanonGamma] at h
  exact (congrArg (· ⋙ FinPtd.toSegal ⋙ fromCanonGamma) FinPtd.toGamma_comp_ofGamma).symm.trans h

end Published2.Links.SegalGamma
