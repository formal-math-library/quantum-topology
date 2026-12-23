/-
The functor from Segal's category to the pointed finite sets.
-/
import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Diagram
import Canon.Bridge.Proofs.InfinityCat.Rectification.GridIndex
import Canon.Published2.SegalGamma.Skeleton

/-!
# The functor from Segal's category to the pointed finite sets

A proof about symmetric monoidal infinity-categories has its own form of Segal's category and takes
it to the skeletal category of pointed finite sets. The library has an isomorphism of this form with
the official one, and along it the functor of the proof is the official equivalence.

## Main results

* `fromCanonGamma_comp_toCanonGamma`, `toCanonGamma_comp_fromCanonGamma`: the two forms of Segal's
  category are isomorphic.
* `ofSegal_eq`: the functor of the proof, by the official one.
* `ofGamma_eq`: the official functor, by the one of the proof.
-/

universe u

open CategoryTheory HigherCat.Bridge InfinityCat

namespace Published2.Links.SegalGamma

/-- The two functors between the forms of Segal's category are inverse to each other. -/
theorem fromCanonGamma_comp_toCanonGamma : fromCanonGamma ⋙ toCanonGamma = 𝟭 Canon.SegalGamma :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <|
    Canon.SegalGamma.Hom.ext <| funext fun i => (finSuccEquiv _).apply_symm_apply (f.toFun i)

/-- The two functors between the forms of Segal's category are inverse to each other. -/
theorem toCanonGamma_comp_fromCanonGamma :
    toCanonGamma ⋙ fromCanonGamma = 𝟭 HigherCat.SegalGamma :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <|
    fromCanonGamma_map_toCanonGamma f

/-- The official functor from Segal's category to the pointed finite sets is the functor of the
proof, along the isomorphism of the two forms of Segal's category. -/
theorem ofGamma_eq : FinPtd.ofGamma.{u} = toCanonGamma ⋙ FinPtd.ofSegal :=
  toCanonGamma_comp_ofSegal.symm

/-- The functor of the proof is the official equivalence of Segal's category with the category of
pointed finite sets, along the isomorphism of the two forms of Segal's category. -/
theorem ofSegal_eq :
    FinPtd.ofSegal.{u} = fromCanonGamma ⋙ Published2.SegalGamma.skeletonEquivalence.functor :=
  (congrArg (· ⋙ FinPtd.ofSegal) fromCanonGamma_comp_toCanonGamma).symm.trans
    (congrArg (fromCanonGamma ⋙ ·) toCanonGamma_comp_ofSegal)

end Published2.Links.SegalGamma
