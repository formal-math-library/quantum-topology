/-
The trivial category as the category that underlies 1-morphisms, read in the point.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.HigherCat.PointGamma
import Canon.Lemmas.HigherFusion.GappedBoundary.PointModels

/-!
# Categories read in the point

In the 3-category with one object and identities alone that object is a unit, and its double loops
form the trivial category. So read along a map out of it, the trivial category underlies every
1-morphism over which its identity lies.

* `HigherFusion.PointModels.isUnderlyingModel_point`
-/

open CategoryTheory Simplicial HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.PointModels

/-- The 3-category with one object and no other cell but identities. -/
abbrev point : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const 3 Δ[0])

theorem nonempty_isTerminal_point (m : SegalGamma) (K) :
    Nonempty (Limits.IsTerminal ((point.obj m).obj K)) :=
  ⟨SSet.stdSimplex.isTerminalObj₀⟩

/-- The trivial category underlies every 1-morphism over which the identity of the object lies. -/
theorem isUnderlyingModel_point {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : point ⟶ D)
    {p : ((D.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (h : ∀ x : (point.obj (1 : ℕ)).Obj, ArrowLiesOver ι ((point.obj (1 : ℕ)).idHom x) p) :
    IsUnderlyingModel ι Trivial (fun _ => True) p :=
  have ⟨x⟩ := nonempty_obj_of_isTerminal _ (nonempty_isTerminal_point (1 : ℕ))
  ⟨x, _, isUnitObj_of_isTerminal _ (isSymmetricMonoidal_const_stdSimplex 3)
    nonempty_isTerminal_point x, h x, _, isEquivalence_toTrivial _
      (nonempty_isTerminal_homSpace_obj _
        (nonempty_isTerminal_homSpace_obj _ (nonempty_isTerminal_point (1 : ℕ)) x x) _ _), trivial⟩

end HigherFusion.PointModels

end
