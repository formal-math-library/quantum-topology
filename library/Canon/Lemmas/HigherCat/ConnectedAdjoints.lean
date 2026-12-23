import Canon.Lemmas.HigherCat.AdjunctionReflection
import Canon.Lemmas.HigherCat.AdjunctionUnit

/-!
# Adjoints of morphisms that are equivalent to identities

If all `j`-morphisms lie in one path component, each of them is equivalent to an identity, which is
adjoint to itself.

## Main result

* `HigherCat.admitsAdjoints_of_subsingleton_π₀`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- **Connected spaces of morphisms have adjoints.** -/
theorem admitsAdjoints_of_subsingleton_π₀ {N j : ℕ} {X : NUpleSimplicialSpace.{u} N}
    (hX : ∀ K, SSet.KanComplex (X.obj K)) [Subsingleton (SSet.π₀ (((X.cells j) _⦋1⦌) _⦋0⦌))] :
    AdmitsAdjoints j X := fun f => by
  let x := (((X.cells j).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)).app (op ⦋0⦌) f
  have h : AdmitsAdjoints.IsAdjointPair (X.cells j) (degenerateSimplex _ 1 x)
      (degenerateSimplex _ 1 x) :=
    exists_simplex_edges_degenerateSimplex _ x (unitCounitCell_degenerateSimplex x) 1 2 2 3
  have h' := Bridge.isAdjointPair_of_π₀_eq (fun _ => hX _)
    (Subsingleton.elim _ (SSet.π₀.mk f)) (Subsingleton.elim _ (SSet.π₀.mk f)) h
  exact ⟨⟨f, h'⟩, f, h'⟩

end HigherCat
