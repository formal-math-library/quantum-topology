import Canon.HigherCat.Duals
import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.BarComplete
import Canon.Lemmas.HigherCat.BarGammaInvertible

/-!
# Deloopings of commutative monoids have duals

The `k`-fold bar construction of a commutative monoid is a symmetric monoidal higher category with
one morphism in each dimension below `k`.  So it has duals for `k ≥ 1`.  It is complete when zero is
the only element with an inverse.

## Main results

* `HigherCat.isSymmetricMonoidalComplete_barGamma`
* `HigherCat.hasDuals_barGamma`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {k : ℕ} (A : Type u) [AddCommMonoid A]

/-- The bar construction is complete when only zero has an inverse. -/
theorem isSymmetricMonoidalComplete_barGamma (hA : ∀ a b : A, a + b = 0 → a = 0) :
    IsSymmetricMonoidalComplete ((barGamma k).obj (AddCommMonCat.of A)) :=
  ⟨isSymmetricMonoidal_barGamma A, fun m =>
    (bar_isCompleteNFoldSegal (k := k) (A := Fin m → A) fun _ _ h => funext fun i =>
      hA _ _ (congrFun h i)).of_iso (barGammaObjIso A m).symm⟩

/-- The bar construction has duals: its morphisms below the top dimension are identities. -/
theorem hasDuals_barGamma (hk : 0 < k) : HasDuals ((barGamma k).obj (AddCommMonCat.of A)) := by
  have key : ∀ (Y : SimplicialObject (SimplicialObject SSet.{u}))
      (_ : Subsingleton (((Y _⦋1⦌) _⦋0⦌) _⦋0⦌)) (x : ((Y _⦋0⦌) _⦋0⦌) _⦋0⦌)
      (f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌), (∃ l, AdmitsAdjoints.IsAdjointPair Y l f) ∧
        ∃ r, AdmitsAdjoints.IsAdjointPair Y f r := fun Y hY x f => by
    obtain rfl : f = degenerateSimplex Y 1 x := hY.elim _ _
    have h := exists_simplex_edges_degenerateSimplex Y x
      (unitCounitCell_degenerateSimplex x) 1 2 2 3
    exact ⟨⟨_, h⟩, _, h⟩
  refine ⟨fun f => key _ ?_ (fun _ => 0) f, fun j hj hjk f => key _ ?_ (fun _ => 0) f⟩
  · exact barGamma.subsingleton_obj (A := A) _ (i := ⟨0, hk⟩) rfl
  · exact barGamma.subsingleton_obj (A := A) 1 (i := ⟨j, hjk⟩) (by simp [cellIndexFunctor])

end HigherCat
