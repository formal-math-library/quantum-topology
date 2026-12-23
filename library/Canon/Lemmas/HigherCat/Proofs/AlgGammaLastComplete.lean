import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingDiagram
import Canon.Lemmas.HigherCat.AlgRowsConst
import Canon.Lemmas.HigherCat.UnderlyingSegalLastComplete

/-!
# Chains of maps of composite algebras are complete

In the direction of the maps of algebras the composite algebras of a symmetric monoidal
infinity-category are the classifying diagram of an infinity-category, so they are a complete Segal
space there, whatever the shape of the algebras is.  The same is true for the underlying fold Segal
space.

## Main results

* `HigherCat.IsAlgGamma.isCompleteSegalSpace_slice_last`
* `HigherCat.IsAlgGamma.isCompleteSegalSpace_slice_last_underlyingSegal`
-/

universe u

open CategoryTheory Opposite InfinityCat

namespace HigherCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- **Composite algebras are complete in the direction of their maps.** -/
theorem IsAlgGamma.isCompleteSegalSpace_slice_last (hY : IsAlgGamma q n Y)
    (hq : InfinityCat.IsSymmetricMonoidal q) (hn : 1 ≤ n)
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    (k : SegalGamma) (K : Fin (n + 1) → SimplexCategory) :
    IsCompleteSegalSpace ((Y.obj k).slice (Fin.last n) K) := by
  have := Bridge.quasicategory_rowAlg (n := n) (π := constRows 0 q) (fun _ => hq) k
  exact (Bridge.nonempty_slice_castAdd_last_iso (π := constRows 0 q) (fun _ => hq)
    (fun _ _ h => h) hn hgood ((isAlgRows_constRows_zero_iff q n Y).2 hY) k K).elim fun e =>
      (Checks.ClassifyingDiagram.isCompleteSegalSpace _).of_iso e.symm

/-- The fold Segal spaces underlying the composite algebras are complete in the direction of the
maps of algebras. -/
theorem IsAlgGamma.isCompleteSegalSpace_slice_last_underlyingSegal (hY : IsAlgGamma q n Y)
    (hq : InfinityCat.IsSymmetricMonoidal q) (hn : 1 ≤ n)
    (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    (k : SegalGamma) (K : Fin (n + 1) → SimplexCategory) :
    IsCompleteSegalSpace (((underlyingSegal (n + 1)).obj (Y.obj k)).slice (Fin.last n) K) :=
  HigherCat.isCompleteSegalSpace_slice_last_underlyingSegal n _
    (hY.isCompleteSegalSpace_slice_last hq hn hgood k) K

end HigherCat
