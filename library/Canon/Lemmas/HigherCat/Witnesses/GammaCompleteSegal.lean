import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.HigherCat.GammaCompleteSegal
import Canon.Lemmas.HigherCat.InftyNCatFiniteProducts

/-!
# Γ-objects with complete values

The two conditions on the Segal maps of a symmetric monoidal n-fold Segal space, to be levelwise weak
equivalences (`HigherCat.IsSymmetricMonoidal`) or Dwyer–Kan equivalences
(`HigherCat.IsSymmetricMonoidalSegal`), agree when its values are complete.

## Main results

* `HigherCat.isSymmetricMonoidal_iff_isSymmetricMonoidalSegal`
-/

universe u

open CategoryTheory Limits

namespace HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- For a functor from `Γ` to complete n-fold Segal spaces the Segal maps are levelwise weak
equivalences as soon as they are Dwyer–Kan equivalences: the two notions of a symmetric monoidal
n-fold Segal space agree. -/
theorem isSymmetricMonoidal_iff_isSymmetricMonoidalSegal
    (hA : ∀ m : SegalGamma, IsCompleteNFoldSegal (A.obj m)) :
    IsSymmetricMonoidal A ↔ IsSymmetricMonoidalSegal A := by
  refine ⟨fun h => h.isSymmetricMonoidalSegal, fun h => ⟨h.1, fun m k =>
    (isWeakEquivalence_pi_lift_app_iff _ _ k).1 ?_⟩⟩
  exact (h.2 m).isWeakEquivalence_app_of_isCompleteNFoldSegal (hA _)
    (ObjectProperty.prop_of_isLimit (P := IsCompleteNFoldSegal.{u} (n := n))
      (limit.isLimit (Discrete.functor fun _ : Fin m => A.obj (1 : ℕ))) fun _ => hA _) k

end HigherCat
