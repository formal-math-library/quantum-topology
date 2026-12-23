import Canon.HigherCat.SymmetricMonoidalSegal
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.DwyerKan
import Canon.Lemmas.HigherCat.NUplePi

/-!
# Γ-objects whose Segal maps are levelwise weak equivalences

The library asks the Segal maps of a symmetric monoidal n-fold Segal space to be levelwise weak
equivalences (`HigherCat.IsSymmetricMonoidal`) or only Dwyer–Kan equivalences
(`HigherCat.IsSymmetricMonoidalSegal`). The first condition implies the second.

## Main results

* `HigherCat.IsSymmetricMonoidal.isSymmetricMonoidalSegal`
-/

universe u

open CategoryTheory Limits

namespace HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- If the Segal maps of a symmetric monoidal n-fold Segal space are levelwise weak equivalences,
then they are Dwyer–Kan equivalences. -/
theorem IsSymmetricMonoidal.isSymmetricMonoidalSegal (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidalSegal A := by
  refine ⟨hA.1, fun m => ?_⟩
  have hw : ∀ k, IsWeakEquivalence
      ((Pi.lift fun β : Fin m => A.map (SegalGamma.segalMorphism m β)).app k) :=
    fun k => (isWeakEquivalence_pi_lift_app_iff _ _ k).2 (hA.2 m k)
  cases n with
  | zero => exact hw _
  | succ n =>
    have hK : ∀ (j : SegalGamma) k, SSet.KanComplex ((A.obj j).obj k) :=
      fun j k => (hA.1 j).1.kanComplex_obj 0 k.unop
    exact FurtherTheory.FusionLoops.HigherCat.isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (hK _) (kanComplex_pi_obj _ fun _ => hK _) hw

end HigherCat
