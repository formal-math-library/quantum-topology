/-
The class of a series of chord diagrams under `ι_n`: the version of the proofs and the official one.
-/
import Canon.Bridge.Proofs.ChordDiagram.Series
import Canon.Bridge.Proofs.LMO.Iota
import Canon.Published2.LMO.IotaClass

/-!
# The map `ι_n` on series of chord diagrams

In the proofs `Canon.FiniteType.LMO.iotaSeries` sends a series of chord diagrams on `k` circles,
given by its terms of each degree, to the class of `ι_n` of it among the trivalent graphs modulo
those of degree greater than `n`.  The official map is `Published2.LMO.iotaClass`.  The two agree on
all series.

## Main statement

* `Published2.Links.LMO.iotaSeries_eq_iotaClass`: the classes of all series.
-/

open ChordDiagram.Space (Completed toFramed toFramed_ofFramed degreeEquiv)
open Canon.FiniteType (Skeleton FramedChordSpace)
open Jacobi (Space)

namespace Published2.Links.LMO

variable (R : Type) [CommRing R] {k : ℕ}

/-- Each series of the official library comes from exactly one family of terms of the proofs. -/
theorem ofFramedTerms_bijective : Function.Bijective
    (Completed.ofFramedTerms (k := k) (R := R)) := by
  refine ⟨fun J J' h => funext fun d => ?_, fun z =>
    ⟨fun d => toFramed k d R (z d), funext fun d => Subtype.ext ?_⟩⟩
  · rw [← toFramed_ofFramed k d R (J d), ← toFramed_ofFramed k d R (J' d)]
    exact congrArg (fun z : Completed R k => toFramed k d R (z d)) h
  · exact congrArg Subtype.val ((degreeEquiv k d R).symm_apply_apply (z d))

/-- **The map `ι_n` on series.**  The class of a series of the proofs is the official class of the
same series. -/
theorem iotaSeries_eq_iotaClass [Algebra ℚ R] (n : ℕ)
    (J : ∀ d, FramedChordSpace R (Skeleton.circles k) d) :
    Canon.FiniteType.LMO.iotaSeries n J = Space.truncatedEquiv R n
      (Published2.LMO.iotaClass R n k (Completed.ofFramedTerms J)) := by
  refine Eq.trans (congrArg _ (funext fun d => ?_))
    (_root_.LMO.truncatedEquiv_iotaClass R n _).symm
  exact (toFramed_ofFramed k d R (J d)).symm

end Published2.Links.LMO
