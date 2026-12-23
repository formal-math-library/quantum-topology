/-
The group of the periodic domains of a pointed diagram.
-/
import Canon.Lemmas.Checks.HeegaardFloer.DomainSupport
import Canon.Lemmas.FloerAnalysis.HAT.Finiteness
import Canon.Published2.PeriodicDomains

/-!
# The group of the periodic domains of a pointed diagram

A domain is given by its values off the circles.  The proofs use functions on the surface with any
values on the circles, `FloerAnalysis.periodicDomains`; the official group
`Published2.PeriodicDomains.periodicDomains` consists of those that are zero there.  So it is a
subgroup of that of the proofs and also its quotient by the functions that live on the circles.

## Main results

* `Published2.Links.PeriodicDomains.mem_periodicDomains_iff`: the subgroup.
* `Published2.Links.PeriodicDomains.clearCurves`: the homomorphism that makes a domain zero on the
  circles, with its kernel and its image.
-/

open Set FloerAnalysis Manifold3

namespace Published2.Links.PeriodicDomains

variable (D : PointedDiagram)

/-- The group of the periodic domains in the proofs, for the circles and basepoints of a pointed
diagram. -/
abbrev domainGroup : AddSubgroup (D.Surface → ℤ) :=
  FloerAnalysis.periodicDomains univ (circleSet D.lower) (circleSet D.upper) (range D.w)

/-- The official domains are those of the proofs that are zero on the circles. -/
theorem mem_periodicDomains_iff (P : D.Surface → ℤ) :
    P ∈ PeriodicDomains.periodicDomains D ↔
      P ∈ domainGroup D ∧ ∀ p ∈ circleSet D.lower ∪ circleSet D.upper, P p = 0 :=
  Iff.rfl

/-- A domain of the proofs that is made zero on the circles is an official one. -/
theorem indicator_mem_periodicDomains {P : D.Surface → ℤ} (hP : P ∈ domainGroup D) :
    (circleSet D.lower ∪ circleSet D.upper)ᶜ.indicator P ∈ PeriodicDomains.periodicDomains D := by
  exact ⟨Checks.DomainSupport.isPeriodicDomain_congr
      (fun x hx => (indicator_of_mem (mem_compl hx.2) P).symm)
      (fun y hy => indicator_apply_eq_zero.2 fun _ => hP.2.1 y hy) hP,
    fun p hp => indicator_of_notMem (notMem_compl_iff.2 hp) _⟩

/-- Making a domain zero on the circles gives the official domain with the same coefficients. -/
noncomputable def clearCurves : domainGroup D →+ PeriodicDomains.periodicDomains D where
  toFun P := ⟨(circleSet D.lower ∪ circleSet D.upper)ᶜ.indicator P,
    indicator_mem_periodicDomains D P.2⟩
  map_zero' := Subtype.ext (indicator_zero' _)
  map_add' P Q := Subtype.ext (indicator_add' _ P.1 Q.1)

/-- Two domains of the proofs give one official domain exactly when they have the same
coefficients. -/
theorem clearCurves_eq_iff (P Q : domainGroup D) :
    clearCurves D P = clearCurves D Q ↔
      EqOn P.1 Q.1 (circleSet D.lower ∪ circleSet D.upper)ᶜ := by
  refine Subtype.ext_iff.trans ⟨fun h p hp => ?_, fun h => funext fun p => ?_⟩
  · exact (indicator_of_mem hp P.1).symm.trans ((congrFun h p).trans (indicator_of_mem hp Q.1))
  · exact congrFun (indicator_congr h) p

/-- Every official domain comes from itself. -/
theorem clearCurves_of_mem (P : PeriodicDomains.periodicDomains D) :
    clearCurves D ⟨P.1, P.2.1⟩ = P :=
  Subtype.ext (indicator_eq_self.2 fun p hp h => hp (P.2.2 p h))

end Published2.Links.PeriodicDomains
