/-
The group of the multi-periodic domains.
-/
import Canon.Lemmas.Checks.HeegaardFloer.DomainSupport
import Canon.Lemmas.FloerAnalysis.TRI.FiniteDomains
import Canon.Published2.PeriodicDomains

/-!
# The group of the multi-periodic domains

A domain is given by its values off the circles.  The proofs use functions on the surface with any
values on the circles, `FloerAnalysis.MultiDiagram.multiPeriodicDomains`; the official group
`Published2.PeriodicDomains.multiPeriodicDomains` consists of those that are zero there.  So it is a
subgroup of that of the proofs and also its quotient by the functions that live on the circles.

## Main results

* `Published2.Links.PeriodicDomains.mem_multiPeriodicDomains_iff`: the subgroup.
* `Published2.Links.PeriodicDomains.clearCircles`: the homomorphism that makes a domain zero on the
  circles, with its kernel and its image.
-/

open Set FloerAnalysis Manifold3

namespace Published2.Links.PeriodicDomains

variable {n : ℕ} (D : MultiDiagram n)

/-- The official domains are those of the proofs that are zero on the circles. -/
theorem mem_multiPeriodicDomains_iff (P : D.Surface → ℤ) :
    P ∈ PeriodicDomains.multiPeriodicDomains D ↔
      P ∈ D.multiPeriodicDomains ∧ ∀ i, ∀ p ∈ circleSet (D.curve i), P p = 0 :=
  Iff.rfl

/-- A domain of the proofs that is made zero on the circles is an official one. -/
theorem indicator_mem {P : D.Surface → ℤ} (hP : P ∈ D.multiPeriodicDomains) :
    (⋃ i, circleSet (D.curve i))ᶜ.indicator P ∈ PeriodicDomains.multiPeriodicDomains D := by
  refine ⟨fun i => Checks.DomainSupport.isPeriodicDomain_congr (fun x hx => ?_) ?_ (hP i),
    fun i p hp => indicator_of_notMem (notMem_compl_iff.2 (mem_iUnion.2 ⟨i, hp⟩)) _⟩
  · refine (indicator_of_mem (s := (⋃ i, circleSet (D.curve i))ᶜ) (fun h => hx.2 ?_) P).symm
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    by_cases h : l = i
    · exact Or.inl (h ▸ hl)
    · exact Or.inr (mem_biUnion (show l ∈ {j | j ≠ i} from h) hl)
  · rintro _ ⟨m, rfl⟩
    rw [indicator_of_mem (s := (⋃ i, circleSet (D.curve i))ᶜ)
      fun h => (mem_iUnion.1 h).elim (D.w_notMem m)]
    exact (hP i).2.1 _ ⟨m, rfl⟩

/-- Making a domain zero on the circles gives the official domain with the same coefficients. -/
noncomputable def clearCircles :
    D.multiPeriodicDomains →+ PeriodicDomains.multiPeriodicDomains D where
  toFun P := ⟨(⋃ i, circleSet (D.curve i))ᶜ.indicator P, indicator_mem D P.2⟩
  map_zero' := Subtype.ext (indicator_zero' _)
  map_add' P Q := Subtype.ext (indicator_add' _ P.1 Q.1)

/-- Two domains of the proofs give one official domain exactly when they have the same
coefficients. -/
theorem clearCircles_eq_iff (P Q : D.multiPeriodicDomains) :
    clearCircles D P = clearCircles D Q ↔ ∀ p ∉ ⋃ i, circleSet (D.curve i), P.1 p = Q.1 p := by
  refine Subtype.ext_iff.trans (funext_iff.trans (forall_congr' fun p => ?_))
  by_cases hp : p ∈ ⋃ i, circleSet (D.curve i)
  · exact iff_of_true (by simp only [clearCircles, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      indicator_of_notMem (notMem_compl_iff.2 hp)]) fun h => absurd hp h
  · exact Iff.trans (by simp only [clearCircles, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      indicator_of_mem (mem_compl hp)]) (forall_prop_of_true hp).symm

/-- Every official domain comes from itself. -/
theorem clearCircles_of_mem (P : PeriodicDomains.multiPeriodicDomains D) :
    clearCircles D ⟨P.1, P.2.1⟩ = P :=
  Subtype.ext (indicator_eq_self.2 fun p hp h =>
    (mem_iUnion.1 h).elim fun i hi => hp (P.2.2 i p hi))

end Published2.Links.PeriodicDomains
