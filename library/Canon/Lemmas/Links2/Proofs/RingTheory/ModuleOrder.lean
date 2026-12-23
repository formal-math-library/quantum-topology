import Canon.Lemmas.SharedLemmasB.Proofs.FittingIdeal
import Canon.RingTheory.Ideal.ModuleOrder

/-!
# Orders of modules

The proofs call an element an order of a module when it generates the smallest principal ideal above
the Fitting ideal, for every module over every commutative ring.  The official notion
`Module.IsOrder` asks in addition that the ring is a domain and that the module is finitely
generated.  So the two agree for the finitely generated modules over a domain, and elsewhere the
official notion has no orders.

## Main results

* `Published2.Links.RingTheory.isModuleOrder_iff_isOrder`: they agree for finitely generated modules
  over a domain.
* `Published2.Links.RingTheory.isOrder_iff_isModuleOrder`: the official notion in terms of the other
  one, for every module.
-/

namespace Published2.Links.RingTheory

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An element is an order of a module in the official sense exactly when the ring is a domain, the
module is finitely generated, and the element is an order in the sense of the proofs. -/
theorem isOrder_iff_isModuleOrder (d : R) :
    Module.IsOrder R M d ↔ IsDomain R ∧ Module.Finite R M ∧ Canon.IsModuleOrder R M d := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Canon.IsModuleOrder, SharedLemmasB.fittingIdeal_eq_fittingIdeal]
  constructor
  · exact fun h => ⟨h.1.2, fun e he => h.2 ⟨⟨e, rfl⟩, he⟩⟩
  · rintro ⟨h, hd⟩
    refine ⟨⟨⟨d, rfl⟩, h⟩, ?_⟩
    rintro _ ⟨⟨e, rfl⟩, he⟩
    exact hd e he

/-- For a finitely generated module over a domain, the orders in the sense of the proofs are the
official orders. -/
theorem isModuleOrder_iff_isOrder [IsDomain R] [Module.Finite R M] (d : R) :
    Canon.IsModuleOrder R M d ↔ Module.IsOrder R M d := by
  simp only [isOrder_iff_isModuleOrder, true_and, *]

end Published2.Links.RingTheory
