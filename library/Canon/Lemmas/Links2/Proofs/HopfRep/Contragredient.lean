/-
Contragredient modules and the dual representation of a Hopf algebra.
-/
import Canon.Hopf.Representation
import Canon.Other.Proofs.HopfAlgebra.Contragredient

/-!
# Contragredient modules are the modules isomorphic to the dual representation

`Canon.IsContragredientOf` is a relation between modules over a Hopf algebra; the official dual
`Hopf.dualRep` is an operation on representations. A module is in the relation to `W` exactly when
it is isomorphic to the dual of the representation on `W`.

## Main results

* `Published2.Links.HopfRep.isContragredientOf_iff`: this equivalence.
-/

namespace Published2.Links.HopfRep

variable {k H Q W : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup Q] [Module k Q]
  [Module H Q] [IsScalarTower k H Q] [AddCommGroup W] [Module k W] [Module H W]
  [IsScalarTower k H W]

/-- **Contragredients are duals.** For all modules `Q` and `W` over a Hopf algebra, `Q` is a
contragredient of `W` exactly when the representation on `Q` is isomorphic to the official dual of
the representation on `W`. -/
theorem isContragredientOf_iff :
    Canon.IsContragredientOf k H Q W ↔ ∃ e : Q ≃ₗ[k] Module.Dual k W,
      Hopf.IsRepHom (Algebra.lsmul (A := H) k k Q) (Hopf.dualRep (Algebra.lsmul k k W))
        e.toLinearMap :=
  exists_congr fun _ => forall_congr' fun _ =>
    ⟨fun h => LinearMap.ext fun x => LinearMap.ext (h x),
      fun h x => LinearMap.congr_fun (LinearMap.congr_fun h x)⟩

end Published2.Links.HopfRep
