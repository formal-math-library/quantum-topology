/-
The Cartan matrix of a Cartan datum of finite type.
-/
import Canon.Cluster.CartanCounterpart
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.Components
import Canon.Lemmas.RootSystem.RootNorm

/-!
# Cartan matrices of finite type

The Cartan matrix of a Cartan datum is of finite type when the invariant form of the datum is
positive definite: the principal minors are the determinants of the data on the subsets.
-/

namespace Published3.Links

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The Cartan matrix of a Cartan datum of finite type is of finite type. -/
theorem isFiniteTypeCartan_of_isFiniteType (h : C.IsFiniteType) : C.cartan.IsFiniteTypeCartan :=
  ⟨⟨C.cartan_diag, C.cartan_nonpos, C.cartan_eq_zero_iff⟩, fun s =>
    (h.comap ((↑) : s → I) Subtype.val_injective).det_cartan_pos⟩

end Published3.Links
