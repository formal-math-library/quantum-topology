import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DerivedFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenStratum
import Canon.StatementNotions.WebsterWilliamson.Adic.ClosedSubstack

/-!
# Restrictions of `ℓ`-adic complexes to closed substacks, on charts

A complex of `ℓ`-adic systems has restrictions to the closed complement of an open substack. They
vanish if and only if those of the corresponding complex of sheaves on the charts vanish.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_closedRestriction_iff`
* `FurtherNotions.WebsterWilliamson.isZero_closedSupport_iff`
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  (U : OpenPart S) {K : Plus (Charts.WeilSheaf S F (IntegerRing E))}
  {L : Plus (Adic.ModuleSystem S F E)}
  (e : (toSystem S F _).mapDerivedPlus.obj K ≅ (adicι S F E).mapDerivedPlus.obj L)
include e

/-- The restriction `i^*` of an `ℓ`-adic complex to a closed substack vanishes if and only if it
vanishes on the charts. -/
theorem isZero_closedRestriction_iff : IsZero ((Adic.closedRestriction F E U).obj L) ↔
    IsZero ((Charts.closedPart F (IntegerRing E) U false).obj K) := by
  obtain ⟨a⟩ := nonempty_closedRestriction_iso F E U
  rw [← isZero_closedPart_toSystem_iff U false ⟨e⟩, ← isZero_mapDerivedPlus_iff (closedι F E U)]
  exact (a.app L ≪≫ ((rightDerivedExactIso _).symm.app _)).isZero_iff

/-- The sections `i^!` of an `ℓ`-adic complex with support in a closed substack vanish if and only
if they vanish on the charts. -/
theorem isZero_closedSupport_iff : IsZero ((Adic.closedSupport F E U).obj L) ↔
    IsZero ((Charts.closedPart F (IntegerRing E) U true).obj K) := by
  obtain ⟨a⟩ := nonempty_closedSupport_iso F E U
  rw [← isZero_closedPart_toSystem_iff U true ⟨e⟩, ← isZero_mapDerivedPlus_iff (closedι F E U)]
  exact (a.app L).isZero_iff

end FurtherNotions.WebsterWilliamson
