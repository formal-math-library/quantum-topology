/-
Moduli spaces without invariant holomorphic vector fields are rigid.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Interface
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ReducibleModuli
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.HolomorphicCoordinates
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.InvariantField
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Scalar

/-!
# Rigidity from the absence of invariant vector fields

The moduli space of flat SU(n)-connections is rigid, reducible classes or not, when no holomorphic
vector field but zero on its irreducible locus is invariant under the twists and the spaces of
holomorphic sections have finite dimension.

## Main result

* `LaszloRigidity.isRigid_of_hasNoInvariantField`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}

/-- **Moduli spaces without invariant vector fields are rigid.** -/
theorem isRigid_of_hasNoInvariantField
    (hQ : ∀ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h),
      HasNoInvariantField Q hh)
    (hfin : ∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) : IsRigid Q k := by
  intro h hh D hV hol hDΨ hD
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hc := LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos
  have := hc.preconnectedSpace Q.two_le_genus Q.rank_pos
  have hJ := (hasHolomorphicFamilies_charted
    Q.toPrequantumModuli).hasHolomorphicCoordinates.hasHolomorphicFunctionsAt hh
  have hD' := isFirstOrder_moduliLine hh hol hD
  have := hfin h hh
  exact exists_scalar_of_finiteDimensional hJ hD' ((hQ h hh).isFieldOf_zero hJ
    hc.hasPhaseFunctions.nonempty_bundleLift_isTwist hD' hDΨ) (fun s hs => hs.1)
      (fun s hs x => .of_forall fun _ q _ => hs.2.1 q) hV

end LaszloRigidity
