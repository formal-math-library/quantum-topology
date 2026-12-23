/-
The Verlinde bundles of flat SU(n)-connections with trivial central holonomy are projectively flat.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Assembly.Proofs.Clauses
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ReducibleModuli
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloHitchin.MovingOperator
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Proofs.Connection
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Proofs.Rigid
import Canon.Lemmas.FurtherProofs.LaszloRoute.Proofs.ProjectivelyFlat

/-!
# The Verlinde bundles of degree zero

The frames of the vacua, the operators of the heat equation and the rigidity of the moduli space
give the properties of the Verlinde bundles from which the quantum representations are built.

## Main result

* `LaszloRoute.hasFlatVerlindeBundles`
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

namespace LaszloRoute

/-- **The Verlinde bundles of degree zero are projectively flat.** -/
theorem hasFlatVerlindeBundles {g N : ℕ} (hN : 2 ≤ N) (Q : QuantumModuli g N 0) :
    HasFlatVerlindeBundles Q := by
  have hc := LaszloCone.hasConeCharts (d := 0) Q.two_le_genus Q.rank_pos
  exact
    { preconnectedSpace := hc.preconnectedSpace_irrTotal Q
      nonempty_lift := hc.hasPhaseFunctions.nonempty_bundleLift_smul
      differentiableAt := fun c hc t m X => (contDiff_complexStructure
        (hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 m X).differentiable
          (by simp) t
      hasSmoothFrames := hasSmoothFrames hN Q
      exists_isProjectivelyFlat := fun k =>
        (LaszloHitchin.exists_hasHeatLaws Q hN k).imp fun u hu =>
          ⟨hu, isProjectivelyFlat_of_movesVacua hu.toIsConnectionForm
            (LaszloHitchin.movesVacua (hN := hN) (LaszloRigidity.isRigid hN Q k) hu)⟩
      isRigid := LaszloRigidity.isRigid hN Q }

end LaszloRoute

end
