/-
The combinatorial form of the invariant `τ` agrees with its definition by Heegaard diagrams.
-/
import Canon.Grid.HatTau.Proofs
import Canon.KnotFloer.Tau.Proofs.GridAgreement

/-!
# The invariant `τ` from grid diagrams and from Heegaard diagrams

`KnotFloer.isGridTau_iff_isTau`: the integer that the hat complexes of the grid diagrams of a knot
give is the Ozsváth–Szabó invariant `τ`, the least level of the knot filtration of the Heegaard
Floer complex of the three-sphere that has a non-zero image in homology.
-/

open scoped Manifold

/-- **The two forms of `τ` agree.** For every oriented knot of the three-sphere, the integer `m` is
the invariant `τ` computed from grid diagrams exactly when it is the invariant `τ` of the knot
filtration of the Heegaard Floer complex. -/
theorem KnotFloer.isGridTau_iff_isTau
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ) :
    KnotFloer.IsGridTau K m ↔ KnotFloer.IsTau K m :=
  (KnotFloer.isTau_iff_isGridTau_of_agreement
    Grid.Diagram.exists_isHatTau_and_isTau_iff_proved m).symm
