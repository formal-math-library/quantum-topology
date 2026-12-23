/-
Lemmas only: the class of crossings depends on the curves alone.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Proofs.Assembly

/-!
# Classes depend on the curves only

In a balanced sutured manifold two diagrams with one surface and the same circles give a set of
crossings the same classes.

## Main results

* `FarFloer.Sutured.hasClassAt_iff_of_sameCurves`: the classes agree.
-/

open scoped Manifold ContDiff
open _root_.Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Classes depend on the curves only.**  In a balanced sutured manifold diagrams with the same
curves give every set of crossings the same classes. -/
theorem hasClassAt_iff_of_sameCurves (hγ : γ.IsBalanced) {D D' : BalancedDiagram γ}
    (h : D.SameCurves D') {P : Set M} {s : γ.Spinc} : D.HasClassAt P s ↔ D'.HasClassAt P s :=
  ⟨hasClassAt_of_sameCurves hγ.2.2 h,
    hasClassAt_of_sameCurves hγ.2.2 h.symm⟩

end FarFloer.Sutured

end
