/-
The generators of a Spin^c structure form a class-closed set.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# The generators of a structure are closed under classes

Two generators of a diagram have one `Spin^c` structure exactly when a class of discs joins them,
so no class leads out of the generators of a structure.

## Main results

* `HeegaardFloer.isClassClosed_spinGenerators`
-/

open scoped Manifold ContDiff
open Set FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.AnalyticBridge (pointed data)
open FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticBridge (IsRegular)

noncomputable section

namespace FurtherProofs.RationalSurgery.HeegaardFloer

open _root_.HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)

/-- Classes of disks join the generators of a structure only with one another. -/
theorem isClassClosed_spinGenerators (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    FlavourLevels.IsClassClosed (pointed D hd) (D.spinGenerators s) := by
  rintro x y ⟨φ⟩
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  obtain ⟨ψ, -⟩ := exists_inverse_class ha hb hab x.2 y.2 φ
  exact ⟨fun hx => (SpinClass.mem_spinGenerators_iff_joined D hx).2 ⟨φ⟩,
    fun hy => (SpinClass.mem_spinGenerators_iff_joined D hy).2 ⟨ψ⟩⟩

end FurtherProofs.RationalSurgery.HeegaardFloer

end
