/-
Families of paths of a diagram as straight tamed joinings.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberJoining
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Inputs of the signs of continuation

The paths of the data of a diagram contain the complex structure and their scalings, and a family
of them that joins two paths is a straight tamed joining.  So a coherent system of orientations of
the diagram orients the linearised continuation equations of such a family.

## Main results

* `HeegaardFloer.AnalyticDiagram.isNearlySymmetricPathFor_scaled`: scaled paths of the data.
* `HeegaardFloer.AnalyticDiagram.isNearlySymmetricPathFor_complexPath`: the complex structure.
* `HeegaardFloer.AnalyticDiagram.isStraightJoining`: joining families.
-/

open scoped Manifold ContDiff
open Set FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace HeegaardFloer.AnalyticDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- Scaling a path of the data by a constant keeps it one. -/
theorem isNearlySymmetricPathFor_scaled
    {J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
      (Scaling.scaledPath (fun _ _ => c) J) := by
  obtain ⟨J₀, ⟨-, -, -, hdiag, -, -, hg⟩, -⟩ := D.exists_isNearlySymmetric
  exact Scaling.isNearlySymmetricPathFor_scaledPath hdiag hg hJ contMDiffOn_const fun _ _ _ => hc

/-- The complex structure is a path of the data. -/
theorem isNearlySymmetricPathFor_complexPath :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
      (complexPath (D.genus + 1 - 1) D.SymProduct) := by
  obtain ⟨J₀, -, hJ₀⟩ := D.exists_isNearlySymmetric
  exact scaledPath_zero (d := D.genus + 1 - 1) (X := D.SymProduct) (fun _ => J₀) ▸
    D.isNearlySymmetricPathFor_scaled hJ₀ (left_mem_Icc.2 zero_le_one)

/-- **A joining family of paths of the data is a straight tamed joining.** -/
theorem isStraightJoining (hd : 0 < D.genus + 1 - 1) {J J' : D.StructurePath}
    {K : ℝ → D.StructurePath} {T : ℝ} (h : Continuation.IsPathJoining K J J' T)
    (hK : ∀ t, (data D hd).IsPath (K t)) :
    Continuation.IsStraightJoining (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) K T where
  tamed t := D.isTamedPath (hK t)
  eq_bot t ht := (h.eq_bot t ht).trans (h.eq_bot (-T) le_rfl).symm
  eq_top t ht := (h.eq_top t ht).trans (h.eq_top T le_rfl).symm
  contDiffOn := h.contDiffOn
  straightα t _ hz := TorusChart.exists_straightening_lower
    (data D hd).toNearlySymmetricData (hK t) hz
  straightβ t _ hz := TorusChart.exists_straightening_upper
    (data D hd).toNearlySymmetricData (hK t) hz

end HeegaardFloer.AnalyticDiagram
