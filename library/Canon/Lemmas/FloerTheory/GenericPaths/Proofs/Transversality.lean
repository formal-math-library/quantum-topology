/-
Transversally cut out moduli spaces of every class at a generic path near the complex structure.
-/
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity
import Canon.Lemmas.HeegaardFloer.PointTransverse

/-!
# Transversality of every class at a generic path

Theorem 3.4 of Ozsváth and Szabó: for a generic path of nearly symmetric structures near the
complex structure the moduli space of every class of discs, of whatever index, is cut out
transversally.  A disc between two generators is either not constant, and is then regular for a
generic path, or is the constant disc at a generator, which is regular for every path.

## Main results

* `FloerTheory.GenericPaths.holdsForGenericPath_isTransverse`: at a generic path of analytic data.
* `FloerTheory.GenericPaths.exists_isTransverse_mem`: in every neighbourhood of the complex
  structure there is such a path.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.GenericPaths

section Pointed

variable {D : PointedDiagram} (A : AnalyticData D)

/-- **Generic transversality.**  For a generic path of analytic data the moduli space of every
class of discs is cut out transversally. -/
theorem holdsForGenericPath_isTransverse :
    A.HoldsForGenericPath (FloerAnalysis.GenericPaths.IsTransverse SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact TR.holdsForGenericPath_regularDiscs A hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A))
    fun J hreg => GenusOneExample.isTransverse_of_smoothDiscs (TR.hasSmoothDiscs A) hp hp' J hreg

end Pointed

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- Every open set of structures about the complex structure contains the values of a nearly
symmetric path whose moduli spaces are cut out transversally. -/
theorem exists_isTransverse_mem
    {W : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)} (hW : IsOpen W)
    (hW0 : complexStructure D.SymProduct ∈ W) :
    ∃ J : D.StructurePath,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
        (∀ r ∈ Icc (0 : ℝ) 1, J r ∈ W) ∧
        FloerAnalysis.GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) J := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · obtain ⟨F, hF⟩ := D.exists_isNearlySymmetric
    have : Subsingleton D.SymProduct := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
      exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)
    exact ⟨complexStructurePath D.SymProduct,
      ComplexStructurePath.isNearlySymmetricPathFor_smul_I hF.1.2.2.2.1 D.metric,
      fun _ _ => hW0,
      fun _ _ φ => PointModel.isTransverseClass (d := D.genus + 1 - 1) _ _ _ hd _ φ⟩
  have hP : D.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ W :=
    ⟨W, hW, hW0, univ, IsGδ.univ, dense_univ, fun J _ => ⟨J.2.1, fun s hs => (J.2.2 s hs).2⟩⟩
  obtain ⟨J, ⟨hJ, hJW⟩, hJT⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hd hP
      (holdsForGenericPath_isTransverse (AnalyticBridge.data D hd)))
  exact ⟨J, hJ, hJW, hJT⟩

end FloerTheory.GenericPaths
