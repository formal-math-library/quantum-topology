/-
Heegaard Floer homology over the integers for two paths of almost complex structures.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedContinuation

/-!
# The homology does not depend on the path

For one diagram and one coherent system of orientations, all regular paths of almost complex
structures give isomorphic homology over the integers.  So the homology for a generic path is that
for any one generic path.

## Main results

* `HeegaardFloer.nonempty_integralHomology_equiv_of_isRegular`: two regular paths.
* `HeegaardFloer.holdsForGenericPath_integralHomology_equiv`: generic paths and one of them.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set FloerAnalysis FloerAnalysis.AnalyticBridge

noncomputable section

namespace HeegaardFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Regular paths have isomorphic homology over the integers**, for one system of orientations. -/
theorem nonempty_integralHomology_equiv_of_isRegular (hd : 0 < D.genus + 1 - 1)
    (hf : D.IsAdmissibleFor f s) (or : D.Orientations) {J J' : D.StructurePath}
    (hJ : IsRegular D hd J) (hJ' : IsRegular D hd J') :
    Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
      D.integralHomology or J' f (D.spinGenerators s)) := by
  have hμ := hasIndexPairing D (subset_refl (D.spinGenerators s))
  have hS : AdmitsFlavour (pointed D hd) (D.spinGenerators s) f := by
    by_cases h : (-1 : ℤ) ∈ f.levels
    · exact .inl (hasStrongDomainAntichain_of_isStronglyAdmissible (hf.1 h) hμ)
    · exact .inr ⟨hasDomainAntichain_of_isWeaklyAdmissible (hf.2 h) hμ,
        bddBelow_levels_of_neg_one_notMem h⟩
  obtain ⟨õ, hõ⟩ := exists_tamedExtension (A := data D hd) or
  rw [integralHomology_eq_tamedCount or õ hõ hJ hS.hasDomainAntichain,
    integralHomology_eq_tamedCount or õ hõ hJ' hS.hasDomainAntichain]
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact nonempty_tamedHomology_equiv_of_paths (data D hd) (by norm_num) ENNReal.ofNat_ne_top rfl
    (0 : Fin 1) hJ.1 hJ.2 hJ'.1 hJ'.2 õ (isClassClosed_spinGenerators hd s) hS

/-- The homology for a generic path is that for any given generic path. -/
theorem holdsForGenericPath_integralHomology_equiv (hd : 0 < D.genus + 1 - 1)
    (hf : D.IsAdmissibleFor f s) (or : D.Orientations) {J₀ : D.StructurePath}
    (hJ₀ : J₀ ∈ GenericPaths D) : D.HoldsForGenericPath fun J =>
      Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
        D.integralHomology or J₀ f (D.spinGenerators s)) :=
  AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath_isRegular D hd) fun _ hJ =>
    nonempty_integralHomology_equiv_of_isRegular hd hf or hJ
      (FloerTheory.GenericPaths.isRegular_of_mem hd hJ₀)

end HeegaardFloer
