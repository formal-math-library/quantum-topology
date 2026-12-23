/-
Lemmas only: the hat complexes of a diagram of a knot at its two basepoints.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Assembly
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.ExchangedDiagram
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.KnotComplexes
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.UnmarkedData

/-!
# The two hat complexes of a diagram

A diagram of a knot with two basepoints has two filtered hat complexes: that of the diagram, and
that of the exchanged diagram with the conjugate path.  For a generic path both are equivalent to
the hat complex of one path on a reference diagram.

## Main results

* `FurtherNotions.LinkKnotFloer.holdsForGenericPath_areHatEquivalent_both`.
-/

open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
  {K : Knot.Link (𝓡 3) Y 1}
  (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)

/-- **Both hat complexes** of an admissible diagram of a knot are, for a generic path, those of one
path of any generic kind on a reference diagram. -/
theorem holdsForGenericPath_areHatEquivalent_both {P : PointedDiagram} {p : P.Surface}
    (hP : IsReference o K P p) (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissible)
    (A₀ : AnalyticData P)
    {Good : (ℝ → ∀ x : SymmetricProductSpace P.Surface P.d,
      TangentSpace 𝓘(ℝ, Fin P.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin P.d → ℂ) x) → Prop}
    (hGood : A₀.HoldsForGenericPath Good) :
    D.HoldsForGenericPath fun J => ∃ J₀, Good J₀ ∧
      AreHatEquivalent P J₀ {p} (AnalyticBridge.pointed D hd) J {z} ∧
      AreHatEquivalent P J₀ {p} (exchanged hK hd)
        (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)
        {toConj D.Surface D.basepoint} := by
  have hDa : (AnalyticBridge.pointed D hd).IsAdmissible := by
    rw [PointedDiagram.isAdmissible_ofComplex_iff, range_const]
    exact hD
  obtain ⟨hF₁, he₁⟩ :=
    hP.areEquivalentForAllData rfl (AnalyticBridge.isKnotDiagramOf_pointed D hd hK) hDa
  obtain ⟨hF₂, he₂⟩ := hP.areEquivalentForAllData rfl (isKnotDiagramOf_exchanged hK hd)
    (isAdmissible_exchanged hK hd hF₁)
  -- one path of the reference diagram serves both
  obtain ⟨G, G', hG, hG', he⟩ := areEquivalentForAllData_refl BDC.moveInputs hP.isFiltered A₀ A₀
  have h₁ := holdsForGenericPath_exists_areHatEquivalent BDC.moveInputs he₁ hF₁ A₀ hG
    (AnalyticBridge.data D hd).toNearlySymmetricData (AnalyticBridge.data D hd).disjoint_closure
  have h₂ := holdsForGenericPath_exists_areHatEquivalent BDC.moveInputs he₂ hF₂ A₀
    (Link.holdsForGenericPath_and hGood hG') (exchangedData hK hd)
    (conjugateDiagram D).disjoint_closure
  have h₁' : D.HoldsForGenericPath fun J => ∃ J₀, G J₀ ∧
      AreHatEquivalent P J₀ {p} (AnalyticBridge.pointed D hd) J {z} :=
    AnalyticBridge.holdsForGenericPath_of_data D hd h₁
  have h₂' : (conjugateDiagram D).HoldsForGenericPath fun J => ∃ J₀, (Good J₀ ∧ G' J₀) ∧
      AreHatEquivalent P J₀ {p} (exchanged hK hd) J {toConj D.Surface D.basepoint} := by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    rw [inter_univ]
    exact h₂
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and h₁'
    (holdsForGenericPath_of_conjugateDiagram D (P := fun J => ∃ J₀, (Good J₀ ∧ G' J₀) ∧
      AreHatEquivalent P J₀ {p} (exchanged hK hd)
        (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J)
        {toConj D.Surface D.basepoint}) (fun J hJ => ?_) h₂'))
    fun J ⟨⟨J₁, hJ₁, e₁⟩, J₂, hJ₂, e₂⟩ =>
      ⟨J₂, hJ₂.1, (he J₁ J₂ hJ₁ hJ₂.2).symm.trans e₁, e₂⟩
  exact (congrArg (fun J' : (conjugateDiagram D).StructurePath => ∃ J₀, (Good J₀ ∧ G' J₀) ∧
    AreHatEquivalent P J₀ {p} (exchanged hK hd) J' {toConj D.Surface D.basepoint})
    (conjPath_symm_conjPath (isAntiBiholomorphic_conjugateHomeomorph D).symm J)).mpr hJ

end FurtherNotions.LinkKnotFloer

end
