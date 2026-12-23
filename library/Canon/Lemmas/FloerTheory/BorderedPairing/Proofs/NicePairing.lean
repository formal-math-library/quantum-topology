/-
The pairing theorem for nice bordered diagrams.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.BorderedFloer.Boundedness.Modules
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.FloerTheory.BorderedNice.Proofs.Counts
import Canon.Lemmas.FloerTheory.BorderedPairing.Proofs.Combine
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerDoubling

/-!
# Pairing nice diagrams

Near the complex structure of the surface a nice bordered diagram counts its rigid domains, so
every generic property is shared by a structure with these counts.  Hence two admissible nice
diagrams have such structures whose bounded modules have as box tensor product the hat complex of
the glued diagram at a generic path (Lipshitz, Ozsváth and Thurston, pairing through nice
diagrams).

## Main results

* `FloerTheory.BorderedPairing.exists_countsRigid_of_generic`: rigid counts at a generic structure.
* `FloerTheory.BorderedPairing.exists_nice_pairing`: the pairing for nice diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The complex structure of the surface is a structure split over every set. -/
theorem exists_constant_structure (H : AnalyticBorderedDiagram Z) (V : Set H.Surface) :
    ∃ j : H.structuresSplitOver V, ∀ (s : ℝ) (a : H.Surface) (v : ℂ),
      ((j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a v : ℂ) = Complex.I * v := by
  refine ⟨⟨fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ),
    ComplexStructurePath.isAlmostComplexPath_smul_I, fun s _ => ⟨fun a v hv => ?_,
      fun _ _ _ => rfl⟩⟩, fun _ _ _ => rfl⟩
  change 0 < ((starRingEnd ℂ) v * (Complex.I * v)).im
  have h : (starRingEnd ℂ) v * (Complex.I * v) = Complex.I * (Complex.normSq v : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  rw [h, Complex.I_mul_im, Complex.ofReal_re]
  exact Complex.normSq_pos.2 hv

/-- **A generic property is shared by a structure that counts rigid domains**: these form a
neighbourhood of the complex structure of the surface. -/
theorem exists_countsRigid_of_generic {H : AnalyticBorderedDiagram Z} (hnice : IsNiceBordered H)
    {P : H.StructureFamily → Prop} (hP : H.HoldsForGenericStructure P) :
    ∃ J ∈ H.admissibleStructures, P J ∧ CountsRigid H J := by
  obtain ⟨V, h₁, h₂, h₃⟩ := exists_splitRegion H
  obtain ⟨j, hj⟩ := exists_constant_structure H V
  obtain ⟨G, -, hGd, hG⟩ := hP V h₁ h₂ h₃
  obtain ⟨U, hU, hUo, hjU⟩ := eventually_nhds_iff.1
    (BorderedNice.eventually_countsRigid hnice (h₁.mem_nhds h₂) h₃ j hj)
  obtain ⟨K, hKU, hKG⟩ := hGd.inter_open_nonempty U hUo ⟨j, hjU⟩
  exact ⟨K.1, ⟨V, h₁.mem_nhds h₂, K.2⟩, hG K hKG, hU K hKU⟩

variable {W : PointedMatchedCircle k} {H₁ : AnalyticBorderedDiagram W.reverse}
  {H₂ : AnalyticBorderedDiagram W}

/-- **The pairing theorem for nice diagrams.**  Two admissible nice diagrams whose generic
structures have modules have structures with any given generic properties and bounded modules
whose box tensor product is, for a generic path on the glued diagram, homotopy equivalent to its
hat complex. -/
theorem exists_nice_pairing (hd : 0 < H₁.genus + H₂.genus) (h₁ : IsNiceBordered H₁)
    (h₂ : IsNiceBordered H₂) (hd₂ : 2 ≤ H₁.genus + H₂.genus) (ha₁ : H₁.IsAdmissible)
    (ha₂ : H₂.IsAdmissible) {P₁ : H₁.StructureFamily → Prop} {P₂ : H₂.StructureFamily → Prop}
    (hP₁ : H₁.HoldsForGenericStructure P₁) (hP₂ : H₂.HoldsForGenericStructure P₂)
    (hA : H₁.HoldsForGenericStructure fun J => ∃ M, H₁.IsTypeAModule J M)
    (hD : H₂.HoldsForGenericStructure fun J => ∃ N, H₂.IsTypeDStructure J N) :
    ∃ (J₁ : H₁.StructureFamily) (J₂ : H₂.StructureFamily)
      (M : AInfinityModule (borderedDGA W.reverse)) (N : TypeDStructure (borderedDGA W.reverse)),
      P₁ J₁ ∧ P₂ J₂ ∧ H₁.IsTypeAModule J₁ M ∧ M.IsBounded ∧ H₂.IsTypeDStructure J₂ N ∧
        N.IsBounded ∧ ∀ A : AnalyticData (gluedDiagram H₁ H₂ hd), A.HoldsForGenericPath fun J =>
          IsChainHomotopyEquivalent ((gluedDiagram H₁ H₂ hd).hatDifferential J)
            (boxDifferential M N) := by
  obtain ⟨J₁, -, ⟨hp₁, M, hM, hMb⟩, hJ₁⟩ := exists_countsRigid_of_generic h₁
    (holdsForGenericStructure_and H₁ hP₁
      (Boundedness.holdsForGenericStructure_bounded_typeA ha₁ hA))
  obtain ⟨J₂, -, ⟨hp₂, N, hN, hNb⟩, hJ₂⟩ := exists_countsRigid_of_generic h₂
    (holdsForGenericStructure_and H₂ hP₂
      (Boundedness.holdsForGenericStructure_bounded_typeD ha₂ hD))
  refine ⟨J₁, J₂, M, N, hp₁, hp₂, hM, hMb, hN, hNb, fun A => ?_⟩
  obtain ⟨G, hG, hGd, hcounts⟩ := counts_in_nice_diagrams_polygonDomain
    (gluedDiagram H₁ H₂ hd) A (isNiceDiagram_gluedDiagram H₁ H₂ hd h₁ h₂)
  refine ⟨G, hG, hGd, fun J hJ => isChainHomotopyEquivalent_boxDifferential H₁ H₂ hd h₁ h₂ hd₂
    (BP.hasIndexFormula _) hJ₁ hJ₂ hM hN fun x y φ hfree hind => ?_⟩
  exact ⟨fun f hf hpoly => ((hcounts J hJ x y φ hfree hind).1 f hf hpoly).2,
    (hcounts J hJ x y φ hfree hind).2⟩

end FloerTheory.BorderedPairing
