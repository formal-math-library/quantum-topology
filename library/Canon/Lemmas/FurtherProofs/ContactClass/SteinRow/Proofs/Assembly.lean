/-
Lemmas only: the non-vanishing theorem for Stein fillable structures from its parts.
-/
import Canon.Lemmas.FurtherNotions.GenericPaths.Membership
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.IntegralValues
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedMap

/-!
# The non-vanishing theorem from its parts

For a surgery on the binding of an open book with pages of genus at least two, the claims about
its class follow from two properties: the plus group of the fibred manifold is infinite cyclic, and
the triples of the two-handle have products that are not zero.

## Main results

* `FurtherProofs.ContactClass.forall_triple_of_parts`: the claims about one surgery.
* `FurtherProofs.ContactClass.forall_class_of_parts`: the same for the contact class of a
  structure that the open book supports.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set HeegaardFloer FloerAnalysis Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {π : X.carrier → ℂ}

/-- **The claims about one surgery.**  From the parts, every triple for generic paths has a class
modulo two that is not zero, some class over the integers reduces to it and none of these is
zero. -/
theorem forall_triple_of_parts [Fact (1 ≤ (3 : ℝ≥0∞))] {S : BindingSurgery X K π}
    (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) (hF : HasCyclicPlusGroup S)
    (hN : HasNonzeroProducts S)
    (D₀ : AnalyticDiagram (-S.result.orientation)) (D : AnalyticDiagram (-X.orientation)) :
    D₀.HoldsForGenericPath fun J₀ => D.HoldsForGenericPath fun J =>
      ∀ σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J,
        (∀ or₀ : D₀.Orientations,
          Nonempty (D₀.integralHomology or₀ J₀ Flavour.plus
            (D₀.spinGenerators S.canonicalClass) ≃+ ℤ) ∧
          (∃ a, D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a) ∧
          ∀ a b, D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a →
            D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) b →
              a = b ∨ a = -b) ∧
        (∀ or₀ : D₀.Orientations,
          ∃ (or : D.Orientations) (c : D.integralHomology or J Flavour.hat univ)
            (e : D.homology J Flavour.hat univ),
            IsCobordismClass.IsImage σ or₀ e ∧ AnalyticDiagram.ReducesModTwo c e) ∧
        ∀ (or₀ : D₀.Orientations) (e : D.homology J Flavour.hat univ),
          IsCobordismClass.IsImage σ or₀ e → e ≠ 0 ∧
            ∀ (or : D.Orientations) (c : D.integralHomology or J Flavour.hat univ),
              AnalyticDiagram.ReducesModTwo c e → c ≠ 0 := by
  by_cases hd : 0 < D₀.genus
  swap
  · exact ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun _ _ =>
      ⟨univ, isOpen_univ, trivial, univ, IsGδ.univ, dense_univ, fun _ _ σ =>
        absurd (pos_of_turnedTwoHandle σ) hd⟩⟩
  have h₁ := AnalyticDiagram.holdsForGenericPath_and (hF D₀ hd)
    (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_isPlusGenerator (D := D₀) S.canonicalClass)
      (holdsForGenericPath_isPlusGenerator_unique (D := D₀) S.canonicalClass))
  have h₂ := AnalyticDiagram.holdsForGenericPath_and
    (FloerTheory.ContactClass.holdsForGenericPath_countsReduce (D := D₀))
    (holdsForGenericPath_exists_isMap S.isTwoHandle D₀ D S.canonicalClass)
  have h₃ := AnalyticDiagram.holdsForGenericPath_and (hasIntegralValues S D₀ D)
    (FloerTheory.ContactClass.holdsForGenericPaths_ne_zero_of_reducesModTwo S.isTwoHandle D₀ D)
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and h₁
    (AnalyticDiagram.holdsForGenericPath_and h₂ h₃)) fun J₀ h => ?_
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and h.2.1.2
    (AnalyticDiagram.holdsForGenericPath_and h.2.2.1 h.2.2.2)) fun J h' σ => ?_
  have hF := h.1.1
  have hP := h.1.2.1
  have hc := h.2.1.1
  have : Finite D₀.Generator := AnalyticBridge.finite_generator D₀
  have hadm := (FloerTheory.ContactClass.isAdmissibleDiagram_of_turnedTwoHandle σ).1
  obtain ⟨m, hm, hne⟩ := h'.1 σ
  have hne := hne (hN D₀ J₀ D J σ)
  refine ⟨hF hadm, fun or₀ => ?_, fun or₀ e he => ?_⟩
  · obtain ⟨-, ⟨a, ha⟩, -⟩ := hF hadm or₀
    obtain ⟨g, hg', -⟩ :=
      ContactCurves.CobordismReduction.existsUnique_reducesModTwo (hc hadm or₀ _) a
    -- the class is also the reduction of one for orientations with values over the integers
    obtain ⟨or₁, or, hlift⟩ := h'.2.1 σ m hm
    obtain ⟨-, ⟨a₁, ha₁⟩, -⟩ := hF hadm or₁
    obtain ⟨g₁, hg₁, -⟩ :=
      ContactCurves.CobordismReduction.existsUnique_reducesModTwo (hc hadm or₁ _) a₁
    obtain rfl : g₁ = g := h.1.2.2 hadm or₀ g₁ g (hP hadm or₁ (hF hadm or₁).1 a₁ g₁ ha₁ hg₁)
      (hP hadm or₀ (hF hadm or₀).1 a g ha hg')
    obtain ⟨c, hc⟩ := hlift a₁ g₁ hg₁
    refine ⟨or, c, m g₁, ⟨hg, ⟨a, g₁, m, ha, hg', m, hm, rfl⟩, ?_⟩, hc⟩
    rintro or₂ a₂ g₂ _ ha₂ hg₂ ⟨m₂, hm₂, rfl⟩
    rw [isMap_unique_turned σ hm₂ hm, h.1.2.2 hadm or₂ g₂ g₁
      (hP hadm or₂ (hF hadm or₂).1 a₂ g₂ ha₂ hg₂) (hP hadm or₀ (hF hadm or₀).1 a g₁ ha hg')]
  · have he0 : e ≠ 0 := by
      obtain ⟨-, ⟨a, g, -, ha, hg', -⟩, he⟩ := he
      rw [← he or₀ a g m ha hg' ⟨m, hm, rfl⟩]
      exact hne g (hP hadm or₀ (hF hadm or₀).1 a g ha hg')
    exact ⟨he0, fun or c hc => h'.2.2 σ or c e hc he0⟩

/-- The claims about one surgery for a contact structure that the open book supports. -/
theorem forall_class_of_parts [Fact (1 ≤ (3 : ℝ≥0∞))]
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSupportingOpenBook X.orientation α K π) {S : BindingSurgery X K π}
    (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) (hF : HasCyclicPlusGroup S)
    (hN : HasNonzeroProducts S)
    (D₀ : AnalyticDiagram (-S.result.orientation)) (D : AnalyticDiagram (-X.orientation)) :
    D₀.HoldsForGenericPath fun J₀ => D.HoldsForGenericPath fun J =>
      ∀ σ : TurnedTwoHandleTriple S.isTwoHandle D₀ J₀ D J,
        (∀ or₀ : D₀.Orientations,
          Nonempty (D₀.integralHomology or₀ J₀ Flavour.plus
            (D₀.spinGenerators S.canonicalClass) ≃+ ℤ) ∧
          (∃ a, D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a) ∧
          ∀ a b, D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) a →
            D₀.IsHomogeneousGenerator or₀ J₀ (D₀.spinGenerators S.canonicalClass) b →
              a = b ∨ a = -b) ∧
        (∀ or₀ : D₀.Orientations,
          ∃ (or : D.Orientations) (c : D.integralHomology or J Flavour.hat univ)
            (e : D.homology J Flavour.hat univ),
            IsCobordismClass α σ or₀ e ∧ AnalyticDiagram.ReducesModTwo c e) ∧
        ∀ (or₀ : D₀.Orientations) (e : D.homology J Flavour.hat univ),
          IsCobordismClass α σ or₀ e → e ≠ 0 ∧
            ∀ (or : D.Orientations) (c : D.integralHomology or J Flavour.hat univ),
              AnalyticDiagram.ReducesModTwo c e → c ≠ 0 := by
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (FurtherNotions.GenericPaths.holdsForGenericPath_mem D₀) (forall_triple_of_parts hg hF hN D₀ D))
    fun J₀ h => ?_
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (FurtherNotions.GenericPaths.holdsForGenericPath_mem D) h.2) fun J h' σ => ?_
  obtain ⟨h₁, h₂, h₃⟩ := h'.2 σ
  refine ⟨h₁, fun or₀ => ?_, fun or₀ e he => h₃ or₀ e he.2.2.2⟩
  obtain ⟨or, c, e, he, hc⟩ := h₂ or₀
  exact ⟨or, c, e, ⟨hα, h.1, h'.1, he⟩, hc⟩

end FurtherProofs.ContactClass

end
