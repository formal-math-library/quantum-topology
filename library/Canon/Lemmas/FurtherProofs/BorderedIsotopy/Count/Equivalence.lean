/-
The equivalence of the type A modules before and after a birth, from the analytic theorem.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CountedFinite
import Canon.Lemmas.FurtherProofs.BorderedBirth.Birth
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CountBoundary
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CountedCurves

/-!
# The equivalence of a birth

The counts of twisted curves of index zero are a morphism from the type A module of the lower
diagram to that of the diagram.  When the generators that are not lower come in pairs, joined by
small bigons, and the other curves increase a height, it is a homotopy equivalence.

## Main results

* `BorderedFloer.Isotopy.isHomotopyEquivalent_of_hasEvenEnds`: the equivalence.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer FloerAnalysis FurtherProofs

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}

/-- **The equivalence.** -/
theorem isHomotopyEquivalent_of_hasEvenEnds [Fintype H.lower.Generator] [Fintype H.Generator]
    {M M' : AInfinityModule (borderedDGA Z)} (hM : H.lower.IsTypeAModule J M)
    (hM' : H.toAnalyticBorderedDiagram.IsTypeAModule J M')
    (hadm : ∀ f, H.IsPeriodicDomain f → (∀ a ∈ H.endChart.source \ H.alphaSet, f a = 0) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support, 0 ≤ f a) →
        ∀ a ∉ H.alphaSet ∪ H.betaSet, f a = 0)
    (hends : H.HasEvenEnds J)
    (hlf : ∀ x y ρs, (countedCurves H.toAnalyticBorderedDiagram 1 (H.lowerOrbits J) x y ρs).Finite)
    (hfin : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
        IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 1 →
          (H.imageModuliSpace J x y n ρs).Finite)
    (hlow : ∀ x y ρs, lowerCount J (H.ofLower x) (H.ofLower y) ρs = H.lower.curveCount J x y ρs)
    {P : Type*} [Fintype P] (σ : H.Generator ≃ (H.lower.Generator ⊕ P) ⊕ P)
    (r : H.lower.Generator ⊕ P → ℝ)
    (hd : ∀ x, movingCount J (H.ofLower x) (σ.symm (.inl (.inl x))) [] = 1)
    (hd' : ∀ p, H.curveCount J (σ.symm (.inr p)) (σ.symm (.inl (.inr p))) [] = 1)
    (ht : ∀ x s, movingCount J (H.ofLower x) (σ.symm (.inl s)) [] ≠ 0 → .inl x ≠ s →
      r (.inl x) < r s)
    (ht' : ∀ p s, H.curveCount J (σ.symm (.inr p)) (σ.symm (.inl s)) [] ≠ 0 → .inr p ≠ s →
      r (.inr p) < r s) : M.IsHomotopyEquivalent M' := by
  obtain ⟨V, hVo, hp, hJ⟩ := exists_isOpen_split (H := H.toAnalyticBorderedDiagram) hM'.1
  have hV := hVo.mem_nhds hp
  refine isHomotopyEquivalent_of_birthCount (F := birthCount J)
    (fun x y ρs h => occupiedAfter_of_movingCount_ne_zero hV hJ h) σ r hd hd' ht ht'
    (fun x z ρs hne hc => ?_) hM hM'
  exact countBoundary_birthCount (isClassFamily_lowerOrbits hV hJ) (isClassFamily_tautMaps hV hJ)
    (isClassFamily_moduliSpace hV hJ) hlf
    (finite_countedCurves hV hJ hadm fun x y n ρs hne hm => (hends x y n ρs hne hm).1)
    (finite_counted (fun f hf h0 hpos => hadm f hf h0 fun a ha => hpos a fun h => ha (.inl h)) hV hJ
      hfin) hlow
    (fun x y ρs h => isChordChain_of_movingCount_ne_zero hV hJ h) hM'.1 hends x z hne hc

end BorderedFloer.Isotopy
