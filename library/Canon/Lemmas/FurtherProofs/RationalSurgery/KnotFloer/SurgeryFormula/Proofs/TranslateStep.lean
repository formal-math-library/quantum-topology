/-
In the position of a translate the map of a move is injective.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TranslateInputs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.StepTranslate

/-!
# The map of a step is injective

In the position of a translate the hat map of the first corners commutes with the differentials
and reflects boundaries, for generic paths near the complex structure and generic families.

## Main results

* `KnotFloer.SurgeryFormula.exists_generic_injective_of_position`: in a position.
-/

noncomputable section

open Set Filter Function Topology HeegaardFloer Finsupp FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open scoped Manifold TensorProduct

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The hat map of `θ` between the first two pairs of a quadruple commutes with the differentials
and reflects boundaries for generic paths of three pairs near the complex structure and generic
families over the triangle. -/
def IsGenericallyInjective {Q : MultiDiagram 4} (Δ : MultiAnalyticData Q)
    (θ : Q.Generator 1 2) : Prop :=
  ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q.Surface Q.d)),
    ∃ G₁ G G₂ : (ℝ → ∀ x : SymmetricProductSpace Q.Surface Q.d,
        TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin Q.d → ℂ) x) → Prop,
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath G₁ ∧
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath G ∧
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath G₂ ∧
      ∀ J₁ ∈ O, ∀ J ∈ O, ∀ J₂ ∈ O, (Δ.pairData 0 1 (by decide)).IsPath J₁ →
        (Δ.pairData 1 2 (by decide)).IsPath J → (Δ.pairData 0 2 (by decide)).IsPath J₂ →
        G₁ J₁ → G J → G₂ J₂ →
        HoldsForGenericTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J J₂ fun K =>
            let f := triangleMap (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 2) Q.w K
              ∘ₗ (TensorProduct.mk (ZMod 2) _ _).flip (single θ 1)
            f ∘ₗ (Q.pair 0 1 (by decide)).hatDifferential J₁ =
                (Q.pair 0 2 (by decide)).hatDifferential J₂ ∘ₗ f ∧
              ∀ v, (Q.pair 0 1 (by decide)).hatDifferential J₁ v = 0 →
                f v ∈ LinearMap.range ((Q.pair 0 2 (by decide)).hatDifferential J₂) →
                v ∈ LinearMap.range ((Q.pair 0 1 (by decide)).hatDifferential J₁)

/-- **In the position of a translate the map of the first corners is injective.** -/
theorem exists_generic_injective_of_position {Q : MultiDiagram 4} {Δ : MultiAnalyticData Q}
    {θ : Q.Generator 1 2} {θ' : Q.Generator 2 3} {θ'' : Q.Generator 1 3}
    {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d))}
    (P : IsTranslatePosition Δ θ θ' θ'' e O) (hadm : Q.IsAdmissible) :
    IsGenericallyInjective Δ θ := by
  obtain ⟨G₁, G, G₂, h₁, h, h₂, hf⟩ := exists_generic_injective_of_translate Δ P.acyclic P.diag
    P.mem_nhds P.cycle P.cycle' P.top P.one (Δ.holdsForGenericPaths_triangleFacts (z := ∅) hadm
      (fun p hp => absurd hp (Finset.notMem_empty p)) fun _ _ => Finset.sum_empty)
  exact ⟨O, P.mem_nhds, G₁, G, G₂, h₁, h, h₂,
    fun J₁ j₁ J j J₂ _ p₁ p p₂ => hf J₁ j₁ J j J₂ p₁ p p₂⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
