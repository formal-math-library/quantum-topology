/-
The bend of a sphere is a connected sum with a torus.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SphereBend
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.TorusSum
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendIdentification
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramPlaced
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex

/-!
# The bend of a sphere as a connected sum

The surface of a diagram of genus zero is the surface of a diagram of genus one, bent off the
basepoint, without the two circles and with a point put in: so the new surface is the connected sum
with a torus, and away from the centre of the bend nothing has changed.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_sphereSum`: the sum.
-/

open Set Topology Function Metric HeegaardFloer FloerAnalysis Canon.BirthModel Bridge.Stable
  FloerAnalysis.Grid FloerAnalysis.BendLevel
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {X : BasedThreeManifold}

/-- **The bend of a sphere** off the basepoint is a connected sum with a torus. -/
theorem exists_sphereSum (D : AnalyticDiagram X.orientation) (hg : D.genus = 0) {V : Set X.carrier}
    {ψ : OpenPartialHomeomorph X.carrier Space} (hB : IsBendIn D.upperBodyᶜ V ψ)
    (hw : D.inclusion D.basepoint ∉ ψ.source) :
    ∃ (E : AnalyticDiagram X.orientation) (q : D.Surface) (α β : Circle → E.Surface)
      (f : OpenPartialHomeomorph D.Surface E.Surface), E.lowerBody = closure V ∧
      E.upperBody = Vᶜ ∧ IsTorusSum q α β f ∧ D.inclusion q = ψ.symm 0 ∧
      range (range ∘ E.lower) = {range α} ∧ range (range ∘ E.upper) = {range β} ∧
      f D.basepoint = E.basepoint ∧
      (∀ x, (D.inclusion x ∈ ψ.source → 71 ≤ ‖ψ (D.inclusion x)‖) →
        E.inclusion (f x) = D.inclusion x) ∧
      E.inclusion E.basepoint = D.inclusion D.basepoint ∧
      IsPreconnected (range E.inclusion \ (E.inclusion '' (range α ∪ range β))) := by
  obtain ⟨E, hE, hEl, hEu, hl, hu, hb, hconn⟩ := exists_bentDiagram D hg hB hw
  have hsc := D.isDiagram.complexStructure
  have hsc' := E.isDiagram.complexStructure
  have hH := hsc.isHeegaardSplitting
  have hH' := hsc'.isHeegaardSplitting
  have hU : interior D.lowerBody = D.upperBodyᶜ := MOV.interior_fst_eq hH
  have hV : interior E.lowerBody = V := by rw [MOV.interior_fst_eq hH', hEu, compl_compl]
  have hchart : MOV.IsBendChart (M := X.toClosed) ∅ D.upperBodyᶜ V ψ :=
    ⟨hB.mem_maximalAtlas, by rw [hB.target_eq]; exact subset_univ _, hB.mem_iff, hB.mem_iff_out,
      disjoint_empty _⟩
  have hS := FloerTheory.GradingDefect.isOfType_surface D
  have hS' := FloerTheory.GradingDefect.isOfType_surface E
  have := hS.compactSpace
  have := hS.connectedSpace
  have := hS'.compactSpace
  have hr : range D.inclusion = frontier D.upperBodyᶜ := by
    rw [hsc.range_eq, frontier_compl_snd hH]
  have hr' : range E.inclusion = frontier V := by
    rw [hsc'.range_eq, hEl, hEu, hB.closure_inter_compl]
  obtain ⟨q, f, α, β, c, hq, hsrc, htgt, hf, hf', hor, hα, hβ, hαψ, hβψ, hαβ, hX, -, hfix⟩ :=
    MOV.exists_bendIdentification (M := X.toClosed) hB.isFlatSide hchart hsc.isEmbedding
      hsc.contMDiff hsc.injective_mfderiv hr
      (fun x v hv => MOV.isPositiveFrame_of_isSurfaceComplexStructure (M := X.toClosed) hsc x v
        (hU.symm ▸ hv))
      hsc'.isEmbedding hsc'.contMDiff hsc'.injective_mfderiv hr'
      (fun x v hv => MOV.isPositiveFrame_of_isSurfaceComplexStructure (M := X.toClosed) hsc' x v
        (hV.symm ▸ hv))
  have hi := hsc'.isEmbedding.injective
  have hrα : E.inclusion '' range α = ψ.symm '' range (ovalLoop 1 1) := by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext hαψ)
  have hrβ : E.inclusion '' range β = ψ.symm '' range (ovalLoop (-1) 2) := by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext hβψ)
  have hcirc : ∀ {n : ℕ} (a : Fin n → Circle → E.Surface) (δ : Circle → E.Surface),
      (range fun i => range (E.inclusion ∘ a i)) = {E.inclusion '' range δ} →
      range (range ∘ a) = {range δ} := fun a δ h => by
    refine hi.image_injective.image_injective ?_
    rw [image_singleton, ← h, ← range_comp]
    exact congrArg range (funext fun i => (range_comp _ _).symm)
  refine ⟨E, q, α, β, f, hEl, hEu, ⟨hα, hβ, ⟨c, hαβ⟩, hX, hsrc, htgt, hf, hf', hor⟩, hq,
    hcirc _ _ (hl.trans (congrArg singleton hrα.symm)),
    hcirc _ _ (hu.trans (congrArg singleton hrβ.symm)),
    hi ((hfix _ fun hs => absurd hs hw).2.trans hb.symm), fun x hx => (hfix x hx).2, hb, ?_⟩
  rw [image_union, hrα, hrβ, ← image_union, ovals_eq, hr']
  exact hconn

end FurtherTheory.FloerNaturality.Placement

end
