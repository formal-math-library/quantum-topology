/-
The triple of a turned two-handle as a triple placed at a side.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.SurgeredDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.ToBase

/-!
# The triple of a turned two-handle is placed

The triple of a two-handle turned around is placed at the lower side of its first diagram.  This is
a side of both manifolds, and the generators placed there are those of the diagram.

## Main result

* `FurtherProofs.ContactClass.isTurnedTriple_triple`
-/

open Set Function Topology HeegaardFloer FloerAnalysis
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FloerTheory.TriangleEdges (triple)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The sides of a diagram with analytic data. -/
private theorem side_eq {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation) :
    closure (interior D.lowerBody) = D.lowerBody ∧ interior D.lowerBody = D.upperBodyᶜ ∧
      (closure (interior D.upperBody))ᶜ = interior D.lowerBody := by
  have h := D.isDiagram.complexStructure.isHeegaardSplitting
  have h1 := (MOV.closure_interior_fst (M := X.toClosed) h).1
  have h2 := MOV.interior_fst_eq h
  refine ⟨h1, h2, ?_⟩
  rw [← interior_compl, ← closure_compl, ← h2, h1]

/-- The lower side of a diagram with circles is a side of the manifold. -/
private theorem isSide {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation)
    (hd : 0 < D.genus + 1 - 1) : MOV.IsSide (M := X.toClosed) (interior D.lowerBody) :=
  MOV.Stage.isSide_ofDiagram (M := X.toClosed) (D := AnalyticBridge.pointed D hd) rfl D.isDiagram

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  {h : W.IsTwoHandle T c} {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D₁ : AnalyticDiagram (-X.orientation)} {J : D₁.StructurePath}

/-- **The triple of a turned two-handle is placed** at the lower side of the diagram of the surgered
manifold. -/
theorem isTurnedTriple_triple (σ : TurnedTwoHandleTriple h D₀ J₀ D₁ J)
    (hd : 0 < D₀.genus + 1 - 1)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)) :
    IsTurnedTriple E (triple σ.toTripleData hd) (interior D₀.lowerBody) D₀.inclusion ∧
      (∀ s, placedGenerators (D := triple σ.toTripleData hd) (interior D₀.lowerBody)
        D₀.inclusion s = D₀.spinGenerators s) ∧
      MOV.IsSide (M := (reversed X₀).toClosed) (interior D₀.lowerBody) ∧
      MOV.IsSide (M := (reversed X).toClosed) (closure (interior D₁.upperBody))ᶜ ∧
      E.toBase ⁻¹' (closure (interior D₁.upperBody))ᶜ = interior D₀.lowerBody := by
  obtain ⟨hsurf, hlow, hupp⟩ := DualCore.toBase_diagram σ hE
  obtain ⟨⟨hlo, hup, -⟩, htube, -⟩ := σ.surfaceEquiv.2
  obtain ⟨hc₀, hu₀, -⟩ := side_eq (X := reversed X₀) D₀
  obtain ⟨-, hu₁, hv₁⟩ := side_eq (X := reversed X) D₁
  have hd₁ : 0 < D₁.genus + 1 - 1 := by
    obtain ⟨j, -⟩ := hlo.subset ⟨⟨0, hd⟩, rfl⟩
    exact j.pos
  have hpre : E.toBase ⁻¹' interior D₁.lowerBody = interior D₀.lowerBody := by
    rw [hu₀, hu₁]
    exact Set.ext fun y => not_congr (hupp y).symm
  have himage : (E.toBase '' interior D₀.lowerBody)ᶜ = D₁.upperBody := by
    rw [← hpre, image_preimage_eq _ E.toBase.surjective, hu₁, compl_compl]
  have hdisj : Disjoint E.tube.closedTube (closure (interior D₀.lowerBody)) := by
    rw [hc₀]
    exact disjoint_left.2 fun y hy hy' =>
      (htube ((E.toBase_mem_closedTube_iff y).2 hy)).2 ((hlow y).1 hy')
  have hu₀' : (interior D₀.lowerBody)ᶜ = D₀.upperBody := by rw [hu₀, compl_compl]
  have hpl : MOV.IsPlaced (M := (reversed X₀).toClosed)
      ((triple σ.toTripleData hd).pair 0 1 (by decide)) ∅ (interior D₀.lowerBody)
      D₀.inclusion := by
    have hs := D₀.isDiagram.complexStructure
    have hfr := (MOV.closure_interior_fst (M := (reversed X₀).toClosed) hs.isHeegaardSplitting).2
    refine ⟨hs.isEmbedding, hs.contMDiff, hs.injective_mfderiv, hs.range_eq.trans hfr.symm,
      MOV.isPositiveFrame_of_isSurfaceComplexStructure (M := (reversed X₀).toClosed) hs,
      fun i => ?_, fun i => ?_⟩
    · obtain ⟨F, hF, hFA, -, hFe⟩ := D₀.isDiagram.isPointed.lower_bounds i
      exact ⟨⟨F, hF.continuous⟩,
        Subset.trans hFA fun x hx => ⟨hc₀.symm.subset hx, notMem_empty x⟩, hFe⟩
    · obtain ⟨F, hF, hFA, -, hFe⟩ := D₀.isDiagram.isPointed.upper_bounds i
      refine ⟨⟨F, hF.continuous⟩, ?_, hFe⟩
      first
        | exact Subset.trans hFA hu₀'.symm.subset
        | exact Subset.trans hFA fun x hx => ⟨hu₀'.symm.subset hx, notMem_empty x⟩
  refine ⟨⟨rfl, isAdmissible_triple σ hd, hdisj, hpl, isPlaced_toBase hpl hdisj fun i => ?_⟩,
    fun s => ?_, isSide (X := reversed X₀) D₀ hd, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hup.subset ⟨i, rfl⟩
    obtain ⟨F, hF, hFu, -, hFc⟩ := D₁.isDiagram.isPointed.upper_bounds j
    have h1 : E.toBase ∘ D₀.inclusion ∘ σ.third i = D₁.inclusion ∘ σ.surfaceEquiv.1 ∘ σ.third i :=
      funext fun u => hsurf _
    show MOV.BoundsDiscIn _ (E.toBase ∘ D₀.inclusion ∘ σ.third i)
    rw [himage, h1]
    refine MOV.exists_disc_of_range_eq (f := D₁.inclusion ∘ D₁.upper j)
      (D₁.isDiagram.upper_isSmoothEmbedding j).isEmbedding
      (D₁.isDiagram.complexStructure.isEmbedding.continuous.comp
        (σ.surfaceEquiv.1.continuous.comp (σ.third_isSmoothEmbedding i).isEmbedding.continuous)) ?_
      ⟨⟨F, hF.continuous⟩, hFu, hFc⟩
    rw [range_comp, range_comp D₁.inclusion]
    exact image_mono hj.ge
  · rw [placedGenerators, hc₀, hu₀']
    exact Set.ext fun x => ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨0, hx⟩⟩
  · rw [hv₁]
    exact isSide (X := reversed X) D₁ hd₁
  · rw [hv₁, hpre]

end FurtherProofs.ContactClass

end
