/-
The two triples of a twisted frame are placed in the two manifolds.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.TunnelDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.Triples

/-!
# The triples of a twisted frame

In the quadruple of a twisted frame the first two families are a diagram of the surgered manifold.
With the middle family they are a triple of the surgery on the binding of the new open book, and
with the longitude family one of the surgery on the old binding.

## Main results

* `FurtherProofs.ContactClass.IsTwistedFrame.isTurnedTriple_middle`
* `FurtherProofs.ContactClass.IsTwistedFrame.isTurnedTriple_longitude`
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FloerTheory.TriangleEdges (triple)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open DualCore

section Triple

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  {h : W.IsTwoHandle T c} {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J}
  {t : ℕ} {F : TriangleFrame D₀.Surface t} {i k : Fin (D₀.genus + 1 - 1)} {G : ℝ × ℝ → D₀.Surface}
  {γ : Circle → D₀.Surface} {s₀ δ : ℝ} {χ : ℝ → ℝ} {Q L : Set D₀.Surface}
  {circ : D₀.Surface → Fin (t + 1)} {lo hi : D₀.Surface → ℝ}
  {ch : D₀.Surface → OpenPartialHomeomorph (univ : Set D₀.Surface) ℂ}
  {q : D₀.Surface → ZMod 4 → D₀.Surface} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- The first two families are a diagram of the surgered manifold. -/
theorem IsTwistedFrame.isPlaced [Nonempty D₀.Surface]
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (hlow : ∀ j, ∃ l, range (F.lower j) = range (D₀.lower l))
    (hs : F.IsSmall Q L circ lo hi ch q hε hε') (hS : Surface.IsOfType D₀.Surface (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (Manifold3.circleSet (F.families hε hε' i))ᶜ) :
    MOV.IsPlaced (M := (reversed X₀).toClosed) ((F.quadruple hs hS hc).pair 0 1 (by decide)) ∅
      (interior D₀.lowerBody) D₀.inclusion := by
  have h0 := (isTurnedTriple_triple σ i.pos hE).1.placed
  have hι := h0.isEmbedding
  obtain ⟨-, -, -, ⟨⟨-, ⟨hlo, -⟩, -, ⟨hup, -⟩, -⟩, -⟩, -⟩ := σ.surfaceEquiv.2
  refine ⟨hι, h0.contMDiff, h0.injective_mfderiv, h0.range_eq, h0.oriented, fun j => ?_,
    fun j => ?_⟩
  · obtain ⟨l, hl⟩ := hlow j
    refine MOV.exists_disc_of_range_eq (f := D₀.inclusion ∘ D₀.lower l)
      (g := D₀.inclusion ∘ F.lower j) (hι.comp (hlo l).isEmbedding)
      (hι.continuous.comp (F.lower_isSmoothEmbedding j).isEmbedding.continuous) ?_ (h0.lower_null l)
    rw [range_comp, range_comp, hl]
  · obtain ⟨l, hl⟩ : ∃ l, range (F.meridianSystem j) = range (D₀.upper l) := by
      induction j using Fin.lastCases with
      | last => exact ⟨i, by rw [TriangleFrame.meridianSystem, Fin.snoc_last, hF.meridian]⟩
      | cast j =>
        obtain ⟨l, -, hl⟩ := hF.tunnel j
        exact ⟨l, by rw [TriangleFrame.meridianSystem, Fin.snoc_castSucc, hl]⟩
    refine MOV.exists_disc_of_range_eq (f := D₀.inclusion ∘ D₀.upper l)
      (g := D₀.inclusion ∘ F.meridianSystem j) (hι.comp (hup l).isEmbedding)
      (hι.continuous.comp (F.isSmoothEmbedding_meridianSystem j).isEmbedding.continuous) ?_
      (h0.upper_null l)
    rw [range_comp, range_comp, hl]

/-- **The triple with the middle family** belongs to the surgery on the knot. -/
theorem IsTwistedFrame.isTurnedTriple_middle [Nonempty D₀.Surface]
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ)
    (hE : ∀ y, E.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (hlow : ∀ j, ∃ l, range (F.lower j) = range (D₀.lower l))
    (hs : F.IsSmall Q L circ lo hi ch q hε hε') (hS : Surface.IsOfType D₀.Surface (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (Manifold3.circleSet (F.families hε hε' i))ᶜ)
    (hadm : (F.quadruple hs hS hc).IsAdmissible) :
    IsTurnedTriple E ((F.quadruple hs hS hc).face ![0, 1, 2] (by decide) (by norm_num))
      (interior D₀.lowerBody) D₀.inclusion := by
  obtain ⟨h0, -⟩ := isTurnedTriple_triple σ i.pos hE
  have h1 := hF.isPlaced hE hlow hs hS hc
  refine ⟨rfl, FloerNaturality.isAdmissible_face hadm _ _, h0.disjoint, h1,
    isPlaced_toBase h1 h0.disjoint fun j => ?_⟩
  have h2 : E.toBase ∘ D₀.inclusion = surfaceMap σ := funext (toBase_diagram σ hE).1
  have h3 : MOV.BoundsDiscIn D.upperBody ((E.toBase ∘ D₀.inclusion) ∘ F.middleSystem hε hε' j) := by
    rw [h2]
    exact hF.boundsDiscIn_middleSystem hε (hs.lt_half.trans (by norm_num)) hs.le_radius j
  rw [image_toBase_lowerBody σ hE, MOV.interior_fst_eq
    D.isDiagram.complexStructure.isHeegaardSplitting, compl_compl]
  exact h3

end Triple

variable {N X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {B : DualTube N X (backTurn T)} {E : DualTube X X₀ B.tube} {W : BasedCobordism X X₀}
  {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle B.tube c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J}
  {t : ℕ} {F : TriangleFrame D₀.Surface t} {i k : Fin (D₀.genus + 1 - 1)} {G : ℝ × ℝ → D₀.Surface}
  {γ : Circle → D₀.Surface} {s₀ δ : ℝ} {χ : ℝ → ℝ} {Q L : Set D₀.Surface}
  {circ : D₀.Surface → Fin (t + 1)} {lo hi : D₀.Surface → ℝ}
  {ch : D₀.Surface → OpenPartialHomeomorph (univ : Set D₀.Surface) ℂ}
  {q : D₀.Surface → ZMod 4 → D₀.Surface} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **The triple with the longitude family** belongs to the surgery on the old binding. -/
theorem IsTwistedFrame.isTurnedTriple_longitude [Nonempty D₀.Surface]
    (hN : ∀ p, ∃ φ, IsSpaceChart N p φ) (hTo : T.PreservesOrientation N.orientation)
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ)
    (hE : ∀ y, E.toBase y ∉ B.tube.closedTube → W.bordism.outEnd y = c (E.toBase y, 1))
    (hlow : ∀ j, ∃ l, range (F.lower j) = range (D₀.lower l))
    (hs : F.IsSmall Q L circ lo hi ch q hε hε') (hS : Surface.IsOfType D₀.Surface (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (Manifold3.circleSet (F.families hε hε' i))ᶜ)
    (hadm : (F.quadruple hs hS hc).IsAdmissible) :
    IsTurnedTriple (skipTube B E)
      ((F.quadruple hs hS hc).face ![0, 1, 3] (by decide) (by norm_num))
      (interior D₀.lowerBody) D₀.inclusion := by
  obtain ⟨h0, -⟩ := isTurnedTriple_triple σ i.pos hE
  have h1 := hF.isPlaced hE hlow hs hS hc
  have hdisj : Disjoint (skipTube B E).tube.closedTube (closure (interior D₀.lowerBody)) := by
    rw [skipTube, Knot.Tube.closedTube_twist]
    exact h0.disjoint
  refine ⟨rfl, FloerNaturality.isAdmissible_face hadm _ _, hdisj, h1,
    isPlaced_toBase h1 hdisj fun j => ?_⟩
  have h2 : ((skipTube B E).toBase '' interior D₀.lowerBody)ᶜ = B.toBase '' D.upperBody := by
    show (B.toBase ∘ E.toBase '' interior D₀.lowerBody)ᶜ = _
    rw [image_comp, image_toBase_lowerBody σ hE, MOV.interior_fst_eq
      D.isDiagram.complexStructure.isHeegaardSplitting, image_compl_eq B.toBase.bijective,
      compl_compl]
  have h3 : (skipTube B E).toBase ∘ D₀.inclusion = B.toBase ∘ surfaceMap σ :=
    funext fun x => congrArg B.toBase ((toBase_diagram σ hE).1 x)
  have h4 : MOV.BoundsDiscIn (B.toBase '' D.upperBody)
      (((skipTube B E).toBase ∘ D₀.inclusion) ∘ F.longitudeSystem ε j) := by
    rw [h3]
    exact hF.boundsDiscIn_longitudeSystem hN hTo ε j
  rw [h2]
  exact h4

end FurtherProofs.ContactClass

end
