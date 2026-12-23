/-
A disc of the model of a long neck together with its bounds.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# A disc of a long neck with its bounds

The comparison of the discs of a long neck with those of the diagram runs along a sequence of
parameters.  A term of the sequence is a model, one of its discs between the generators of two
given ones with a given multiplicity, a lift of its sum in the torus of small Dirichlet integral
and the centres of the squares off which it is split with the sum near the cross.

## Main definitions

* `FloerAnalysis.Stab.NeckDisc`: a term of such a sequence.
* `FloerAnalysis.Stab.NeckDisc.outer`: the tuple of the points outside.
* `FloerAnalysis.Stab.NeckDisc.offSquares`: the times away from the squares.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- A disc of a long neck of parameter `t` with area at most `K M`, a lift of its sum of Dirichlet
integral at most `ε` and twice the multiplicity at the basepoint of
the setup many centres of squares of radius `δ`. -/
structure NeckDisc (S : StabSetup D A J) (B : ℝ) (K : ℝ≥0) (χ : AngleTorus → ℝ)
    (O : Set (SymmetricProductSpace D.Surface D.d)) (x y : D.Generator) (k : Fin D.k → ℕ) (M : ℕ)
    (t δ ε : ℝ) where
  /-- The coordinate of the model. -/
  c : BoundaryCoordinates D.Surface 1
  /-- Its image is the disc of radius four. -/
  target : (c.coord 0).target = ball 0 4
  /-- It avoids the circles and the basepoints. -/
  disjoint : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)
  /-- The cut-off. -/
  β : ℂ → ℝ
  /-- The data of the model. -/
  data : AnalyticData (modelDiagram D c target disjoint)
  /-- The path of the model. -/
  path : MinusContinuation.DiagramPath (modelDiagram D c target disjoint)
  /-- The map of the symmetric products. -/
  Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))
  /-- It is a long neck. -/
  isNeckModel : IsNeckModel S B K χ O t c target disjoint β data path Θ
  /-- The class of the disc. -/
  class' : WhitneyClass (torus (range ∘ (modelDiagram D c target disjoint).lower))
    (torus (range ∘ (modelDiagram D c target disjoint).upper))
    (modelGenerator target disjoint x).1 (modelGenerator target disjoint y).1
  /-- Its multiplicities at the basepoints. -/
  isClassMultiplicity : ∀ i, IsClassMultiplicity (range ∘ (modelDiagram D c target disjoint).lower)
    (range ∘ (modelDiagram D c target disjoint).upper)
    (oldMap c (D.w i)) class' (k i)
  /-- The disc. -/
  disc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))
  /-- It is a disc of the path. -/
  mem_moduliSpace : disc ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c target disjoint).d → ℂ) path
    (torus (range ∘ (modelDiagram D c target disjoint).lower))
    (torus (range ∘ (modelDiagram D c target disjoint).upper))
    (modelGenerator target disjoint x).1 (modelGenerator target disjoint y).1 class'
  /-- Its area is bounded. -/
  area_le : (∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip, ENNReal.ofReal
    (areaDensity data.metric (stripForm disc ∘ Complex.equivRealProdCLM) z)) ≤ K * M
  /-- The lift of the sum. -/
  lift : ℝ × ℝ → ℂ
  /-- It is continuous on the strip. -/
  continuousOn_lift : ContinuousOn lift (Icc (0 : ℝ) 1 ×ˢ univ)
  /-- It lifts the sum. -/
  proj_lift : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (lift z) =
    torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm disc z)
  /-- Its Dirichlet integral is small. -/
  dirichlet_le : ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength lift z) ≤
    ENNReal.ofReal ε
  /-- The centres of the squares. -/
  centre : Fin (2 * k S.index) → ℝ × ℝ
  /-- Off the squares the disc is split and the sum is near the cross. -/
  split_and_near : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ < dist z (centre i)) →
    stripForm disc z ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3))
      (disjoint_outerPiece_innerSide c S.coord _)).target ∧
    torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm disc z) ∈
      crossNbhd (1 / 2)

variable {S : StabSetup D A J} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {x y : D.Generator} {k : Fin D.k → ℕ} {M : ℕ}
  {t δ ε : ℝ}

/-- The tuple of the points outside, where the disc is split. -/
def NeckDisc.outer (U : NeckDisc S B K χ O x y k M t δ ε) (z : ℝ × ℝ) :
    SymmetricProductSpace D.Surface D.d :=
  ((splitChart (d := D.d) (outerPiece U.c S.coord (t ^ 3))
    (isOpen_innerSide U.c S.coord (t ^ 3))
    (disjoint_outerPiece_innerSide U.c S.coord _)).symm (stripForm U.disc z)).1

/-- The times farther than `δ` from all centres. -/
def NeckDisc.offSquares (U : NeckDisc S B K χ O x y k M t δ ε) : Set (ℝ × ℝ) :=
  {z | ∀ i, δ < dist z (U.centre i)}

/-- These times form an open set. -/
theorem NeckDisc.isOpen_offSquares (U : NeckDisc S B K χ O x y k M t δ ε) :
    IsOpen U.offSquares := by
  simp only [NeckDisc.offSquares, setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_id.dist continuous_const)

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
