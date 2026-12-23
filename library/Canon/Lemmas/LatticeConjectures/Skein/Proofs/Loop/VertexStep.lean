/-
The diagram in the box of a vertex at the end of the move of a loop.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MovedPieces
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackCaps
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackContent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackCoupon
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackLines

/-!
# The diagram in the box of a vertex

The arches beside the coupon, the crossing over them and the caps over the crossing make one
diagram from the empty row to the top row of the box of a vertex. In space it is the part of a
state and of the moved loop at this vertex. Together with the lines between the boxes these
parts are the whole figure.

## Main results

* `LatticeConjectures.Skein.StackProfile.exists_stackDiagram`: the diagram, its three layers and
  its figure.
* `LatticeConjectures.Skein.ThickGraph.shapeFigure_union_movedRing_eq_lines`: a state and a moved
  loop are the parts at the vertices and the lines between their boxes.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein.ThickGraph (loopPoint)
open LatticeConjectures.Skein.LabelledLanes (labelTracks)

noncomputable section

namespace LatticeConjectures.Skein

universe u w v'

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {C : Type w} [Category.{v'} C]
  [MonoidalCategory C] [RightRigidCategory C]

namespace StackProfile

variable [DecidableEq V] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (K : StackProfile) (G : ThickGraph Γ) {v : V} {n : ℕ}
  (e : Fin n ≃ StackLabel L p v)

/-- **The diagram of the box of a vertex.** Over the arches beside a coupon with its legs stand
the lanes of the crossing and over these the caps and verticals; the stack is a diagram from the
empty row to the top row, and in the box it is the low layer, the crossing and the upper layer
of the vertex. -/
theorem exists_stackDiagram (hθ : TensorCat.IsRibbon θ) (hΓ : Γ.IsTrivalent)
    (hK : 17 / 16 < K.upright 1)
    (hplace : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1)
    (X : C) (dir : Bool) (up : E → Bool) (col : E → C)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v) :
    ∃ (BC : Boundary C) (hB : BC.IsCentred) (DC : Diagram Boundary.empty BC) (Y : Boundary C)
      (D₁ : Diagram (Boundary.empty.tensor Boundary.empty)
        ((K.archBoundary G X dir v L p).tensor BC))
      (D₂ : Diagram ((K.archBoundary G X dir v L p).tensor BC) Y)
      (D₁₂ : Diagram (Boundary.empty.tensor Boundary.empty) Y)
      (D₃ : Diagram Y (boundary (G.topRow L p v X dir up col)))
      (Λ : Diagram (Boundary.empty.tensor Boundary.empty)
        (boundary (G.topRow L p v X dir up col))),
      (∀ a, a ∈ BC.pts ↔ ∃ d : {d : D // Γ.vert d = v},
        a = ((1 / 2, 2 * K.rowAt (legPosition Γ G.base d.1) - 1), (1, 0),
          (G.legEnd up col d.1).1, (G.legEnd up col d.1).2)) ∧
      Arrow.mk (DC.presentedVal hθ Boundary.isCentred_empty hB) = Arrow.mk (φ v) ∧
      Y.IsCentred ∧
      Y.pts = ((labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e).boundary 1).pts ∧
      (K.archData G X dir v (le_trans (by norm_num) hK.le) L p).diagram.IsTensor DC D₁ ∧
      D₁.IsStack D₂ D₁₂ ∧ D₁₂.IsStack D₃ Λ ∧
      D₂.figure = (labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e).figure ∧
      D₃.graph.coupons = 0 ∧ (∀ r, D₃.graph.annular r = false) ∧ D₃.InCentrePlane ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D₃.strand r) s).2.2 = 0 →
        iteratedDeriv 2 (fun s => (D₃.strand r s).2.2) s < 0) ∧
      (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
        (deriv (D₃.strand r) s).2.2 = 0 → (deriv (D₃.strand r) s').2.2 = 0 → s = s') ∧
      (∀ i : StackLabel L p v, i.corner = false → ∃ r e e',
        D₃.strand r (level e) = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level false) ∧
        D₃.strand r (level e') = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level true)) ∧
      (∀ i j : StackLabel L p v, i ≠ j → ∀ r e e',
        D₃.strand r (level e) = ((1 / 2 : ℝ), K.rowAt (G.topPosition i), level false) →
        D₃.strand r (level e') = ((1 / 2 : ℝ), K.rowAt (G.topPosition j), level false) →
        ∃ q q' : LoopEnd L p v, i = Sum.inl q ∧ j = Sum.inl q' ∧ q.1.2.1 = true ∧
          q'.1 = joinPoint q.1) ∧
      Λ.figure.map (K.stackBox G v) =
        G.lowLayer L p X dir up col φ v ⊔ G.crossLayer L p X dir up col v ⊔
          G.topLayer L (K.upright 1) p X dir up col v := by
  obtain ⟨BC, hB, DC, hBC, hDC, hval⟩ :=
    G.exists_couponStack K hθ hΓ up col v (le_trans (by norm_num) hK.le) (φ v)
  have hY := K.boundary_stackLanes_one (G := G) e (G.stackPoint X dir up col)
  set Y := (labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e).boundary 1
  have hA : Y.pts = range fun i : StackLabel L p v => K.topPoint G X dir up col i := hY
  have hYc : Y.IsCentred := by
    rintro a ha
    rw [hA] at ha
    obtain ⟨i, rfl⟩ := ha
    exact ⟨rfl, rfl⟩
  have hZ : (boundary (G.topRow L p v X dir up col)).pts =
      (fun i : StackLabel L p v => K.topPoint G X dir up col i) '' {i | i.corner = false} := by
    ext a
    rw [G.mem_boundary_topRow hplace]
    constructor
    · rintro ⟨⟨q | d, hi⟩, rfl⟩
      · exact ⟨Sum.inl q, hi, rfl⟩
      · exact ⟨Sum.inr d, rfl, rfl⟩
    · rintro ⟨q | d, hi, rfl⟩
      · exact ⟨⟨Sum.inl q, hi⟩, rfl⟩
      · exact ⟨⟨Sum.inr d, trivial⟩, rfl⟩
  obtain ⟨D₃, h0, hann, hcen, hneg, huniq, hvert, hpair, hD₃⟩ :=
    ThickGraph.exists_stackCaps K hK X dir up col Y (boundary (G.topRow L p v X dir up col)) hA hZ
  obtain ⟨D₁, D₂, D₁₂, Λ, hT, hS, hS', hD₂, hfig⟩ :=
    K.exists_stackContent G e (le_trans (by norm_num) hK.le) hBC DC hDC rfl D₃
  refine ⟨BC, hB, DC, Y, D₁, D₂, D₁₂, D₃, Λ, hBC, hval, hYc, rfl, hT, hS, hS', hD₂, h0, hann, hcen,
    hneg, huniq, hvert,
    hpair, ?_⟩
  have hleg : Icc (3 / 4 : ℝ) (61 / 64) = Icc (3 / 4) (25 / 32) ∪ Icc (25 / 32) (61 / 64) :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [show Λ.figure.map (K.stackBox G v) = _ from hfig, hD₃]
  simp only [ThickGraph.lowLayer, ThickGraph.crossLayer, ThickGraph.topLayer,
    ThickGraph.loopArc_chord, hleg,
    curveFigureOn_union, iSup_sup_eq]
  exact (fun b l r a f c T => by ac_rfl : ∀ b l r a f c T : Figure C,
    (b ⊔ (l ⊔ r)) ⊔ a ⊔ (f ⊔ c) ⊔ T = b ⊔ (f ⊔ a) ⊔ (l ⊔ r ⊔ c) ⊔ T) _ _ _ _ _ _ _

end StackProfile

namespace ThickGraph

variable [Fintype V] [Fintype E] {G : ThickGraph Γ} (hΓ : Γ.IsTrivalent) (up : E → Bool)
  (col : E → C) (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v)

/-- **A state and a moved loop are the parts at the vertices and the lines between their
boxes.** -/
theorem shapeFigure_union_movedRing_eq_lines (X : C) (dir : Bool) (p : P) {top : ℝ}
    (htop : top ∈ Ioc (1 : ℝ) (3 / 2)) :
    shapeFigure (unionShape (G.stateShape hΓ up col φ) (G.movedRing L X dir p 1)) =
      (⨆ i, curveFigureOn (Icc ((top - 1) / 4) (1 - (top - 1) / 4))
        (G.lanePoint (lineEdge L p i) (G.lineU L p i))
        (G.laneFraming (lineEdge L p i) (G.lineU L p i))
        (outward (G.lineDir L p dir up i)) (Sum.elim (fun _ => X) col i)) ⊔
      ⨆ v, G.lowLayer L p X dir up col φ v ⊔ G.crossLayer L p X dir up col v ⊔
        G.topLayer L top p X dir up col v := by
  rw [shapeFigure_stateShape_union_movedRing hΓ up col φ X dir p htop, iSup_laneLayer, sup_comm]

end ThickGraph

end LatticeConjectures.Skein
