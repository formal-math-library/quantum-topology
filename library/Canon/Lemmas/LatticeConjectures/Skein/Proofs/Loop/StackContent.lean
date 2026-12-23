/-
The three layers at a vertex at the end of the move, one upon the other.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackArches
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackLanes
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# The content of the box of a vertex

The arches beside the coupon, the lanes of the crossing over them and a layer over the lanes make
a diagram in the box of the vertex. Its figure in space is the loop on the whole stretch of every
chord up to the top of the crossing, the coupon, the legs up to there and the upper layer.

## Main results

* `LatticeConjectures.Skein.StackProfile.pts_archBoundary_tensor`: the row of the arches beside
  that of the coupon is the row below the lanes.
* `LatticeConjectures.Skein.StackProfile.exists_stackContent`: the diagram and its figure.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB
open LatticeConjectures.Skein.ThickGraph (loopPoint)
open LatticeConjectures.Skein.LabelledLanes (labelTracks)

noncomputable section

namespace LatticeConjectures.Skein.StackProfile

universe u w v

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {C : Type w} (K : StackProfile) (G : ThickGraph Γ)
  {v : V} {X : C} {dir : Bool} {up : E → Bool} {col : E → C} {n : ℕ}
  (e : Fin n ≃ StackLabel L p v)

/-- **The row below the lanes**: the points of the arches in the left half, those of the legs of
the coupon in the right half. -/
theorem pts_archBoundary_tensor {BC : Boundary C}
    (hBC : ∀ a, a ∈ BC.pts ↔ ∃ d : {d : D // Γ.vert d = v},
      a = ((1 / 2, 2 * K.rowAt (legPosition Γ G.base d.1) - 1), (1, 0),
        (G.legEnd up col d.1).1, (G.legEnd up col d.1).2)) :
    ((K.archBoundary G X dir v L p).tensor BC).pts =
      ((labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e).boundary 0).pts := by
  rw [boundary_stackLanes_zero]
  ext a
  constructor
  · rintro (⟨_, ⟨q, rfl⟩, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨Sum.inl q, by
        simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, archPlace,
          ThickGraph.stackPoint]⟩
    · obtain ⟨d, rfl⟩ := (hBC b).1 hb
      refine ⟨Sum.inr d, ?_⟩
      simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect,
        ThickGraph.lowPosition, ThickGraph.stackPoint, Prod.ext_iff]
      ring
  · rintro ⟨q | d, rfl⟩
    · exact Or.inl ⟨_, ⟨q, rfl⟩, by
        simp [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect, archPlace,
          ThickGraph.stackPoint]⟩
    · refine Or.inr ⟨_, (hBC _).2 ⟨d, rfl⟩, ?_⟩
      simp [Boundary.movePt, Block.rHalf, Block.app_rect, Block.lin_rect,
        ThickGraph.lowPosition, ThickGraph.stackPoint, Prod.ext_iff]
      ring

variable [DecidableEq V] [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The content of the box of a vertex**: the arches beside the coupon, the lanes and a layer
over them, stacked, and the figure of the stack in space. -/
theorem exists_stackContent (hK : 1 ≤ K.upright 1) {BC Y Z : Boundary C}
    (hBC : ∀ a, a ∈ BC.pts ↔ ∃ d : {d : D // Γ.vert d = v},
      a = ((1 / 2, 2 * K.rowAt (legPosition Γ G.base d.1) - 1), (1, 0),
        (G.legEnd up col d.1).1, (G.legEnd up col d.1).2))
    (DC : Diagram Boundary.empty BC) {S : Figure C}
    (hDC : DC.figure.map (K.stackBox G v ∘ fun q => (q.1, (1 + q.2.1) / 2, q.2.2 / 4)) =
      (⨆ d : {d : D // Γ.vert d = v}, curveFigureOn (Icc (3 / 4) (25 / 32))
        (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
        (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d.1, y, 0) (0, 0, 1))
        (outward (G.legEnd up col d.1).2) (G.legEnd up col d.1).1) ⊔ S)
    (hY : Y.pts =
      ((labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e).boundary 1).pts)
    (D₃ : Diagram Y Z) :
    ∃ (D₁ : Diagram (Boundary.empty.tensor Boundary.empty)
        ((K.archBoundary G X dir v L p).tensor BC))
      (D₂ : Diagram ((K.archBoundary G X dir v L p).tensor BC) Y)
      (D₁₂ : Diagram (Boundary.empty.tensor Boundary.empty) Y)
      (H : Diagram (Boundary.empty.tensor Boundary.empty) Z),
      (K.archData G X dir v hK L p).diagram.IsTensor DC D₁ ∧ D₁.IsStack D₂ D₁₂ ∧
        D₁₂.IsStack D₃ H ∧
        D₂.figure = (labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e).figure ∧
        H.figure.map (K.stackBox G v) =
          (⨆ k : ChordAt L p v, G.loopArc L p X dir
            (Icc (chordMidTime (k.1 : ℤ) - crossTime (61 / 64))
              (chordMidTime (k.1 : ℤ) + crossTime (61 / 64)))) ⊔ S ⊔
          (⨆ d : {d : D // Γ.vert d = v}, curveFigureOn (Icc (3 / 4) (61 / 64))
            (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
            (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d.1, y, 0) (0, 0, 1))
            (outward (G.legEnd up col d.1).2) (G.legEnd up col d.1).1) ⊔
          (D₃.figure.map (squeeze true)).map (K.stackBox G v) := by
  obtain ⟨D₁, hT⟩ := (K.archData G X dir v hK L p).diagram.exists_isTensor DC
  obtain ⟨D₂, hD₂⟩ := MovingPoints.exists_diagram
    (labelTracks (G.stackPoint X dir up col) (K.stackLanes G e) e) _ _
    (K.pts_archBoundary_tensor G e hBC) hY
  obtain ⟨D₁₂, hS⟩ := D₁.exists_isStack D₂
  obtain ⟨H, hS'⟩ := D₁₂.exists_isStack D₃
  refine ⟨D₁, D₂, D₁₂, H, hT, hS, hS', hD₂, ?_⟩
  have hsup : ∀ {A B E : Boundary C} {F : Diagram A B} {F' : Diagram B E} {F'' : Diagram A E},
      F.IsStack F' F'' →
        F''.figure = F.figure.map (squeeze false) ⊔ F'.figure.map (squeeze true) :=
    fun h => Prod.ext h.1 h.2
  have hbox : Differentiable ℝ (K.stackBox G v) :=
    differentiableOn_univ.1 ((K.isPositiveMap_stackBox G v).contDiffOn.differentiableOn (by simp))
  have hsq : ∀ top, Differentiable ℝ (squeeze top) := fun top p =>
    (hasFDerivAt_squeeze top p).differentiableAt
  have htube : Differentiable ℝ (Block.tube fun _ : ℝ => Block.rHalf) :=
    (Block.contDiff_tube contDiff_const).differentiable (by simp)
  have hright : (((DC.figure.map (Block.tube fun _ => Block.rHalf)).map (squeeze false)).map
      (squeeze false)).map (K.stackBox G v) =
      DC.figure.map (K.stackBox G v ∘ fun q => (q.1, (1 + q.2.1) / 2, q.2.2 / 4)) := by
    rw [Figure.map_map htube (hsq false), Figure.map_map ((hsq false).comp htube) (hsq false),
      Figure.map_map ((hsq false).comp ((hsq false).comp htube)) hbox]
    congr 1
    funext q
    refine congrArg (K.stackBox G v) ?_
    simp [squeeze, level, Block.tube, Block.rHalf, Block.app_rect, Prod.ext_iff]
    constructor <;> ring
  rw [hsup hS', hsup hS, hT, hD₂, Figure.map_sup, Figure.map_sup, Figure.map_sup,
    Figure.map_sup, Figure.map_sup, Figure.map_sup, hright, hDC, K.figure_stackLanes,
    figure_archData]
  have hlow : crossTime (25 / 32) = lowTime := rfl
  have hw : crossTime (25 / 32) ≤ crossTime (61 / 64) ∧ 0 ≤ crossTime (25 / 32) :=
    ⟨by
      have h := (image_crossTime ▸ mem_image_of_mem crossTime
        (left_mem_Icc.2 (by norm_num : (25 / 32 : ℝ) ≤ 61 / 64)))
      exact h.2, le_trans zero_le_one lowTime_spec.1.le⟩
  have hloop : ∀ c : ℝ, G.loopArc L p X dir (Icc (c - crossTime (61 / 64))
        (c + crossTime (61 / 64))) =
      G.loopArc L p X dir (Icc (c - crossTime (61 / 64)) (c - crossTime (25 / 32))) ⊔
        G.loopArc L p X dir (Icc (c - lowTime) (c + lowTime)) ⊔
        G.loopArc L p X dir (Icc (c + crossTime (25 / 32)) (c + crossTime (61 / 64))) := fun c => by
    rw [← hlow, ThickGraph.loopArc, ThickGraph.loopArc, ThickGraph.loopArc, ThickGraph.loopArc,
      ← curveFigureOn_union, ← curveFigureOn_union, Icc_union_Icc_eq_Icc (by linarith)
      (by linarith), Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  have hleg : Icc (3 / 4 : ℝ) (61 / 64) = Icc (3 / 4) (25 / 32) ∪ Icc (25 / 32) (61 / 64) :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  simp only [hloop, hleg, curveFigureOn_union, iSup_sup_eq]
  exact (fun m b t l r g d => by ac_rfl :
    ∀ m b t l r g d : Figure C,
      (m ⊔ (b ⊔ t)) ⊔ (l ⊔ r ⊔ g) ⊔ d = l ⊔ m ⊔ r ⊔ t ⊔ (b ⊔ g) ⊔ d) _ _ _ _ _ _ _

end LatticeConjectures.Skein.StackProfile
