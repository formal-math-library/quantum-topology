/-
The rings in the boxes at the middles of the edges, and a state with its probe outside them.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.BoxLines
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.PairRing

/-!
# Rings at the middles of the edges

The box that straightens the two encircled strands gives boxes at the middles of all edges that a
state and its probe cross straight. The rings alone in these boxes form a graph of space that
stays away from the middle lines of both layers, and with a state and its probe outside the boxes
the encircled strands are the middles of both layers and the rings.

## Main definitions

* `LatticeConjectures.Skein.ringExpr`: a ring alone in the middle of the cube.
* `LatticeConjectures.Skein.ThickGraph.ringGraph`: the rings.
* `LatticeConjectures.Skein.ThickGraph.pairShape`: a state and its probe outside the boxes.

## Main results

* `LatticeConjectures.Skein.ThickGraph.isCutBoxes_ringTube`: the boxes.
* `LatticeConjectures.Skein.ThickGraph.figure_ringGraph`,
  `LatticeConjectures.Skein.ThickGraph.exists_ringGraph_clearance`: the graph of the rings.
* `LatticeConjectures.Skein.ThickGraph.map_edgeBox_pairRing`: the encircled strands in a box.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB Filter
open scoped ContDiff Topology Manifold

noncomputable section

universe u v w

namespace LatticeConjectures.Skein

/-- Off the heights of the ring the box is, on the middle plane, the box of the edge with the
framing divided by `16`. -/
theorem ringTube_middle (y : ℝ) {t : ℝ} (ht : t ≤ 1 / 2 ∨ 3 / 4 ≤ t) :
    ringTube (1 / 2, y, t) = ringBox (1 / 2, y, t) ∧
      fderiv ℝ ringTube (1 / 2, y, t) (1, 0, 0) =
        (1 / 16 : ℝ) • fderiv ℝ ringBox (1 / 2, y, t) (1, 0, 0) := by
  obtain ⟨hs, -, hone⟩ := axisPath_spec
  have e : Block.tube axisPath (1 / 2, y, t) = (1 / 2, y, t) := by
    simp [Block.tube, hone t ht]
  refine ⟨?_, ?_⟩
  · have h := ringTube_tube_axisPath (1 / 2, y, t)
    rw [e] at h
    rw [h]
    simp [depthSquash]
  · have h := (ringTube_strands t).2.2 y
    rw [Block.fderiv_tube hs.contDiff, e] at h
    simpa [hone t ht] using h

/-- A ring alone in the middle of the cube. -/
def ringExpr {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (b : C) :
    RibbonDiagramB C (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
      FreeMonoidalCategory.unit :=
  (RibbonDiagramB.id _).comp
    ((RibbonDiagramB.encirclingLoop b).comp (RibbonDiagramB.id _))

/-- The figure of the ring alone is the ring of `LatticeConjectures.Skein.pairRing`. -/
theorem figure_ringExpr {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (b : C) : (ringExpr b).figure = ringFigure b := by
  simp [ringExpr, ringFigure, RibbonDiagramB.figure, RibbonDiagramB.boundary,
    Boundary.cylinder_empty, Figure.map_bot, -FreeMonoidalCategory.unit_eq_unit]

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {G : ThickGraph Γ} [Fintype E] {up : E → Bool}

/-- **The boxes of the rings are crossed straight** by a state at the place `1 / 4` and by a
probe at the place `3 / 4`. -/
theorem isCutBoxes_ringTube {P : Type} {ly : P → Bool} {pos : P → ℝ}
    (h : ∀ p, pos p = bif ly p then 3 / 4 else 1 / 4) :
    IsCutBoxes G up ly pos (G.edgeBox up ringTube) := by
  have hR := isPositiveMap_ringTube
  refine isCutBoxes_edgeBox ringTube_range (contDiffOn_univ.1 hR.contDiffOn)
    (fun q => hR.det_pos q (mem_univ q)) (injOn_univ.1 hR.injOn) fun p top => ?_
  have ho : IsOpen {t : ℝ | t < 1 / 2 ∨ 3 / 4 < t} :=
    isOpen_Iio.union isOpen_Ioi
  filter_upwards [ho.mem_nhds (show level top < 1 / 2 ∨ 3 / 4 < level top by
    cases top <;> norm_num [level])] with t ht
  obtain ⟨e1, e2⟩ := ringTube_middle (pos p) (ht.imp le_of_lt le_of_lt)
  obtain ⟨s1, s2, s3, s4⟩ := ringBox_strands t
  rw [e1, e2, h p]
  cases ly p
  · simp only [cond_false, s1, s3]
    exact ⟨by simp [layerHeight], by norm_num [layerFraming, outward]⟩
  · simp only [cond_true, s2, s4]
    exact ⟨by simp [layerHeight], by norm_num [layerFraming, outward]⟩

variable [Fintype D] [Fintype V] {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (G) (hΓ : Γ.IsTrivalent) (up)

omit [Fintype D] [Fintype V] in
/-- The boxes of the rings, with nothing crossing them. -/
theorem isCutBoxes_rings :
    IsCutBoxes G up (Empty.elim : Empty → Bool) Empty.elim (G.edgeBox up ringTube) :=
  isCutBoxes_ringTube fun p => p.elim

/-- **The rings**: one in the box at the middle of each edge. -/
def ringGraph (b : Fin (Fintype.card E) → C) : InManifold C spaceManifoldOrientation :=
  boxGraph (N := univ) isSpaceChart_id (isCutBoxes_rings G up).boxes (fun _ => subset_univ _)
    (isOuter_halfShape hΓ (ly := (Empty.elim : Empty → Bool)) (col := Empty.elim)
      (Function.injective_of_subsingleton _) (isCutBoxes_rings G up)
      (R := fun _ => RibbonDiagramB.boundary
        (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (fun _ => by
        rw [range_eq_empty]
        rfl)
      fun _ p => p.elim)
    (subset_univ _) fun j => ringExpr (b j)

/-- **The figure of the rings.** -/
theorem figure_ringGraph (b : Fin (Fintype.card E) → C) :
    (G.ringGraph up hΓ b).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (⨆ j, (ringFigure (b j)).map (G.edgeBox up ringTube j)) := by
  rw [ringGraph, figure_boxGraph,
    shapeFigure_halfShape (G := G) (Empty.elim : Empty → Bool) Empty.elim up hΓ fun _ p => p.elim,
    iSup_of_empty, bot_sup_eq]
  simp only [figure_ringExpr]

/-- **The rings stay away from the middle lines of both layers**, uniformly in their colours. -/
theorem exists_ringGraph_clearance :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : Fin (Fintype.card E) → C, ∀ y ∈ (G.ringGraph up hΓ b).support,
      ∃ e q, y = G.bandMap e q ∧ q ∈ bandDom ∧ q.1 ∈ Icc (3 / 8 : ℝ) (5 / 8) ∧
        ¬(|q.2.1| < ε ∧ |q.2.2| < ε) ∧ ∀ t : ℝ, q ≠ (t, 0, 3 / 4) := by
  obtain ⟨ε, hε, hclear⟩ := exists_ring_clearance (C := C)
  refine ⟨ε, hε, fun b y hy => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj (G.figure_ringGraph up hΓ b)
  rw [InManifold.support_eq_figure, h1, h2] at hy
  simp only [Prod.fst_iSup, Prod.snd_iSup, iSup_eq_iUnion, Figure.map, mem_union,
    mem_image, mem_iUnion] at hy
  have hsnd : ∀ b : C, (ringFigure b).2 = ∅ := fun b => by
    simp [ringFigure, Figure.map, RibbonDiagramB.figure_encirclingLoop_snd]
  rcases hy with ⟨_, ⟨_, ⟨j, z, hz, rfl⟩, rfl⟩, rfl⟩ | h
  swap
  · simp [hsnd] at h
  obtain ⟨hc1, hc2⟩ := hclear (b j) _ ⟨z, hz, rfl⟩
  have hzc : z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    obtain ⟨Λ, hΛ⟩ := (ringExpr (b j)).isDrawn
    rw [← figure_ringExpr, ← hΛ] at hz
    exact Λ.figure_subset_cube.1 z hz
  have hsat : satPoint z.1 = z.1 := by
    simp only [satPoint, (heightSat_values z.1.2.2).2
      ⟨by linarith [show (0 : ℝ) ≤ z.1.2.2 from hzc.1.2.2],
        by linarith [show z.1.2.2 ≤ 1 from hzc.2.2.2]⟩]
  have hm : (ringTube z.1).1 ∈ Icc (3 / 8 : ℝ) (5 / 8) := (mapsTo_ringTube hzc).1
  refine ⟨(Fintype.equivFin E).symm j,
    bandOrient (up ((Fintype.equivFin E).symm j)) (ringTube (satPoint z.1)), rfl,
    bandOrient_mem ringTube_range _ _, ?_⟩
  simp only [hsat] at hc1 hc2 ⊢
  cases up ((Fintype.equivFin E).symm j) <;> simp only [bandOrient, cond_true, cond_false]
  · refine ⟨⟨by linarith [hm.2], by linarith [hm.1]⟩, by simpa [abs_neg] using hc1,
      fun t h => hc2 (1 - t) ?_⟩
    simp only [Prod.mk.injEq, neg_eq_zero] at h
    exact Prod.ext (by change (ringTube z.1).1 = 1 - t; linarith [h.1])
      (Prod.ext h.2.1 h.2.2)
  · exact ⟨hm, hc1, hc2⟩

variable (colS colP : E → C) (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up colS v)
  (ψ : ∀ v, G.coupColour up colP v ⟶ 𝟙_ C)

/-- A state and its probe outside the boxes. -/
abbrev pairShape : Shape C :=
  G.halfShape (id : Bool → Bool) (fun p => bif p then colP else colS) up hΓ fun v p =>
    match p with
    | false => φ v
    | true => ψ v

/-- **A state and its probe are data outside the boxes of the rings.** -/
theorem isOuter_pairShape :
    IsOuter (G.edgeBox up ringTube)
      (fun j => RibbonDiagramB.boundary (pairRow (colS ((Fintype.equivFin E).symm j))
        (colP ((Fintype.equivFin E).symm j))))
      (fun j => RibbonDiagramB.boundary (pairRow (colS ((Fintype.equivFin E).symm j))
        (colP ((Fintype.equivFin E).symm j))))
      (G.pairShape up hΓ colS colP φ ψ) := by
  refine isOuter_halfShape hΓ (ly := (id : Bool → Bool))
    (col := fun p => bif p then colP else colS) (fun _ _ h => h)
    (isCutBoxes_ringTube (pos := fun p => bif p then 3 / 4 else 1 / 4) fun _ => rfl) (fun e => ?_) _
  rw [Equiv.symm_apply_apply]
  ext z
  simp only [RibbonDiagramB.boundary, mem_range, Bool.exists_bool, id_eq, cond_true,
    cond_false, Boundary.mem_tensor_pts_iff]
  simp [RibbonDiagramB.point, eq_comm]
  norm_num

omit [Fintype E] in
/-- **The figure of a state and its probe outside the boxes.** -/
theorem shapeFigure_pairShape :
    shapeFigure (G.pairShape up hΓ colS colP φ ψ) =
      G.layerFigure up false colS (fun v => Arrow.mk (φ v)) ⊔
        G.layerFigure up true colP (fun v => Arrow.mk (ψ v)) := by
  rw [pairShape, shapeFigure_halfShape (G := G) (id : Bool → Bool)
    (fun p => bif p then colP else colS) up hΓ _, iSup_bool_eq, sup_comm]
  rfl

omit [Fintype D] [Fintype V] in
/-- **The encircled strands in a box** are the middles of both layers and the ring. -/
theorem map_edgeBox_pairRing (e : E) (b : C) :
    (pairRing (colS e) (colP e) b).figure.map (G.edgeBox up ringTube (Fintype.equivFin E e)) =
      G.midFigure up e false (colS e) ⊔ G.midFigure up e true (colP e) ⊔
        (ringFigure b).map (G.edgeBox up ringTube (Fintype.equivFin E e)) := by
  have hP := axisPath_spec.1.contDiff
  have hR : ContDiff ℝ ∞ ringTube := contDiffOn_univ.1 isPositiveMap_ringTube.contDiffOn
  rw [figure_pairRing, Figure.map_sup]
  congr 1
  rw [show RibbonDiagramB.boundary (pairRow (colS e) (colP e)) =
      (RibbonDiagramB.point (colS e, true)).tensor (RibbonDiagramB.point (colP e, false)) from rfl,
    Boundary.tubeFigure_tensor _ _ hP, Figure.map_sup]
  have key : ∀ (m : Block) (X : C) (probe : Bool) (h : ℝ), m.app (1 / 2, 1 / 2) = (1 / 2, h) →
      m.lin (1, 0) = (1, 0) → h = (bif probe then 3 / 4 else 1 / 4) →
      ((RibbonDiagramB.point (X, !probe)).tubeFigure fun t => (axisPath t).comp m).map
          (G.edgeBox up ringTube (Fintype.equivFin E e)) = G.midFigure up e probe X := by
    intro m X probe h hm hl hh
    have hPm : ContDiff ℝ ∞ fun t => (axisPath t).comp m :=
      Block.contDiff_comp hP contDiff_const
    rw [(RibbonDiagramB.point (X, !probe)).tubeFigure_eq_iSup_curveFigure hPm,
      show (RibbonDiagramB.point (X, !probe)).pts = {((1 / 2, 1 / 2), (1, 0), X, !probe)} from rfl,
      iSup_singleton]
    simp only [Block.app_comp, Block.lin_comp, hm, hl]
    rw [show (fun t => ((((axisPath t).app (1 / 2, h)).1, ((axisPath t).app (1 / 2, h)).2, t) :
      ℝ × ℝ × ℝ)) = fun t => Block.tube axisPath (1 / 2, h, t) from rfl]
    refine map_edgeBox_eq_midFigure ringTube_range hR
      (isCutBoxes_rings G up).boxes
      (((Block.contDiff_tube hP).differentiable (by simp)).comp (by fun_prop)) e X
      fun T => ⟨rfl, rfl, ?_, 1, one_pos, ?_⟩
    · obtain ⟨s1, s2, -⟩ := ringTube_strands T
      cases probe <;> simp only [cond_true, cond_false] at hh <;> subst hh
      · simpa [layerHeight] using s1
      · simpa [layerHeight] using s2
    · obtain ⟨-, -, s3⟩ := ringTube_strands T
      obtain ⟨-, -, b3, b4⟩ := ringBox_strands T
      have e' := s3 h
      rw [Block.fderiv_tube hP] at e'
      simp only [zero_smul, add_zero] at e'
      rw [Function.comp_apply, e', one_smul]
      cases probe <;> simp only [cond_true, cond_false] at hh <;> subst hh
      · rw [b3]; norm_num [layerFraming, outward]
      · rw [b4]; norm_num [layerFraming, outward]
  exact congrArg₂ (· ⊔ ·)
    (key Block.lHalf (colS e) false (1 / 4) (by norm_num [Block.lHalf, Block.app_rect])
      (by norm_num [Block.lHalf, Block.lin_rect]) rfl)
    (key Block.rHalf (colP e) true (3 / 4) (by norm_num [Block.rHalf, Block.app_rect])
      (by norm_num [Block.rHalf, Block.lin_rect]) rfl)

end ThickGraph

end LatticeConjectures.Skein
