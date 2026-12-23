/-
Closed diagrams in the 3-sphere as decorated cobordisms, with a column around one of their parts.
-/
import Canon.DGGPR.CobordismFunctor
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.DGGPR.InCube
import Canon.Lemmas.RibbonGraph.ArcsPush
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.SphereGraph
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# The 3-sphere with the graph of a closed diagram

A closed diagram drawn in the 3-sphere is a decorated cobordism from the empty surface to itself.
The closure of a strand with an expression `E` on it shows `E` in a cube, with straight ribbons in
the column below and above, and does not depend on `E` elsewhere.

## Main definitions

* `DGGPR.sphereCobordism`: the 3-sphere with the graph of a closed diagram.
* `DGGPR.plugged`: the closure of a strand with an expression on it.
* `DGGPR.besideStrand`: the closure of a strand with a circle beside it.
* `DGGPR.place`: the place of the cube of this expression.

## Main results

* `DGGPR.figure_sphereCobordism`: the figure of the graph in the 3-sphere.
* `DGGPR.figure_plugged`: the figure of the closure around the cube.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The 3-sphere is connected. -/
theorem connectedSpace_sphere : ConnectedSpace (BordismB.sphere 2).carrier := by
  have := isConnected_iff_connectedSpace.1 (isConnected_sphere (E := EuclideanSpace ℝ (Fin 4)) (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  exact CGP.SphereUnknot.toHalf.surjective.connectedSpace CGP.SphereUnknot.toHalf.continuous

/-- The inverse stereographic projection to the 3-sphere over the half-space. -/
def sphereChart (p : ℝ × ℝ × ℝ) : (BordismB.sphere 2).carrier :=
  CGP.SphereUnknot.toHalf (Knot.stereoInv !₂[p.1, p.2.1, p.2.2])

theorem injective_sphereChart : Function.Injective sphereChart :=
  CGP.SphereUnknot.toHalf.injective.comp (by
    rw [stereoInv_coords_eq]
    exact injective_stereoInv_ofCoords3)

theorem contMDiff_sphereChart : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ sphereChart :=
  (Manifold.OverHalfSpace.diffeomorph (2 + 1)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1 + 1))) 1) ∞).contMDiff.comp
      contMDiff_stereoInv_coords

theorem preservesAt_sphereChart (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (BordismB.sphere 2).orientation sphereChart p :=
  (Manifold.ModelChange.preserves_equiv_comp_iff _ _
    (contMDiff_stereoInv_coords.mdifferentiable (by simp))).2 preserves_stereoInv_coords p

variable [RightRigidCategory C]

/-- The 3-sphere with the graph of a closed diagram and the weight `n`. -/
def sphereCobordism (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty where
  toBordismB := BordismB.sphere 2
  graph :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := G
      nhd := univ
      chart := fun _ => sphereChart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := subset_univ _
      contMDiffOn_chart := fun _ => contMDiff_sphereChart.contMDiffOn
      injOn_chart := fun _ => injective_sphereChart.injOn
      preservesAt_chart := fun _ p _ => preservesAt_sphereChart p
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  weight := n

/-- The figure of the graph in the 3-sphere. -/
theorem figure_sphereCobordism (G : Diagram (Boundary.empty : Boundary C) Boundary.empty) (n : ℤ) :
    (sphereCobordism G n).graph.figure = Figure.image (𝓡∂ (2 + 1)) sphereChart G.figure := by
  refine (iSup_pos univ_nonempty : (sphereCobordism G n).graph.figure = _).trans ?_
  congr 1
  exact Prod.ext (sep_eq_self_iff_mem_true.2 fun z hz => support_subset_openCube_of_pts_eq_empty G
    rfl rfl (G.fst_mem_support_of_mem_figure hz)) rfl

variable {V : C} {X Y : FreeMonoidalCategory (C × Bool)}

/-- The closure of a strand that splits by `b` into the row `X`, runs through the expression `E` and
returns by `t`. -/
def plugged (b : RibbonDiagramB C (.of (V, true)) X) (E : RibbonDiagramB C X Y)
    (t : RibbonDiagramB C Y (.of (V, true))) : RibbonDiagramB C .unit .unit :=
  (((b.comp (.id _)).comp (E.comp (.id _))).comp t).closure

/-- The closure of a strand of colour `P` with an expression on it that ends in a pair of opposite
ends of colour `X` beside the strand, closed by an arc. -/
def besideStrand (P X : C) (E : RibbonDiagramB C (.tensor .unit (.of (P, true)))
    (.tensor (.tensor (.of (X, false)) (.of (X, true))) (.of (P, true)))) :
    RibbonDiagramB C .unit .unit :=
  plugged (.struct (λ_ _).inv) E (((RibbonDiagramB.cap X).tensor (.id _)).comp (.struct (λ_ _).hom))

/-- The place of the cube of `E` in the closure. -/
def place (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 / 2, 17 / 32 + p.2.2 / 64)

theorem place_eq : place = squeeze true ∘ squeeze false ∘ (Block.tube fun _ => Block.lHalf) ∘
    squeeze false ∘ squeeze false ∘ squeeze true ∘ squeeze false := by
  funext p
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [place, squeeze, Block.tube, Block.lHalf, level, Block.app_rect, Function.comp_apply,
      if_true, if_false, Bool.false_eq_true] <;> ring

theorem injective_place : Function.Injective place := fun p q h => by
  obtain ⟨h₁, h₂, h₃⟩ : p.1 = q.1 ∧ p.2.1 / 2 = q.2.1 / 2 ∧
      17 / 32 + p.2.2 / 64 = 17 / 32 + q.2.2 / 64 := by
    simpa [place, Prod.ext_iff] using h
  exact Prod.ext h₁ (Prod.ext (by linarith) (by linarith))

theorem contDiff_place : ContDiff ℝ ∞ place := by
  unfold place
  fun_prop

theorem preservesAt_place (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) place p := by
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((1 / 64 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have h : place = fun p => L p + (0, 0, 17 / 32) := by
    funext p
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [place, L] <;> ring
  refine preservesAt_space_of_det3_pos ?_
  rw [h, (L.hasFDerivAt.add_const _).fderiv]
  norm_num [L, det3]

/-- The parts of the closure outside of the column of `E`. -/
def frame (b : RibbonDiagramB C (.of (V, true)) X) (t : RibbonDiagramB C Y (.of (V, true))) :
    Figure C :=
  (RibbonDiagramB.cup V).figure.map (squeeze false) ⊔
    (((((((b.figure.map (squeeze false)).map (squeeze false)).map (squeeze false) ⊔
      t.figure.map (squeeze true)).map (squeeze false) ⊔
      (RibbonDiagramB.twist (.of (V, true)) : RibbonDiagramB C _ _).figure.map (squeeze true)).map
        (Block.tube fun _ => Block.lHalf)) ⊔
      (RibbonDiagramB.id (.of (V, false)) : RibbonDiagramB C _ _).figure.map
        (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
      ((RibbonDiagramB.crossing (.of (V, true)) (.of (V, false))).comp
        (RibbonDiagramB.cap V)).figure.map (squeeze true)).map (squeeze true)

/-- The closure shows `E` in its place, with straight ribbons below and above. -/
theorem figure_plugged (b : RibbonDiagramB C (.of (V, true)) X) (E : RibbonDiagramB C X Y)
    (t : RibbonDiagramB C Y (.of (V, true))) :
    (plugged b E t).figure = frame b t ⊔
      ((RibbonDiagramB.boundary X).cylinder.map fun p => (p.1, p.2.1, p.2.2 - 1)).map place ⊔
        E.figure.map place ⊔
      ((RibbonDiagramB.boundary Y).cylinder.map fun p => (p.1, p.2.1, p.2.2 + 1)).map place := by
  have dp : Differentiable ℝ place := contDiff_place.differentiable (by simp)
  have d : ∀ b, Differentiable ℝ (squeeze b) := fun b =>
    (contDiff_squeeze b).differentiable (by simp)
  have dl : Differentiable ℝ (Block.tube fun _ => Block.lHalf) :=
    (Block.contDiff_tube_const Block.lHalf).differentiable (by simp)
  have key : ∀ (b c : Bool) (F : Figure C), ((((((F.map (squeeze b)).map (squeeze c)).map
      (squeeze false)).map (squeeze false)).map (Block.tube fun _ => Block.lHalf)).map
        (squeeze false)).map (squeeze true) = F.map (squeeze true ∘ squeeze false ∘
          (Block.tube fun _ => Block.lHalf) ∘ squeeze false ∘ squeeze false ∘ squeeze c ∘
            squeeze b) := fun b c F => by
    have h₁ := (d c).comp (d b)
    have h₂ := (d false).comp h₁
    have h₃ := (d false).comp h₂
    have h₄ := dl.comp h₃
    have h₅ := (d false).comp h₄
    rw [Figure.map_map (d b) (d c), Figure.map_map h₁ (d false), Figure.map_map h₂ (d false),
      Figure.map_map h₃ dl, Figure.map_map h₄ (d false), Figure.map_map h₅ (d true)]
  have e₀ : place ∘ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 - 1)) = squeeze true ∘ squeeze false ∘
      (Block.tube fun _ => Block.lHalf) ∘ squeeze false ∘ squeeze false ∘ squeeze false ∘
        squeeze true := by
    rw [place_eq]
    funext p
    simp only [squeeze, level, Function.comp_apply, if_true, if_false, Bool.false_eq_true]
    ring_nf
  have e₁ : place ∘ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + 1)) = squeeze true ∘ squeeze false ∘
      (Block.tube fun _ => Block.lHalf) ∘ squeeze false ∘ squeeze false ∘ squeeze true ∘
        squeeze true := by
    rw [place_eq]
    funext p
    simp only [squeeze, level, Function.comp_apply, if_true, if_false, Bool.false_eq_true]
    ring_nf
  rw [Figure.map_map (by fun_prop) dp, Figure.map_map (by fun_prop) dp]
  simp only [plugged, frame, RibbonDiagramB.closure, RibbonDiagramB.nestedCup,
    RibbonDiagramB.nestedCap, RibbonDiagramB.dualRow, RibbonDiagramB.figure, Figure.map_sup, key]
  rw [← e₀, ← e₁, ← place_eq]
  ac_rfl

/-- The frame is outside of the column. -/
theorem place_ne_of_mem_frame {b : RibbonDiagramB C (.of (V, true)) X}
    {t : RibbonDiagramB C Y (.of (V, true))} {z} (hz : z ∈ (frame b t).1) {q : ℝ × ℝ × ℝ}
    (hq : q.2.1 ∈ Icc (0 : ℝ) 1) (hq' : q.2.2 ∈ Ioo (-1 : ℝ) 2) : place q ≠ z.1 := by
  intro e
  obtain ⟨⟨hq₂, hq₃⟩, hq₄, hq₅⟩ := And.intro hq hq'
  have e₁ : q.2.1 / 2 = z.1.2.1 := congrArg (fun p => p.2.1) e
  have e₂ : 17 / 32 + q.2.2 / 64 = z.1.2.2 := congrArg (fun p => p.2.2) e
  obtain ⟨z₀, h, rfl⟩ | ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, ⟨z₀, h, rfl⟩, rfl⟩, rfl⟩ | ⟨z₀, h, rfl⟩, rfl⟩ |
    ⟨z₀, h, rfl⟩, rfl⟩ | ⟨z₀, h, rfl⟩, rfl⟩ | ⟨z₀, h, rfl⟩, rfl⟩ := hz
  all_goals
    obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ := mem_cube_of_mem_figure _ h
    simp only [squeeze, level, Block.tube, Block.lHalf, Block.rHalf, Block.app_rect, if_true,
      if_false, Bool.false_eq_true] at e₁ e₂
    linarith

/-- The frame has no coupons besides those of its parts. -/
theorem frame_snd {b : RibbonDiagramB C (.of (V, true)) X} {t : RibbonDiagramB C Y (.of (V, true))}
    (hb : b.figure.2 = ∅) (ht : t.figure.2 = ∅) : (frame b t).2 = ∅ := by
  simp [frame, Figure.map, hb, ht, RibbonDiagramB.figure, Boundary.cylinder,
    Boundary.tubeFigure_snd, Boundary.braidFigure, Boundary.arcsFigure_snd]

end DGGPR

end
