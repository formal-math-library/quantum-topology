/-
The states span the values of the graphs in the core.
-/
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.Pushdown.Drawn
import Canon.Lemmas.RibbonGraph.SlideMaps
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.States
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Capped
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.DrawnLanes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StateMultilinear

/-!
# Capped contents of the vertices are spanned by the states

Diagrams in the content boxes of the vertices with caps over the middle of the edges are deformed
to drawn expressions. The caps are exchanged back for lanes, and the values of the expressions in
the boxes of the vertices are read in the bases of the coupons.

## Main results

* `LatticeConjectures.Skein.invariantValue_cappedFigure_mem_span`: the values at a capped graph
  are combinations of the values at the states.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonDiagramB
  RibbonSkein Set
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {b : {dir : E → D // Γ.IsBranching dir}}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} {P : Type*}

omit [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Preadditive C] [Linear ℂ C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Contents drawn in the boxes of the vertices stay off the middle parts of the edges. -/
theorem vertexBox_contents_ne_bandMap (G : ThickGraph Γ) {up : E → Bool} {col : E → C}
    {W : V → BoxProfile}
    (Ee : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))) (e : E)
    (q : ℝ × ℝ × ℝ) (ht : q.1 ∈ Ioo (3 / 64 : ℝ) (61 / 64)) (hq : q.2 ∈ crossSection) :
    (∀ z ∈ (⨆ v, (Ee v).figure.map ((W v).vertexBox G v)).1, z.1 ≠ G.bandMap e q) ∧
      ∀ w ∈ (⨆ v, (Ee v).figure.map ((W v).vertexBox G v)).2, ∀ s, w.1 s ≠ G.bandMap e q := by
  simp only [Prod.fst_iSup, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, Figure.map, mem_image]
  constructor
  · rintro z ⟨v, w, hw, rfl⟩
    exact (W v).vertexBox_ne_bandMap G v ((Ee v).figure_subset_cube.1 w hw).2.2.2 ht hq
  · rintro w ⟨v, w, hw, rfl⟩ s
    exact (W v).vertexBox_ne_bandMap G v ((Ee v).figure_subset_cube.2 w hw s).2.2.le ht hq

omit [Fintype M] [DecidableEq M] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Preadditive C] [Linear ℂ C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Outside the middle of the edges drawn contents and lanes leave in the content boxes the
contents stacked below straight rows. -/
theorem outerFigure_drawn (G : ThickGraph Γ) (hΓ : Γ.IsTrivalent) {up : E → Bool} {col : E → C}
    {W : V → BoxProfile} {Q : BandProfile} (hWQ : IsCapProfile W Q)
    {Ee St : ∀ v, Diagram (Boundary.empty : Boundary C) (boundary (G.vertexRow up col v))}
    (hSt : ∀ v, (Ee v).IsStack (boundary (G.vertexRow up col v)).cylinderDiagram (St v))
    {S : RibbonGraphB.Shape C}
    (hfig : shapeFigure S = (⨆ e, curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e)
      (G.coreFraming e) (outward (up e)) (col e)) ⊔
      ⨆ v, (Ee v).figure.map ((W v).vertexBox G v)) :
    outerFigure G S = ⨆ v, (St v).figure.map ((W v).contentBox G v) := by
  rw [outerFigure_lanes G hfig fun e q ht hq =>
    (vertexBox_contents_ne_bandMap G Ee e q ht hq).1,
    ← G.iSup_cylinder_map_contentBox up col
      (fun v => ⟨hWQ.across_left v, hWQ.across_middle v, hWQ.across_right v⟩) hWQ.height_two hΓ,
    sup_comm, ← iSup_sup_eq]
  refine iSup_congr fun v => ?_
  have hfig : (St v).figure = (Ee v).figure.map (squeeze false) ⊔
      (boundary (G.vertexRow up col v)).cylinderDiagram.figure.map (squeeze true) :=
    Prod.ext (hSt v).1 (hSt v).2
  rw [hfig, Figure.map_sup, Figure.map_map (f := squeeze false)
      ((contDiff_squeeze false).differentiable (by simp))
      ((contDiffOn_univ.1 ((W v).isPositiveMap_contentBox G v).contDiffOn).differentiable
        (by simp)), show (boundary (G.vertexRow up col v)).cylinderDiagram.figure = _ from
      Boundary.isVertical_cylinderDiagram _]
  exact congrArg₂ _ (congrArg (fun g => Figure.map g _)
    (funext ((W v).contentBox_squeeze G v)).symm) rfl

/-- **Capped contents are spanned by the states**: the values of the invariants at a graph with
diagrams in the content boxes and caps over the middle of the edges are combinations of their
values at the states. -/
theorem invariantValue_cappedFigure_mem_span (hθ : TensorCat.IsRibbon θ) (G : ThickGraph Γ)
    (L : PlaquetteCurves Γ P) (σ : Splittings B θ S) (m : E → M) {W : V → BoxProfile}
    {Q : BandProfile} (hWQ : IsCapProfile W Q) {η : ℝ} (hη : 0 < η)
    (hmaps : MapsTo Q.along (Icc (-η) (1 + η)) (Ioo (3 / 64) (61 / 64)))
    (Λ : ∀ v, Diagram (Boundary.empty : Boundary C)
      (boundary (G.vertexRow (G.alongBranching b.1) (fun e => S (m e)) v)))
    {T₂ : InManifold C spaceManifoldOrientation}
    (hT₂ : T₂.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (G.cappedFigure W Q (G.alongBranching b.1) (fun e => S (m e)) Λ)) :
    invariantValue θ G.core T₂ ∈ Submodule.span ℂ (range fun c f =>
      stateValue T b (spaceState G b L σ)
        (Subtype.val f : InManifold C spaceManifoldOrientation → ℂ) c) := by
  classical
  let up := G.alongBranching b.1
  let col : E → C := fun e => S (m e)
  have hWa : ∀ v, (W v).across (1 / 4) = -1 ∧ (W v).across (5 / 8) = 0 ∧ (W v).across (7 / 8) = 1 :=
    fun v => ⟨hWQ.across_left v, hWQ.across_middle v, hWQ.across_right v⟩
  set c : E → C × Bool := fun e => (col e, up e)
  choose De Ee hEe hdef using fun v =>
    Diagram.exists_isDeformableTo_drawn (X := FreeMonoidalCategory.unit) (Λ v)
  choose St hSt using fun v =>
    (Ee v).exists_isStack (boundary (G.vertexRow up col v)).cylinderDiagram
  have hΛSt : ∀ v, (Λ v).IsDeformableTo (St v) := fun v =>
    (hdef v).trans (((Diagram.isomorphic_of_isStack_cylinder _ _ _
      (Boundary.isVertical_cylinderDiagram _) (hSt v)).isDeformableTo
        (RibbonDiagramB.isCentred_boundary _) (RibbonDiagramB.isCentred_boundary _)).symm)
  -- the drawn graph
  obtain ⟨L₀, hL₀, hL₀sub, hL₀fig⟩ :=
    G.exists_laneShape up col (P := W) hWa L.trivalent
  let vj : Fin (Fintype.card V) → V := (Fintype.equivFin V).symm
  have hσ : IsBoxes (G.stateBox W) := G.isBoxes_vertexBox W
  have hσN : ∀ j, range (G.stateBox W j) ⊆ (univ : Set (ℝ × ℝ × ℝ)) := fun _ => subset_univ _
  have hN : shapePoints L₀ ⊆ (univ : Set (ℝ × ℝ × ℝ)) := subset_univ _
  let Dj : ∀ j, RibbonDiagramB C FreeMonoidalCategory.unit (G.vertexRow up col (vj j)) :=
    fun j => De (vj j)
  have hSU : id '' shapePoints L₀ ⊆ G.core := by rwa [image_id]
  have hσU : ∀ j, (id ∘ G.stateBox W j) '' Icc 0 1 ⊆ G.core := fun j => by
    rintro _ ⟨p, -, rfl⟩
    exact (W _).vertexBox_mem_core G _ p
  obtain ⟨hloose₄, hfig₄, -⟩ := (exists_boxShape hσ hσN hL₀ hN Dj).choose_spec
  set S₄ := (exists_boxShape hσ hσN hL₀ hN Dj).choose
  set T₄ : InManifold C spaceManifoldOrientation :=
    boxGraph (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) isSpaceChart_id hσ hσN hL₀ hN Dj
  have hshape₄ : IsSpaceShape G.core T₄ S₄ := by
    refine ⟨hloose₄, ?_, figure_looseGraph _ _ _⟩
    rw [← image_id (shapePoints _)]
    have := (support_boxGraph_subset (hψ := isSpaceChart_id) (hσ := hσ) (hσN := hσN) (hS := hL₀)
      (hN := hN) (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) Dj).trans (union_subset hSU (iUnion_subset hσU))
    rwa [boxGraph, support_of_figure_eq (figure_looseGraph _ _ _)] at this
  set R₄ : Figure C := ⨆ v, (RibbonDiagramB.figure (De v)).map ((W v).vertexBox G v)
  have hfig₄' : shapeFigure S₄ = (⨆ e, curveFigureOn (Icc (3 / 64) (61 / 64)) (G.corePoint e)
      (G.coreFraming e) (outward (up e)) (col e)) ⊔ R₄ := by
    rw [hfig₄, hL₀fig]
    exact congrArg _ ((Fintype.equivFin V).symm.surjective.iSup_comp
      fun v => (RibbonDiagramB.figure (De v)).map ((W v).vertexBox G v))
  have hR₄ : R₄ = ⨆ v, (Ee v).figure.map ((W v).vertexBox G v) := by simp only [R₄, hEe]
  have hthrough₄ : ∀ e, IsStraightThrough (Q.bandBox G e)
      (boundary (FreeMonoidalCategory.of (c e))) η (shapeFigure S₄) :=
    isStraightThrough_lanes G hfig₄' (hR₄ ▸ vertexBox_contents_ne_bandMap G Ee) hWQ.band_across
      hmaps
  obtain ⟨T₅, S₅, hS₅, hfig₅, hval₅⟩ := exists_capExchange G (θ := θ) hθ (c := c) hWQ.band_across
    hWQ.along_start hWQ.along_stop hη hshape₄ hthrough₄
  have houter₄ : outerFigure G S₄ = ⨆ v, (St v).figure.map ((W v).contentBox G v) :=
    outerFigure_drawn (up := up) (col := col) G L.trivalent hWQ hSt
      (hfig₄'.trans (by rw [hR₄]; rfl))
  have hiso₂ : IsLooseIsotopic G.core T₂ T₅ :=
    isLooseIsotopic_cappedFigure (up := up) (col := col) L.trivalent
      hWQ hΛSt hT₂
      (by rw [hS₅.figure_eq, hfig₅, houter₄]; rfl)
  set φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v :=
    fun v => RibbonDiagramB.eval θ (De v) ≫ eqToHom (G.obj_vertexRow up col v)
  have hval : invariantValue θ G.core T₂ = invariantValue θ G.core
      (G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) up col φ) := by
    funext f
    obtain ⟨f, hf⟩ := f
    have h5 := congrFun hval₅ ⟨f, hf⟩
    simp only [invariantValue] at h5 ⊢
    rw [hf.map_isotopic hiso₂, h5]
    obtain ⟨Φ, hΦ⟩ := hf.exists_multilinearMap (hψ := isSpaceChart_id) (hσ := hσ) (hσN := hσN)
      (hS := hL₀) (hN := hN) hθ hSU hσU
    rw [← hf.map_isotopic (G.isLooseIsotopic_boxGraph_stateShape up col (P := W) hWa
      (hΓ := L.trivalent) φ isSpaceChart_id (subset_univ _) hL₀fig (hσ := hσ) (hσN := hσN)
      (hS := hL₀) (hN := hN) (fun v => RibbonDiagramB.eval θ (De v)) (fun _ => rfl)
      (T := G.couponGraph L.trivalent isSpaceChart_id (subset_univ _) up col φ)
      (figure_looseGraph _ _ _))]
    rw [show f T₄ = _ from hΦ Dj, hΦ]
    simp only [Dj, vj, eval_coupon]
  rw [hval]
  exact invariantValue_couponGraph_mem_span G L σ m
    (fun f hf => hf.exists_multilinearMap_couponGraph hθ G le_rfl L.trivalent up col) φ

end LatticeConjectures.Skein
