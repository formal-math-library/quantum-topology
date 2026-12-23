import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.Pants.Cobordism
import Canon.Lemmas.CGP.Pants.Unique

/-!
# The drawn graph of the pants and the pants

For the exponents `0` the graph of the pants is given in two ways.  `CGP.Pants.diagram` draws it in
the cube, and the chart `CGP.Pants.spaceChart` places the drawing in the region of the pants;
`CGP.DecoratedCobordism.IsPants` describes its figure `CGP.pantsFigure` in space.  We show that the
chart carries the figure of the drawing exactly to `CGP.pantsFigure 0 0 0`, that the decorated
cobordisms with the drawn graph are pants, and that there are no other pants with the exponents `0`,
up to diffeomorphism.

## Main results

* `Published.Links.CGPPants.image_figure_diagram`: the two figures agree.
* `Published.Links.CGPPants.isPants_cobordism`: a cobordism with the drawn graph is a pants.
* `Published.Links.CGPPants.exists_isPants_isDiffeomorphic_iff`: the two descriptions give the same
  decorated cobordisms up to diffeomorphism.
-/

open scoped Manifold Topology
open CategoryTheory MonoidalCategory RibbonGraphB QuantumGroup.UnrolledSl2 Set CGP CGP.Pants

noncomputable section

namespace Published.Links.CGPPants

variable {r : ℕ} [NeZero r] (h : (0 : ℤ) = 0 + 0)

/-- Over a model of the region, the graph drawn by `CGP.Pants.diagram` has the figure
`CGP.pantsFigure 0 0 0`. -/
theorem image_figure_graph (B : Model) :
    (B.graph r).figure.image B.ι = pantsFigure 0 0 0 h := by
  refine B.image_figure_graph.trans (Prod.ext ?_ ?_)
  · simp [pantsFigure, planarRibbon]
  · simp [pantsFigure, pantsCoupon]

/-- **The drawing `CGP.Pants.diagram` has the figure of the pants**: the chart of space carries the
part of its figure in the open cube to the figure `CGP.pantsFigure 0 0 0`, by which
`CGP.DecoratedCobordism.IsPants` describes the graph of the pants. -/
theorem image_figure_diagram :
    ((fun z => (spaceChart z.1, fderiv ℝ spaceChart z.1 z.2.1, fderiv ℝ spaceChart z.1 z.2.2.1,
        z.2.2.2)) '' {z ∈ (diagram r).figure.1 | z.1 ∈ openCube},
      (fun w => (spaceChart ∘ w.1, w.2)) '' (diagram r).figure.2) = pantsFigure 0 0 0 h := by
  obtain ⟨B⟩ := nonempty_model
  have hne : nhd.Nonempty := ⟨_, Model.strand_zero_mem_nhd (s := 1 / 2) (by norm_num)⟩
  have hfig : (B.graph r).figure = ManifoldFigure.ofChart B.chart
      ({z ∈ (diagram r).figure.1 | z.1 ∈ openCube}, (diagram r).figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart ((B.graph r).chart h')
      ({z ∈ (diagram r).figure.1 | z.1 ∈ openCube}, (diagram r).figure.2)) hne
  rw [← image_figure_graph h B, hfig]
  refine Prod.ext (Eq.trans (image_congr fun z hz => ?_) (image_image _ _ _).symm) ?_
  · have hx : z.1 ∈ nhd :=
      support_diagram_subset ⟨(diagram r).fst_mem_support_of_mem_figure hz.1, hz.2⟩
    exact Prod.ext (B.ι_chart hx).symm (Prod.ext (B.mfderiv_ι_chart hx _).symm
      (Prod.ext (B.mfderiv_ι_chart hx _).symm rfl))
  · rw [couponFigure_diagram]
    simp only [ManifoldFigure.image, ManifoldFigure.ofChart, image_singleton]
    exact congrArg _ (Prod.ext (funext fun q => (B.ι_chart (Model.plaque_mem_nhd q.2)).symm) rfl)

/-- **The cobordism drawn by `CGP.Pants.diagram` is a pants**: over every model of the region, the
decorated cobordism with this graph and weight `0` satisfies `CGP.DecoratedCobordism.IsPants` for
the exponents `0`. -/
theorem isPants_cobordism (B : Model) : (B.cobordism r 0).IsPants 0 0 0 h := by
  refine ⟨B.ι, B.isSpaceModel, ⟨1 / 32, by norm_num, fun u hu x => ?_⟩, image_figure_graph h B,
    B.evalPath_cohomologyClass, rfl⟩
  obtain ⟨h1, h2, h3⟩ := B.ι_collar u hu x
  exact ⟨h1, h2, h3.trans (by simp [spherePoint])⟩

/-- The drawing `CGP.Pants.diagram` and the description `CGP.DecoratedCobordism.IsPants` for the
exponents `0` give the same decorated cobordisms up to diffeomorphism. -/
theorem exists_isPants_isDiffeomorphic_iff (B : Model)
    (M : DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0)) :
    (∃ P : DecoratedCobordism ((sphere r 0).sum (sphere r 0)) (sphere r 0),
      P.IsPants 0 0 0 h ∧ M.IsDiffeomorphic P) ↔ M.IsDiffeomorphic (B.cobordism r 0) :=
  ⟨fun ⟨_, hP, hM⟩ => hM.trans (hP.isDiffeomorphic (isPants_cobordism h B)),
    fun hM => ⟨_, isPants_cobordism h B, hM⟩⟩

end Published.Links.CGPPants
