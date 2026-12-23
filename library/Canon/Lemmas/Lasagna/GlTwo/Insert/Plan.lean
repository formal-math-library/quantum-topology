/-
The frames used to read an inserted diagram.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainFrame
import Canon.Lemmas.Lasagna.GlTwo.Coned.Restrict
import Canon.Lemmas.Lasagna.GlTwo.Insert.CollarFlow
import Canon.Lemmas.Lasagna.GlTwo.Reading.Insertion
import Canon.Lemmas.Lasagna.GlTwo.Twist.Exists

/-!
# Plans of insertions

To read `D`, which is `D₁` inserted into the ball `φ` of `D₂`, one takes a change `view` of the big
ball, coordinates `middle` of the ball of `φ` that are the identity seen from the cone point there,
a radial change `shrink` that spreads a small core over a bigger ball holding the inner diagram,
and changes `transition` between the parametrisations of the balls of `D` and of the two parts.
With a flow into the collapse of the collar, twists and radii, all standing still in the parameter,
these give the three frames and the setups of the two parts.

## Main definitions

* `Lasagna.GlTwo.InsertPlan`: the data, with `InsertPlan.outerFrame`, `InsertPlan.innerFrame`.
* `InsertPlan.IsGood`: what they have to satisfy.
* `InsertPlan.outerSetup`, `InsertPlan.innerSetup`: the setups.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink}

/-- What frames for an insertion are made of. -/
structure InsertPlan (D₁ : Lasagna.Diagram L₁ K)
    (D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T)
    (D : Lasagna.Diagram (Sum.elim L₁ L₂) T) where
  /-- The change that gives the view of the outer diagram. -/
  view : BallChange ℝ
  /-- The coordinates of the middle ball. -/
  middle : BallChange ℝ
  /-- The radial change of the inner diagram. -/
  shrink : BallChange ℝ
  /-- The changes between the parametrisations. -/
  transition : ι₁ ⊕ ι₂ → BallChange ℝ
  /-- The flow into the collapse, whose width is that of all collars. -/
  flow : FlowData
  /-- The radius over which the core is spread. -/
  core : ℝ
  /-- The radius from which on nothing is changed. -/
  bound : ℝ
  /-- The radii at the cone points of the inner diagram. -/
  innerRadius : ι₁ → ℝ
  /-- The radii at those of the outer one. -/
  outerRadius : Option ι₂ → ℝ
  /-- The twists of the inner diagram. -/
  innerTwist : ι₁ → Twist ℝ
  /-- The twists of the outer balls. -/
  outerTwist : ι₂ → Twist ℝ

namespace InsertPlan

variable {D₁ : Lasagna.Diagram L₁ K} {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} (S : InsertPlan D₁ D₂ D)

/-- The changes of the balls of the outer diagram. -/
def outerChange : Option ι₂ → BallChange ℝ := fun i => i.elim S.middle fun _ => BallChange.still

/-- The frame of the outer diagram, standing still. -/
def outerFrame : BallFrame ℝ D₂ :=
  (frameOf D₂ S.view S.outerChange).comap (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const

/-- The frame of the inner diagram, standing still. -/
def innerFrame : BallFrame ℝ D₁ :=
  (frameOf D₁ (S.shrink.trans S.middle) fun _ => BallChange.still).comap
    (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const

/-- The frame of the whole with a given change for the view, standing still. -/
def wholeFrame (A : BallChange ℝ) : BallFrame ℝ D :=
  (frameOf D A S.transition).comap (φ := fun _ : ℝ => (0 : ℝ)) contDiff_const

/-- All twists of the outer diagram, trivial at the middle ball. -/
def outerTwists : Option ι₂ → Twist ℝ := fun i =>
  i.elim (Twist.const 0 1 one_pos) fun i => (S.outerTwist i).comap (φ := fun _ => 0) contDiff_const

/-- The twists of the inner diagram, standing still. -/
def innerTwists : ι₁ → Twist ℝ := fun j =>
  (S.innerTwist j).comap (φ := fun _ => 0) contDiff_const

/-- What a plan has to satisfy, for a core of radius `ρ` and a cap of radius `ε`. -/
structure IsGood (ρ ε : ℝ) : Prop where
  /-- The image of the pole is off the outer link. -/
  view_pole : S.view.sphereDiffeo 0 Pole.pole ∉ T.carrier
  /-- The middle link is seen in the cap. -/
  cap : ∀ x, S.middle.sphereDiffeo 0 x ∈ K.carrier → ∃ y, ‖y‖ < ε ∧ x = skyPoint y
  /-- The image of the pole is off the middle link. -/
  middle_pole : S.middle.sphereDiffeo 0 Pole.pole ∉ K.carrier
  /-- The core is small. -/
  rho_le : ρ ≤ S.core
  /-- The collapse is total from inside the spread core on. -/
  rim_lt_core : S.flow.rim < S.core
  /-- The spread core is inside. -/
  core_lt : S.core < S.bound
  /-- All is inside the ball. -/
  bound_lt : S.bound < 1
  /-- On the core the radial change spreads. -/
  shrink_core : ∀ y, ‖y‖ ≤ ρ → S.shrink.coord (0, y) = (S.core / ρ) • y
  /-- Off it the directions are kept and the radii are big. -/
  shrink_off : ∀ y, ρ ≤ ‖y‖ → ‖y‖ ≤ 1 → ∃ r, S.core ≤ r ∧ r ≤ 1 ∧
    S.shrink.coord (0, y) = r • (‖y‖⁻¹ • y) ∧ (‖y‖ = 1 → r = 1)
  /-- The sphere is not moved. -/
  shrink_sphere : S.shrink.sphereDiffeo 0 = Diffeomorph.refl (𝓡 3) S3 ∞
  /-- The transitions fix the closed balls. -/
  transition_id : ∀ i y, ‖y‖ ≤ 1 → (S.transition i).coord (0, y) = y
  /-- On the collars they are from the inner balls carried by the middle one. -/
  transition_inl : ∀ j v, ‖v‖ ≤ 1 + 2 * S.flow.width →
    (D.ball (.inl j)).toFun ((S.transition (.inl j)).coord (0, v)) =
      (D₂.ball none).toFun ((D₁.ball j).toFun v)
  /-- And from the outer balls. -/
  transition_inr : ∀ i v, ‖v‖ ≤ 1 + 2 * S.flow.width →
    (D.ball (.inr i)).toFun ((S.transition (.inr i)).coord (0, v)) = (D₂.ball (some i)).toFun v
  /-- The width serves for the outer diagram. -/
  outer_width : IsCollarWidth S.outerFrame fun _ => S.flow.width
  /-- It serves for the inner one. -/
  inner_width : IsCollarWidth S.innerFrame fun _ => S.flow.width
  /-- It serves for the whole. -/
  whole_width : ∀ A, IsCollarWidth (S.wholeFrame A) fun _ => S.flow.width
  /-- The inner collars are deep inside in the middle coordinates. -/
  collar_inner : ∀ j v, ‖v‖ ≤ 1 + 2 * S.flow.width →
    ∃ y, ‖y‖ < S.flow.inner ∧ S.middle.coord (0, y) = (D₁.ball j).toFun v
  /-- The radii of the inner diagram serve. -/
  inner_radius : ∀ j, IsStraightRadius (S.innerFrame.chartMap j) (S.innerFrame.chartDom j)
    fun _ => S.innerRadius j
  /-- So do those of the outer one. -/
  outer_radius : ∀ i, IsStraightRadius (S.outerFrame.chartMap i) (S.outerFrame.chartDom i)
    fun _ => S.outerRadius i
  /-- Within the radius the inner cone points see only the core. -/
  inner_core : ∀ j v, ‖v‖ ≤ S.innerRadius j →
    ‖spaceToBall (S.innerFrame.place j 0 + spaceTime v)‖ < ρ
  /-- The radius at the middle cone point is inside the spread core. -/
  middle_radius : S.outerRadius none ≤ S.core
  /-- There the coordinates of the middle ball are the offsets. -/
  middle_germ : ∀ v, ‖v‖ ≤ S.outerRadius none → S.outerFrame.chartMap none (0, v) = v
  /-- The inner twists fit. -/
  inner_fits : ∀ j, (S.innerTwist j).Fits 0 (S.innerFrame.coneDir j 0 ⁻¹' (L₁ j).carrier)
  /-- So do the outer ones. -/
  outer_fits : ∀ i, (S.outerTwist i).Fits 0
    (S.outerFrame.coneDir (some i) 0 ⁻¹' (L₂ i).carrier)

variable {S} {ρ ε : ℝ} (hS : S.IsGood ρ ε)

/-- The setup of the outer diagram. -/
def IsGood.outerSetup : ConeSetup S.outerFrame S.outerTwists where
  width _ := S.flow.width
  isWidth' := hS.outer_width
  radius i _ := S.outerRadius i
  isRadius' := hS.outer_radius

/-- The setup of the inner diagram. -/
def IsGood.innerSetup : ConeSetup S.innerFrame S.innerTwists where
  width _ := S.flow.width
  isWidth' := hS.inner_width
  radius j _ := S.innerRadius j
  isRadius' := hS.inner_radius

end InsertPlan

/-- The slice of a change of the ball at a parameter, as a chart. -/
def BallChange.slice (A : BallChange ℝ) (p : ℝ) : OpenPartialHomeomorph E4 E4 where
  toFun y := A.coord (p, y)
  invFun y := A.coordInv (p, y)
  source := (fun y => (p, y)) ⁻¹' A.chart.source
  target := (fun y => (p, y)) ⁻¹' A.chart.target
  map_source' y hy := by
    show (p, A.coord (p, y)) ∈ A.chart.target
    rw [← A.chart_eq hy]
    exact A.chart.map_source hy
  map_target' y hy := by
    show (p, A.coordInv (p, y)) ∈ A.chart.source
    rw [← A.chart_symm_eq hy]
    exact A.chart.map_target hy
  left_inv' _ hy := A.coordInv_coord hy
  right_inv' _ hy := A.coord_coordInv hy
  open_source := A.chart.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := A.chart.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun _ hy := (A.hasFDerivAt_coord hy).continuousAt.continuousWithinAt
  continuousOn_invFun _ hy := (A.hasFDerivAt_coordInv hy).continuousAt.continuousWithinAt

/-- The chart of the ball into which a diagram is inserted. -/
def InsertPlan.middleChart {D₁ : Lasagna.Diagram L₁ K}
    {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
    {D : Lasagna.Diagram (Sum.elim L₁ L₂) T} (S : InsertPlan D₁ D₂ D) :
    OpenPartialHomeomorph E4 E4 :=
  (S.middle.slice 0).trans (ballChart (D₂.ball none))

end Lasagna.GlTwo

end
