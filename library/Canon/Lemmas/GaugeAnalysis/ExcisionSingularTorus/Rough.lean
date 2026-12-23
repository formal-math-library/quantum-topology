/-
A bifold on the four-torus that is not in normal coordinates along its singular surface.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularTorus.Field
import Canon.Lemmas.StatementNotions.ConicalBifold.Move

/-!
# A rough bifold on the four-torus

A homeomorphism of the four-torus that slides the first coordinate by twice the root of the
distance from the singular two-torus is smooth off the two-torus.  It carries the bifold structure
to another one of the same pair, with the same metric and complex structure in the charts, but no
chart of it is smooth over the two-torus.

## Main results

* `GaugeAnalysis.Excision.SingularTorus.not_contMDiffAt_roughAtlas`: no chart is smooth at a singular
  point.
-/

noncomputable section

namespace GaugeAnalysis.Excision.SingularTorus

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision StatementNotions.ConicalBifold
open _root_.Manifold.FlatTorus (proj proj_eq_proj_iff proj_add lift proj_lift)

/-- A periodic function of the last two coordinates: near a lattice point it is twice the root of
the distance from it. -/
def slide (p : Coord 4) : ℝ := (√(coneFactor p))⁻¹

/-- The vector `t` on the first axis. -/
def axis (t : ℝ) : Coord 4 := t • EuclideanSpace.single 0 1

theorem slide_add_axis (p : Coord 4) (t : ℝ) : slide (p + axis t) = slide p := by
  simp [slide, coneFactor, latticeDistSq, axis]

theorem slide_near {p : Coord 4} (h : p 2 ^ 2 + p 3 ^ 2 ≤ 1 / 64) :
    slide p = 2 * √√(p 2 ^ 2 + p 3 ^ 2) := by
  rw [slide, coneFactor_near h, Real.sqrt_inv, inv_inv, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem contDiffAt_slide {p : Coord 4} (hp : IsOffPlanes p) : ContDiffAt ℝ ∞ slide p :=
  ((contDiffAt_coneFactor hp).sqrt (coneFactor_pos hp).ne').inv
    (Real.sqrt_ne_zero'.2 (coneFactor_pos hp))

theorem slide_eq_of_proj_eq {p q : Coord 4} (h : proj p = proj q) : slide p = slide q := by
  have e := coneFactor_add (p := p) (v := q - p) fun k => proj_eq_proj_iff.1 h k
  rw [add_sub_cancel] at e
  rw [slide, slide, e]

theorem continuous_slide : Continuous slide := continuous_iff_continuousAt.2 fun p => by
  by_cases hp : IsOffPlanes p
  · exact (contDiffAt_slide hp).continuousAt
  rw [IsOffPlanes, not_not] at hp
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hp
  let v : Coord 4 := PlaneModel.pt 0 0 (-a) (-b)
  have hv : slide = fun q => slide (q + v) := funext fun q =>
    slide_eq_of_proj_eq (proj_eq_proj_iff.2 fun k => by
      fin_cases k
      exacts [⟨0, by simp [v]⟩, ⟨0, by simp [v]⟩, ⟨-a, by simp [v]⟩, ⟨-b, by simp [v]⟩])
  have hs : ContinuousAt slide (p + v) := by
    have hc : ∀ k : Fin 4, Continuous fun x : Coord 4 => x k := PiLp.continuous_apply 2 _
    have hr : Continuous fun q : Coord 4 => q 2 ^ 2 + q 3 ^ 2 := ((hc 2).pow 2).add ((hc 3).pow 2)
    refine (continuous_const.mul hr.sqrt.sqrt).continuousAt.congr (f := fun q => 2 * √√_) ?_
    filter_upwards [hr.continuousAt.eventually_le_const (show _ < (1 / 64 : ℝ) by
      simp [v, ha, hb])] with q hq using (slide_near hq).symm
  rw [hv]
  exact ContinuousAt.comp (f := fun q => q + v) hs (by fun_prop)

/-- The point `p` moved along the first axis by `c` times the slide. -/
def shear (c : ℝ) (p : Coord 4) : Coord 4 := p + axis (c * slide p)

theorem shear_shear (c d : ℝ) (p : Coord 4) : shear c (shear d p) = shear (c + d) p := by
  rw [shear, shear, slide_add_axis, shear, add_assoc]
  congr 1
  exact coord_ext fun k => by fin_cases k <;> simp [axis]; ring

theorem shear_zero (p : Coord 4) : shear 0 p = p := by simp [shear, axis]

theorem continuous_shear (c : ℝ) : Continuous (shear c) :=
  continuous_id.add ((continuous_slide.const_mul c).smul continuous_const)

theorem contDiffAt_shear (c : ℝ) {p : Coord 4} (hp : IsOffPlanes p) :
    ContDiffAt ℝ ∞ (shear c) p :=
  contDiffAt_id.add ((contDiffAt_const.mul (contDiffAt_slide hp)).smul contDiffAt_const)

theorem proj_shear (c : ℝ) {p q : Coord 4} (h : proj p = proj q) :
    proj (shear c p) = proj (shear c q) := by
  rw [shear, shear, proj_add, proj_add, h, slide_eq_of_proj_eq h]

/-- The slide as a homeomorphism of the torus. -/
def roughening : Torus ≃ₜ Torus :=
  have hp (c : ℝ) (p : Coord 4) : proj (shear c (lift (proj p))) = proj (shear c p) :=
    proj_shear c (proj_lift _)
  have hc (c : ℝ) : Continuous fun q : Torus => (proj (shear c (lift q)) : Torus) :=
    _root_.Manifold.FlatTorus.isQuotientMap_proj.continuous_iff.2
      ((_root_.Manifold.FlatTorus.continuous_proj.comp (continuous_shear c)).congr
        fun p => (hp c p).symm)
  have hi (c d : ℝ) (h : c + d = 0) (q : Torus) :
      proj (shear c (lift (proj (shear d (lift q))))) = q := by
    rw [hp, shear_shear, h, shear_zero, proj_lift]
  { toFun := fun q => proj (shear 1 (lift q))
    invFun := fun q => proj (shear (-1) (lift q))
    left_inv := hi (-1) 1 (by norm_num)
    right_inv := hi 1 (-1) (by norm_num)
    continuous_toFun := hc 1
    continuous_invFun := hc (-1) }

theorem roughening_proj (p : Coord 4) : roughening (proj p) = proj (shear 1 p) :=
  proj_shear 1 (proj_lift _)

/-- The slide keeps the singular planes. -/
theorem isOffPlanes_shear (c : ℝ) {p : Coord 4} : IsOffPlanes (shear c p) ↔ IsOffPlanes p := by
  simp [IsOffPlanes, shear, axis]

theorem bijective_fderiv_shear (c : ℝ) {p : Coord 4} (hp : IsOffPlanes p) :
    Function.Bijective (fderiv ℝ (shear c) p) := by
  have h1 := ((contDiffAt_shear c hp).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((contDiffAt_shear (-c) ((isOffPlanes_shear c).2 hp)).differentiableAt
    (by simp)).hasFDerivAt
  have h3 := (h2.comp p h1).unique ((hasFDerivAt_id p).congr_of_eventuallyEq (.of_forall fun q => by
    rw [Function.comp_apply, shear_shear, neg_add_cancel, shear_zero, id]))
  have hi : Function.Injective (fderiv ℝ (shear c) p) :=
    Function.LeftInverse.injective fun v => congrArg (· v) h3
  exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

theorem roughening_mem_iff (q : Torus) : roughening q ∈ singularTorus ↔ q ∈ singularTorus := by
  obtain ⟨p, rfl⟩ := _root_.Manifold.FlatTorus.proj_surjective q
  rw [roughening_proj, proj_mem_iff, proj_mem_iff, isOffPlanes_shear]

/-- Off the two-torus the slid charts are local diffeomorphisms. -/
theorem rough_chart (i : Place) {x : Coord 4} (hx : x ∈ placeDomain i)
    (hf : IsFree (placeAxes i) x) :
    ContMDiffAt 𝓘(ℝ, Coord 4) (𝓡 4) ∞ (roughening ∘ singularAtlas.chart i) x ∧
      Function.Bijective
        (mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (roughening ∘ singularAtlas.chart i) x) := by
  have hp : IsOffPlanes (branch i x) :=
    not_not.1 ((proj_mem_iff _).not.1 fun h => (mem_singularTorus_iff i x hx).1 h hf)
  have e : roughening ∘ singularAtlas.chart i = proj ∘ shear 1 ∘ branch i :=
    funext fun y => roughening_proj (branch i y)
  have hb := (contDiff_branch i).contDiffAt (x := x)
  have hs := (contDiffAt_shear 1 hp).comp x hb
  rw [e]
  refine ⟨(_root_.Manifold.FlatTorus.contMDiff_proj ∞).contMDiffAt.comp x hs.contMDiffAt, ?_⟩
  rw [mfderiv_comp x ((_root_.Manifold.FlatTorus.contMDiff_proj ∞ _).mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.2 (hs.differentiableAt (by simp))), mfderiv_eq_fderiv,
    _root_.Manifold.FlatTorus.mfderiv_proj, fderiv_comp x ((contDiffAt_shear 1 hp).differentiableAt
      (by simp)) (hb.differentiableAt (by simp))]
  exact (bijective_fderiv_shear 1 hp).comp (bijective_fderiv_branch i x hf)

/-- The rough bifold. -/
abbrev roughAtlas : BifoldAtlas 4 (𝓡 4) Torus singularTorus :=
  move singularAtlas roughening roughening_mem_iff fun i _ hx hf => rough_chart i hx hf

/-- Its metric. -/
abbrev roughMetric : BifoldMetric roughAtlas := moveMetric singularMetric

/-- Its complex structure. -/
def roughField : ComplexField roughMetric where
  toFun := singularField.toFun
  contDiffOn_toFun := singularField.contDiffOn_toFun
  square := singularField.square
  orthogonal := singularField.orthogonal
  positive := singularField.positive
  comm_lift i j U ψ h := singularField.comm_lift i j U ψ (isLift_of_move h)

theorem isOriented_roughAtlas : roughAtlas.IsOriented := fun i j U ψ h =>
  isOriented_singularAtlas i j U ψ (isLift_of_move h)

/-- Over the two-torus the slid chart has a corner. -/
theorem not_differentiableAt_shear_square {x : Coord 4} (h2 : x 2 = 0) (h3 : x 3 = 0) :
    ¬ DifferentiableAt ℝ (shear 1 ∘ PlaneModel.square) x := fun h => by
  let γ : ℝ → Coord 4 := fun t => x + t • EuclideanSpace.single 2 1
  have h0 : γ 0 = x := by simp [γ]
  have hγ : DifferentiableAt ℝ γ 0 := by fun_prop
  have h1 : DifferentiableAt ℝ ((shear 1 ∘ PlaneModel.square) ∘ γ) 0 :=
    DifferentiableAt.comp 0 (h0.symm ▸ h) hγ
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt.comp 0 h1
  refine not_differentiableAt_abs_zero (((h1.sub_const (x 0)).div_const 2).congr_of_eventuallyEq ?_)
  have hs : Tendsto (fun t : ℝ => t ^ 4) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 4).tendsto (0 : ℝ)
  filter_upwards [hs.eventually_le_const (show (0 : ℝ) < 1 / 64 by norm_num)] with t ht
  have e2 : PlaneModel.square (γ t) 2 ^ 2 + PlaneModel.square (γ t) 3 ^ 2 = (t ^ 2) ^ 2 := by
    simp [PlaneModel.square, γ, h2, h3]
  have e3 := slide_near (p := PlaneModel.square (γ t)) (by rw [e2]; linarith)
  rw [e2, Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq_eq_abs] at e3
  have e4 : shear 1 (PlaneModel.square (γ t)) 0 = x 0 + slide (PlaneModel.square (γ t)) := by
    simp [shear, axis, show PlaneModel.square (γ t) 0 = γ t 0 from rfl, γ]
  simp [e4, e3]

/-- **No chart of the rough bifold is smooth over the two-torus.** -/
theorem not_contMDiffAt_roughAtlas (i : Place) {x : Coord 4} (hx : x ∈ placeDomain i)
    (hS : roughAtlas.chart i x ∈ singularTorus) :
    ¬ ContMDiffAt 𝓘(ℝ, Coord 4) (𝓡 4) ∞ (roughAtlas.chart i) x := fun h => by
  have hf : ¬ IsFree (placeAxes i) x := (roughAtlas.chart_mem_iff i x hx).1 hS
  obtain _ | c := i
  · exact hf (isFree_empty x)
  rw [PlaneModel.isFree_iff, not_not] at hf
  refine not_differentiableAt_shear_square hf.1 hf.2 ?_
  have hG := ((continuous_shear 1).comp PlaneModel.contDiff_square.continuous).tendsto x
  have e : roughAtlas.chart (.inr c) = proj ∘ shear 1 ∘ PlaneModel.square :=
    funext fun y => roughening_proj _
  rw [e] at h
  have hl := _root_.Manifold.FlatTorus.isLocalDiffeomorph_proj ∞ ((shear 1 ∘ PlaneModel.square) x)
  refine ((hl.localInverse_contMDiffAt.comp x h).contDiffAt.differentiableAt
    (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [hG.eventually hl.localInverse_eventuallyEq_left] with y hy using hy.symm

end GaugeAnalysis.Excision.SingularTorus

end
