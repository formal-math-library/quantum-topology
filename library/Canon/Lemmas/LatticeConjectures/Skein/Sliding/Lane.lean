/-
Ribbons that run as graphs over the height in the plane `x = 1 / 2`.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Sliding.Layers
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# Ribbons that are graphs over the height

The vertical ribbons of a row and their straight slides to new places are ribbons over graphs
`t ↦ (1 / 2, w t, t)`, framed by the first coordinate direction. Boxes, changes of height and
shears in the second coordinate carry such ribbons to such ribbons.

## Main definitions

* `LatticeConjectures.Skein.lane w a s`: the ribbon over the graph of `w` on the heights in `s`.

## Main results

* `LatticeConjectures.Skein.tubeFigure_slide_point`: a slide is a lane.
* `LatticeConjectures.Skein.map_lane_boxMap`, `LatticeConjectures.Skein.map_lane`: images.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein

/-- The graph of `w` over the height in the plane `x = 1 / 2`. -/
def laneCurve (w : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, w t, t)

theorem differentiable_laneCurve {w : ℝ → ℝ} (hw : Differentiable ℝ w) :
    Differentiable ℝ (laneCurve w) :=
  (differentiable_const _).prodMk (hw.prodMk differentiable_id)

variable {C : Type u} [Category.{v} C]

/-- The ribbon over the graph of `w` on the heights in `s`, of the signed colour `a`, framed by
the first coordinate direction. -/
def lane (w : ℝ → ℝ) (a : C × Bool) (s : Set ℝ) : Figure C :=
  curveFigureOn s (laneCurve w) (fun _ => (1, 0, 0)) (outward a.2) a.1

theorem lane_union (w : ℝ → ℝ) (a : C × Bool) (s t : Set ℝ) :
    lane w a (s ∪ t) = lane w a s ⊔ lane w a t :=
  curveFigureOn_union ..

theorem lane_Icc_sup (w : ℝ → ℝ) (a : C × Bool) {p q r : ℝ} (h : p ≤ q) (h' : q ≤ r) :
    lane w a (Icc p q) ⊔ lane w a (Icc q r) = lane w a (Icc p r) := by
  rw [← lane_union, Icc_union_Icc_eq_Icc h h']

theorem lane_congr {w w' : ℝ → ℝ} (hw : Differentiable ℝ w) (hw' : Differentiable ℝ w') {p q : ℝ}
    (hpq : p < q) (h : EqOn w w' (Icc p q)) (a : C × Bool) :
    lane w a (Icc p q) = lane w' a (Icc p q) :=
  curveFigureOn_congr hpq (differentiable_laneCurve hw) (differentiable_laneCurve hw')
    (fun t ht => by simp [laneCurve, h ht]) (fun _ _ => rfl) _ _

/-- The image of a lane in a box. -/
theorem map_lane_boxMap {w : ℝ → ℝ} (hw : Differentiable ℝ w) (a : C × Bool) (p q c d : ℝ)
    {a₀ b : ℝ} (hb : 0 < b) :
    (lane w a (Icc p q)).map (boxMap c d a₀ b) =
      lane (fun t => c + d * w ((t - a₀) / b)) a (Icc (a₀ + b * p) (a₀ + b * q)) := by
  rw [lane, curveFigureOn_map (differentiable_boxMap c d a₀ b) (differentiable_laneCurve hw)]
  have e1 : boxMap c d a₀ b ∘ laneCurve w =
      fun s => laneCurve (fun t => c + d * w ((t - a₀) / b)) (b * s + a₀) := by
    funext s
    simp only [Function.comp_apply, boxMap, laneCurve]
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hb.ne', add_comm a₀]
  have e2 : (fun s => fderiv ℝ (boxMap c d a₀ b) (laneCurve w s) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =
      fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    funext s
    simp [fderiv_boxMap, boxLin_apply]
  rw [e1, e2, curveFigureOn_comp_affine_of_pos _ _ (fun _ => (1, 0, 0)) _ _ hb]
  refine congrArg (fun s => curveFigureOn s _ _ _ _) ?_
  rw [image_affine_Icc' hb]
  simp only [add_comm]

/-- A lane is the figure of its curve in any increasing parameter. -/
theorem curveFigureOn_laneCurve_comp {w ρ : ℝ → ℝ} (hw : Differentiable ℝ w)
    (hρ : Differentiable ℝ ρ) {p q : ℝ} (hpq : p ≤ q) (hpos : ∀ s ∈ Icc p q, 0 < deriv ρ s)
    (a : C × Bool) :
    curveFigureOn (Icc p q) (laneCurve w ∘ ρ) (fun _ => (1, 0, 0)) (outward a.2) a.1 =
      lane w a (Icc (ρ p) (ρ q)) := by
  have hd : ∀ s, deriv (laneCurve w ∘ ρ) s = deriv ρ s • deriv (laneCurve w) (ρ s) := fun s =>
    deriv.scomp s (differentiable_laneCurve hw (ρ s)) (hρ s)
  rw [← hρ.continuous.continuousOn.image_Icc_of_monotoneOn hpq
    (monotoneOn_of_deriv_nonneg (convex_Icc p q) hρ.continuous.continuousOn hρ.differentiableOn
      fun x hx => (hpos x (interior_subset hx)).le)]
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨ρ s, mem_image_of_mem ρ hs, x * deriv ρ s, mul_pos hx (hpos s hs), y, hy,
      e * deriv ρ s, ?_⟩
    rw [hd, smul_smul, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change (x * outward a.2 * deriv ρ s) • _ = (x * deriv ρ s * outward a.2) • _
    rw [mul_right_comm]
  · rintro ⟨_, ⟨s, hs, rfl⟩, x, hx, y, hy, e, rfl⟩
    have hp := hpos s hs
    refine ⟨s, hs, x / deriv ρ s, div_pos hx hp, y, hy, e / deriv ρ s, ?_⟩
    rw [hd, smul_smul, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · change (x * outward a.2) • _ = (x / deriv ρ s * outward a.2 * deriv ρ s) • _
      congr 1
      field_simp
    · change y • _ + e • _ = y • _ + (e / deriv ρ s * deriv ρ s) • _
      rw [div_mul_cancel₀ e hp.ne']

/-- The image of a lane under a map that changes heights by `h`, carries the graph of `w` to the
graph of `w'` and keeps the first coordinate direction. -/
theorem map_lane {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : Differentiable ℝ Θ) {w w' h : ℝ → ℝ}
    (hw : Differentiable ℝ w) (hw' : Differentiable ℝ w') (hh : Differentiable ℝ h) {p q : ℝ}
    (hpq : p ≤ q) (hpos : ∀ s ∈ Icc p q, 0 < deriv h s)
    (he : ∀ t, Θ (laneCurve w t) = laneCurve w' (h t))
    (hν : ∀ t, fderiv ℝ Θ (laneCurve w t) (1, 0, 0) = (1, 0, 0)) (a : C × Bool) :
    (lane w a (Icc p q)).map Θ = lane w' a (Icc (h p) (h q)) := by
  rw [lane, curveFigureOn_map hΘ (differentiable_laneCurve hw),
    show Θ ∘ laneCurve w = laneCurve w' ∘ h from funext he, funext hν,
    curveFigureOn_laneCurve_comp hw' hh hpq hpos a]

variable [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A rectangular block with the whole width moves the point of a row along the second
coordinate. -/
theorem slide_rect (b h b' h' t : ℝ) :
    Block.slide (Block.rect 0 1 b h) (Block.rect 0 1 b' h') t =
      Block.rect 0 1 ((1 - smoothStep (1 / 3) (2 / 3) t) * b + smoothStep (1 / 3) (2 / 3) t * b')
        ((1 - smoothStep (1 / 3) (2 / 3) t) * h + smoothStep (1 / 3) (2 / 3) t * h') := by
  simp only [Block.slide, Block.rect, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  ext <;> simp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **A slide of the centre of the square is a lane.** -/
theorem tubeFigure_slide_point (a : C × Bool) (b h b' h' : ℝ) :
    (RibbonDiagramB.point a).tubeFigure
        (Block.slide (Block.rect 0 1 b h) (Block.rect 0 1 b' h')) =
      lane (fun t => b + h / 2 + smoothStep (1 / 3) (2 / 3) t * ((b' + h' / 2) - (b + h / 2)))
        a (Icc 0 1) := by
  rw [Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_slide _ _)]
  simp only [RibbonDiagramB.point, mem_singleton_iff, iSup_iSup_eq_left, slide_rect,
    Block.app_rect, Block.lin_rect, curveFigure, lane]
  congr 1 <;> funext t <;> simp [laneCurve]; ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbon over the centre of the square is a lane. -/
theorem cylinder_point (a : C × Bool) :
    (RibbonDiagramB.point a).cylinder = lane (fun _ => 1 / 2) a (Icc 0 1) := by
  rw [Boundary.cylinder_eq_iSup_curveFigure]
  simp only [RibbonDiagramB.point, mem_singleton_iff, iSup_iSup_eq_left, curveFigure, lane]
  rfl

/-- The vertical ribbon of a row with one entry is a lane. -/
theorem figure_id_of (a : C × Bool) :
    (RibbonDiagramB.id (FreeMonoidalCategory.of a) : RibbonDiagramB C _ _).figure =
      lane (fun _ => 1 / 2) a (Icc 0 1) :=
  cylinder_point a

end LatticeConjectures.Skein
