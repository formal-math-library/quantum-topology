/-
The chart data of the coupons that replace the stack at a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.FusedContent
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.FusedFigure
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackColumn
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackOuter
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.TopWindows

/-!
# A coupon below three coupons as data in the chart of a vertex

In the chart of a vertex the coupon over the empty row, drawn in the box of a stack profile, is a
rectangle below lines over the row. Each line is the graph of a smooth function of the height
that is constant from below the top of the box on. So with the straight lines over it up to three
rectangles at the legs, and the legs above these, it is the drawing of data in the chart.

## Main results

* `LatticeConjectures.Skein.StackProfile.isChartGood_stackData`: the data
  `LatticeConjectures.Skein.StackProfile.stackData` over given lines are a drawing.
* `LatticeConjectures.Skein.StackProfile.exists_chartBend`: the bend of the legs as a function
  of the height.
* `LatticeConjectures.Skein.StackProfile.exists_map_stackBox_coupon`: the coupon in the chart.
* `LatticeConjectures.Skein.StackProfile.exists_isChartGood`: the data of the drawing.
* `LatticeConjectures.Skein.ThickGraph.exists_isChartGood_fused`: the data of a vertex with the
  fused ends of the bands at it.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
  Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace LatticeConjectures.Skein

namespace StackProfile

variable (K : StackProfile)

/-- The bend of the legs of a coupon as a smooth function of the height in the chart. -/
theorem exists_chartBend :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ y, τ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ h, τ (K.upright h) = smoothStep (1 / 3) (2 / 3) (3 * h - 2)) ∧
      ∀ y, K.upright (8 / 9) ≤ y → τ y = 1 := by
  classical
  have hm := strictMono_of_deriv_pos K.deriv_upright_pos
  let τ : ℝ → ℝ := fun y =>
    if y ∈ range K.upright then smoothStep (1 / 3) (2 / 3) (3 * K.heightAt y - 2)
    else if y < K.upright (7 / 9) then 0 else 1
  have hup : ∀ h, τ (K.upright h) = smoothStep (1 / 3) (2 / 3) (3 * h - 2) := fun h => by
    simp only [τ, if_pos (mem_range_self h), K.heightAt_upright]
  have hlo : ∀ y, y < K.upright (7 / 9) → τ y = 0 := fun y hy => by
    by_cases hr : y ∈ range K.upright
    · obtain ⟨h, rfl⟩ := hr
      rw [hup, smoothStep_of_le (by norm_num) (by linarith [hm.lt_iff_lt.1 hy])]
    · simp only [τ, if_neg hr, if_pos hy]
  have hhi : ∀ y, K.upright (8 / 9) ≤ y → τ y = 1 := fun y hy => by
    by_cases hr : y ∈ range K.upright
    · obtain ⟨h, rfl⟩ := hr
      rw [hup, smoothStep_of_ge (by norm_num) (by linarith [hm.le_iff_le.1 hy])]
    · have := (hm.monotone (show (7 / 9 : ℝ) ≤ 8 / 9 by norm_num)).trans hy
      simp only [τ, if_neg hr, if_neg this.not_gt]
  refine ⟨τ, contDiff_iff_contDiffAt.2 fun y => ?_, fun y => ?_, hup, hhi⟩
  · by_cases hr : y ∈ range K.upright
    · refine (((contDiff_smoothStep (1 / 3) (2 / 3)).contDiffAt).comp y
        (((contDiffAt_const (c := (3 : ℝ))).mul (K.contDiffAt_heightAt hr).1).sub
          (contDiffAt_const (c := (2 : ℝ))))
        ).congr_of_eventuallyEq ?_
      filter_upwards [K.isOpen_range_across_upright.2.mem_nhds hr] with z hz
      exact if_pos hz
    · rcases lt_or_ge y (K.upright (7 / 9)) with h | h
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds h] with z hz using hlo z hz
      · have h8 : K.upright (8 / 9) < y := by
          by_contra hle
          obtain ⟨x, -, rfl⟩ := intermediate_value_Icc (by norm_num : (7 / 9 : ℝ) ≤ 8 / 9)
            K.contDiff_upright.continuous.continuousOn ⟨h, not_lt.1 hle⟩
          exact hr (mem_range_self x)
        refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h8] with z hz using hhi z (le_of_lt hz)
  · simp only [τ]
    split_ifs
    · exact ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩

universe u w v'

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ) (v : V) {C : Type w} [Category.{v'} C] [MonoidalCategory C]
  [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The upper leg of a coupon in the chart: the graph of a function of the height. -/
theorem map_stackBox_leg {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {y : ℝ}
    (hgy : ∀ s, K.across (leg true y s).2.1 = g (K.upright (2 / 3 + s / 3))) (d : Bool) (X : C) :
    (curveFigure (leg true y) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d) X).map
        (K.stackBox G v) =
      curveFigureOn (Icc (K.upright (2 / 3)) (K.upright 1))
        (fun z => G.vertexMap v (g z, z, 0))
        (fun z => fderiv ℝ (G.vertexMap v) (g z, z, 0) (0, 0, 1)) (outward d) X := by
  have hm := strictMono_of_deriv_pos K.deriv_upright_pos
  have hB : Differentiable ℝ (K.stackBox G v) :=
    (contDiffOn_univ.1 (K.isPositiveMap_stackBox G v).contDiffOn).differentiable (by simp)
  rw [curveFigure, curveFigureOn_map hB ((contDiff_leg true _).differentiable (by simp))]
  have hp : ∀ s, leg true y s = (1 / 2, (leg true y s).2.1, 2 / 3 + s / 3) := fun s => rfl
  have hline : ∀ s, K.stackBox G v (leg true y s) =
      G.vertexMap v (g (K.upright (2 / 3 + s / 3)), K.upright (2 / 3 + s / 3), 0) := fun s => by
    rw [hp s, ← hgy s]
    simp only [stackBox, Function.comp_apply, K.coords_middle]
  refine curveFigureOn_eq_of_change (h := fun s => K.upright (2 / 3 + s / 3)) ?_ _ fun s _ => ?_
  · rw [show (fun s : ℝ => K.upright (2 / 3 + s / 3)) =
      K.upright ∘ fun s => (1 / 3 : ℝ) * s + 2 / 3 by funext s; simp only [comp_apply]; ring_nf,
      image_comp, image_affine_Icc' (by norm_num),
      K.contDiff_upright.continuous.continuousOn.image_Icc_of_monotoneOn (by norm_num)
        (hm.monotone.monotoneOn _)]
    norm_num
  refine ⟨hline s, ⟨deriv K.upright (2 / 3 + s / 3) / 3, ?_, ?_⟩, deriv depthPlace (1 / 2), ?_, ?_⟩
  · have := K.deriv_upright_pos (2 / 3 + s / 3)
    cases d <;> simp only [outward, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_neg,
      mul_one, neg_neg, Nat.ofNat_pos, div_pos_iff_of_pos_right, gt_iff_lt] <;> positivity
  · have hh : HasDerivAt (fun s => K.upright (2 / 3 + s / 3))
        (deriv K.upright (2 / 3 + s / 3) / 3) s :=
      ((K.contDiff_upright.differentiable (by simp) _).hasDerivAt.comp s
        (((hasDerivAt_id s).div_const 3).const_add (2 / 3))).congr_deriv
          (by simp only [id_eq]; ring)
    rw [show K.stackBox G v ∘ leg true y = (fun z => G.vertexMap v (g z, z, 0)) ∘
      fun s => K.upright (2 / 3 + s / 3) from funext hline]
    have hd : DifferentiableAt ℝ (fun z => G.vertexMap v (g z, z, 0))
        (K.upright (2 / 3 + s / 3)) := by
      refine (((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
        (vertexCoreDom_subset ?_))).differentiableAt (by simp)).comp _
        ((hg.differentiable (by simp) _).prodMk
          (differentiableAt_id.prodMk (differentiableAt_const _)))
      have := K.coords_mem (1 / 2, (leg true y s).2.1, 2 / 3 + s / 3)
      rwa [K.coords_middle, hgy s] at this
    exact (hd.hasDerivAt.scomp s hh).deriv
  · obtain ⟨c, hc, hd⟩ := hasDerivAt_depthPlace (1 / 2)
    rwa [hd.deriv]
  · rw [hp s, K.fderiv_stackBox_middle, hgy s]

/-- **The coupon over the empty row in the chart of the vertex**: below lines over smooth
functions of the height, ordered as the row, constant over the upper end of their bend. -/
theorem exists_map_stackBox_coupon (X : FreeMonoidalCategory (C × Bool)) (φ : 𝟙_ C ⟶ obj X) :
    ∃ g : Fin (ends X).length → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (g j)) ∧ (∀ j y, g j y ∈ Ioo (K.across 0) (K.across 1)) ∧
      (∀ i j, i < j → ∀ y, g i y < g j y) ∧
      (∀ j, g j (K.upright (2 / 3)) ∈ Ioo (K.across (1 / 4)) (K.across (3 / 4))) ∧
      (∀ j y, K.upright (8 / 9) ≤ y → g j y = K.across (rowY X j)) ∧
      (RibbonDiagramB.coupon FreeMonoidalCategory.unit X φ).figure.map (K.stackBox G v) =
        (⨆ j, curveFigureOn (Icc (K.upright (2 / 3)) (K.upright 1))
          (fun y => G.vertexMap v (g j y, y, 0))
          (fun y => fderiv ℝ (G.vertexMap v) (g j y, y, 0) (0, 0, 1))
          (outward (rowEnd X j).2) (rowEnd X j).1) ⊔
        (∅, {(unitSquare.domRestrict fun q =>
          G.vertexMap v (K.across (1 / 4 + q.1 / 2), K.upright (1 / 3 + q.2 / 3), 0),
          Arrow.mk ((rowIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫
            φ ≫ (rowIso X).inv))}) := by
  obtain ⟨τ, hτ, hτ01, hτup, hτ1⟩ := K.exists_chartBend
  have hA := strictMono_of_deriv_pos K.deriv_across_pos
  let p : Fin (ends X).length → ℝ → ℝ := fun j y =>
    rowY X j + (1 - τ y) * (1 / 4 - rowY X j / 2)
  have hp : ∀ j y, p j y ∈ Ioo (0 : ℝ) 1 := fun j y => by
    obtain ⟨h0, h1⟩ := rowY_mem X j
    obtain ⟨h2, h3⟩ := hτ01 y
    constructor <;> simp only [p] <;> nlinarith
  refine ⟨fun j y => K.across (p j y), fun j => K.contDiff_across.comp
      (contDiff_const.add ((contDiff_const.sub hτ).mul contDiff_const)),
    fun j y => ⟨hA (hp j y).1, hA (hp j y).2⟩, fun i j hij y => hA ?_, fun j => ?_,
    fun j y hy => by simp [p, hτ1 y hy], ?_⟩
  · have := strictMono_rowY X hij
    obtain ⟨h2, h3⟩ := hτ01 y
    simp only [p]
    nlinarith
  · obtain ⟨h0, h1⟩ := rowY_mem X j
    simp only [p]
    rw [hτup, smoothStep_of_le (by norm_num) (by norm_num)]
    exact ⟨hA (by linarith), hA (by linarith)⟩
  simp only [RibbonDiagramB.figure, Figure.map_sup]
  rw [show (⨆ z ∈ (places (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).zip
      (ends FreeMonoidalCategory.unit), legFigure (C := C) false z.1 z.2) = ⊥ by
    simp [places, RibbonDiagramB.ends]]
  rw [show Figure.map (K.stackBox G v) (⊥ : Figure C) = ⊥ from
    Prod.ext (image_empty _) (image_empty _), bot_sup_eq,
    iSup_zip_eq X fun m c => legFigure true m c]
  simp only [Figure.map_iSup]
  congr 1
  · refine iSup_congr fun j => K.map_stackBox_leg G v (K.contDiff_across.comp
      (contDiff_const.add ((contDiff_const.sub hτ).mul contDiff_const))) (fun s => ?_) _ _
    simp only [leg, if_true, Function.comp_apply, hτup]
    rw [show 3 * (2 / 3 + s / 3) - 2 = s by ring]
    rfl
  · refine Prod.ext (image_empty _) ?_
    simp only [Figure.map, image_singleton]
    refine congrArg (fun w => ({w} : Set _)) (Prod.ext (funext fun q => ?_) rfl)
    simp only [Function.comp_apply, Set.domRestrict, square, stackBox, K.coords_middle]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A line that is constant from some height on has, above that height, the figure of the
vertical of the chart over its place. -/
theorem _root_.LatticeConjectures.Skein.ThickGraph.curveFigureOn_eq_const {g : ℝ → ℝ}
    {x a b y₀ : ℝ} (hy₀ : y₀ < a)
    (hg : ∀ y, y₀ ≤ y → g y = x) (σ : ℝ) (X : C) (hσ : σ ≠ 0) :
    curveFigureOn (Icc a b) (fun y => G.vertexMap v (g y, y, 0))
        (fun y => fderiv ℝ (G.vertexMap v) (g y, y, 0) (0, 0, 1)) σ X =
      curveFigureOn (Icc a b) (fun y => G.vertexMap v (x, y, 0))
        (fun y => fderiv ℝ (G.vertexMap v) (x, y, 0) (0, 0, 1)) σ X := by
  refine curveFigureOn_eq_of_change (h := id) (image_id _) X fun y hy => ?_
  have he : ∀ᶠ z in 𝓝 y, g z = x := eventually_of_mem
    (Ioi_mem_nhds (hy₀.trans_le hy.1)) fun z hz => hg z (le_of_lt hz)
  refine ⟨by simp [he.self_of_nhds], ⟨1, by simpa using mul_self_pos.2 hσ, ?_⟩, 1, one_pos,
    by simp [he.self_of_nhds]⟩
  rw [one_smul]
  exact EventuallyEq.deriv_eq (he.mono fun z hz => by simp only [hz])

variable {W : Fin 3 → FreeMonoidalCategory (C × Bool)} {t : Fin 3 → C × Bool}

omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Places in the order of the lanes that all are places of a row with as many entries number
the row. -/
theorem exists_laneEquiv {X : FreeMonoidalCategory (C × Bool)}
    (hX : ends X = ends (bottomRow W)) {place : LaneIndex W → ℝ}
    (hplace : ∀ a, ∃ j, K.across (rowY X j) = place a ∧ rowEnd X j = rowEnd (W a.1) a.2)
    (hlt : ∀ a b, laneLt a b → place a < place b) :
    ∃ σ : LaneIndex W ≃ Fin (ends X).length, (∀ a b, laneLt a b → σ a < σ b) ∧
      ∀ a, K.across (rowY X (σ a)) = place a ∧ rowEnd X (σ a) = rowEnd (W a.1) a.2 := by
  choose j hj using hplace
  have hinj : Function.Injective j := fun a b e => by
    by_contra hne
    rcases laneLt_or hne with h | h
    · exact absurd (hlt a b h) (by rw [← (hj a).1, ← (hj b).1, e]; exact lt_irrefl _)
    · exact absurd (hlt b a h) (by rw [← (hj a).1, ← (hj b).1, e]; exact lt_irrefl _)
  have hcard : Fintype.card (LaneIndex W) = Fintype.card (Fin (ends X).length) := by
    simp [hX, RibbonDiagramB.ends, Fin.sum_univ_three]
    omega
  refine ⟨Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).2 ⟨hinj, hcard⟩),
    fun a b h => ?_, hj⟩
  have := hlt a b h
  rw [← (hj a).1, ← (hj b).1] at this
  exact (strictMono_rowY X).lt_iff_lt.1 ((strictMono_of_deriv_pos K.deriv_across_pos).lt_iff_lt.1
    this)

/-- The data of a coupon over the stack, lines over the places `g` up to rectangles between `cl`
and `cr`, and the legs above these. -/
def stackData (g : LaneIndex W → ℝ → ℝ) (cl cr : Fin 3 → ℝ) : FusedData W where
  level := ![K.upright (1 / 3), K.upright (2 / 3), 37 / 32, 75 / 64]
  root x := K.across (1 / 4 + x / 2)
  coupon i x := cl i + (cr i - cl i) * x
  lane a s := g a (levelLine (K.upright (2 / 3)) (37 / 32) s)
  topLine i _ := ![-1, 0, 1] i

omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- These data are a drawing in the chart. -/
theorem isChartGood_stackData (hK : K.upright 1 ≤ 37 / 32) {g : LaneIndex W → ℝ → ℝ}
    (hg : ∀ a, ContDiff ℝ ∞ (g a)) (hgm : ∀ a y, g a y ∈ Ioo (K.across 0) (K.across 1))
    (hglt : ∀ a b, laneLt a b → ∀ y, g a y < g b y)
    (hg0 : ∀ a, g a (K.upright (2 / 3)) ∈ Ioo (K.across (1 / 4)) (K.across (3 / 4)))
    {cl cr : Fin 3 → ℝ}
    (hc : ∀ i, -(191 / 128) < cl i ∧ cr i < 191 / 128 ∧ ![-1, 0, 1] i ∈ Ioo (cl i) (cr i))
    (hsep : ∀ i j, i < j → cr i < cl j)
    (hin : ∀ a, g a (37 / 32) ∈ Ioo (cl a.1) (cr a.1)) :
    (K.stackData g cl cr).IsChartGood := by
  have hA := strictMono_of_deriv_pos K.deriv_across_pos
  have hm := strictMono_of_deriv_pos K.deriv_upright_pos
  have h13 : 25 / 32 < K.upright (1 / 3) := K.upright_quarter ▸ hm (by norm_num)
  have h12 : K.upright (1 / 3) < K.upright (2 / 3) := hm (by norm_num)
  have h21 : K.upright (2 / 3) < K.upright 1 := hm (by norm_num)
  exact
    { level_strictMono := Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i <;> simp [stackData] <;> linarith
      level_mem := fun i => by
        fin_cases i <;> simp [stackData] <;> constructor <;> linarith
      contDiff_root := K.contDiff_across.comp (contDiff_const.add (contDiff_id.div_const 2))
      contDiff_coupon := fun i => contDiff_const.add (contDiff_const.mul contDiff_id)
      contDiff_lane := fun a => (hg a).comp (contDiff_const.add (contDiff_const.mul contDiff_id))
      contDiff_topLine := fun i => contDiff_const
      deriv_root_pos := fun x _ => by
        have h : HasDerivAt (K.stackData g cl cr).root
            (deriv K.across (1 / 4 + x / 2) * (1 / 2)) x :=
          (K.contDiff_across.differentiable (by simp) _).hasDerivAt.comp x
            (((hasDerivAt_id x).div_const 2).const_add (1 / 4))
        rw [h.deriv]
        linarith [K.deriv_across_pos (1 / 4 + x / 2)]
      deriv_coupon_pos := fun i x _ => by
        have h : HasDerivAt ((K.stackData g cl cr).coupon i) (cr i - cl i) x :=
          (((hasDerivAt_id x).const_mul _).const_add _).congr_deriv (mul_one _)
        rw [h.deriv]
        exact sub_pos.2 ((hc i).2.2.1.trans (hc i).2.2.2)
      root_mem := by
        have h0 : K.across 0 < K.across (1 / 4 + 0 / 2) := hA (by norm_num)
        have h1 : K.across (1 / 4 + 1 / 2) < K.across 1 := hA (by norm_num)
        rw [K.across_zero] at h0
        rw [K.across_one] at h1
        constructor <;> simp only [stackData] <;> linarith
      coupon_mem := fun i => by simpa [stackData] using ⟨(hc i).1, (hc i).2.1⟩
      coupon_lt := fun i j h => by simpa [stackData] using hsep i j h
      lane_mem := fun a s _ => by
        obtain ⟨h0, h1⟩ := hgm a (levelLine (K.upright (2 / 3)) (37 / 32) s)
        rw [K.across_zero] at h0
        rw [K.across_one] at h1
        constructor <;> simp only [stackData] <;> linarith
      lane_lt := fun a b h s _ => hglt a b h _
      lane_zero := fun a => by
        simp only [stackData, levelLine, mul_zero, add_zero, zero_div,
          show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num]
        exact hg0 a
      lane_one := fun a => by simpa [stackData, levelLine] using hin a
      topLine_mem := fun i s _ => ⟨(hc i).1.trans (hc i).2.2.1, (hc i).2.2.2.trans (hc i).2.1⟩
      topLine_lt := fun i j h s _ =>
        ((hc i).2.2.2.trans (hsep i j h)).trans (hc j).2.2.1
      topLine_zero := fun i => by simpa [stackData] using (hc i).2.2
      topLine_one := fun i => Eventually.of_forall fun _ => rfl }

/-- **The data of the coupons that replace the stack at a vertex.** A coupon over the empty row
in the box of the stack, straight lines over it up to rectangles at the three legs, and the legs
above these make the figure of data that are a drawing in the chart, up to the parameters of the
lower square. -/
theorem exists_isChartGood (hK : K.upright 1 ≤ 37 / 32) {X : FreeMonoidalCategory (C × Bool)}
    (φ' : 𝟙_ C ⟶ obj X) (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i)))
    (hX : ends X = ends (bottomRow W))
    (hφ : Arrow.mk ((rowIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫
          φ' ≫ (rowIso X).inv) =
        Arrow.mk ((rowIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫
          φ ≫ (rowIso (bottomRow W)).inv))
    (place : LaneIndex W → ℝ)
    (hplace : ∀ a, ∃ j, K.across (rowY X j) = place a ∧ rowEnd X j = rowEnd (W a.1) a.2)
    (hlt : ∀ a b, laneLt a b → place a < place b)
    (cl cr : Fin 3 → ℝ)
    (hc : ∀ i, -(191 / 128) < cl i ∧ cr i < 191 / 128 ∧ ![-1, 0, 1] i ∈ Ioo (cl i) (cr i))
    (hsep : ∀ i j, i < j → cr i < cl j) (hin : ∀ a, place a ∈ Ioo (cl a.1) (cr a.1)) :
    ∃ Fd : FusedData W, Fd.IsChartGood ∧
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Fd.chartFigure G v t φ f) =
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
          ((RibbonDiagramB.coupon FreeMonoidalCategory.unit X φ').figure.map (K.stackBox G v) ⊔
            ((⨆ a, curveFigureOn (Icc (K.upright 1) (37 / 32))
                (fun y => G.vertexMap v (place a, y, 0))
                (fun y => fderiv ℝ (G.vertexMap v) (place a, y, 0) (0, 0, 1))
                (outward (rowEnd (W a.1) a.2).2) (rowEnd (W a.1) a.2).1) ⊔
              (⨆ i, curveFigureOn (Icc (75 / 64) (19 / 16))
                (fun y => G.vertexMap v (![-1, 0, 1] i, y, 0))
                (fun y => fderiv ℝ (G.vertexMap v) (![-1, 0, 1] i, y, 0) (0, 0, 1))
                (outward (t i).2) (t i).1) ⊔
              (∅, range fun i => (unitSquare.domRestrict fun q =>
                G.vertexMap v (cl i + (cr i - cl i) * q.1, 37 / 32 + q.2 / 64, 0),
                Arrow.mk ((rowIso (W i)).hom ≫ f i ≫
                  (rowIso (FreeMonoidalCategory.of (t i))).inv))))) := by
  obtain ⟨σ, hσ, hσp⟩ := K.exists_laneEquiv hX hplace hlt
  obtain ⟨g, hg, hgm, hglt, hg0, hg1, hfig⟩ := K.exists_map_stackBox_coupon G v X φ'
  have hm := strictMono_of_deriv_pos K.deriv_upright_pos
  have hgp : ∀ a y, K.upright (8 / 9) ≤ y → g (σ a) y = place a := fun a y hy => by
    rw [hg1 _ y hy, (hσp a).1]
  have h21 : K.upright (2 / 3) < K.upright 1 := hm (by norm_num)
  have h89 : K.upright (8 / 9) < K.upright 1 := hm (by norm_num)
  let Fd := K.stackData (fun a => g (σ a)) cl cr
  have hgood : Fd.IsChartGood := K.isChartGood_stackData hK (fun a => hg _) (fun a => hgm _)
    (fun a b h => hglt _ _ (hσ a b h)) (fun a => hg0 _) hc hsep
    fun a => by rw [hgp a _ (h89.le.trans hK)]; exact hin a
  refine ⟨Fd, hgood, ?_⟩
  have hlane : ∀ a, curveFigure
      (fun s => G.vertexMap v (Fd.lane a s, levelLine (Fd.level 1) (Fd.level 2) s, 0))
      (fun s => fderiv ℝ (G.vertexMap v)
        (Fd.lane a s, levelLine (Fd.level 1) (Fd.level 2) s, 0) (0, 0, 1))
      (outward (rowEnd (W a.1) a.2).2) (rowEnd (W a.1) a.2).1 =
      curveFigureOn (Icc (K.upright (2 / 3)) (K.upright 1))
          (fun y => G.vertexMap v (g (σ a) y, y, 0))
          (fun y => fderiv ℝ (G.vertexMap v) (g (σ a) y, y, 0) (0, 0, 1))
          (outward (rowEnd X (σ a)).2) (rowEnd X (σ a)).1 ⊔
        curveFigureOn (Icc (K.upright 1) (37 / 32)) (fun y => G.vertexMap v (place a, y, 0))
          (fun y => fderiv ℝ (G.vertexMap v) (place a, y, 0) (0, 0, 1))
          (outward (rowEnd (W a.1) a.2).2) (rowEnd (W a.1) a.2).1 := fun a => by
    rw [(hσp a).2, ← G.curveFigureOn_eq_const v h89 (hgp a) _ _
      (by cases (rowEnd (W a.1) a.2).2 <;> simp [outward]), ← curveFigureOn_union,
      Icc_union_Icc_eq_Icc h21.le hK, ← curveFigure_comp_affine (h21.trans_le hK)]
    rfl
  have htop : ∀ i, curveFigure
      (fun s => G.vertexMap v (Fd.topLine i s, levelLine (Fd.level 3) (19 / 16) s, 0))
      (fun s => fderiv ℝ (G.vertexMap v)
        (Fd.topLine i s, levelLine (Fd.level 3) (19 / 16) s, 0) (0, 0, 1))
      (outward (t i).2) (t i).1 =
      curveFigureOn (Icc (75 / 64) (19 / 16)) (fun y => G.vertexMap v (![-1, 0, 1] i, y, 0))
        (fun y => fderiv ℝ (G.vertexMap v) (![-1, 0, 1] i, y, 0) (0, 0, 1))
        (outward (t i).2) (t i).1 := fun i => by
    rw [← curveFigure_comp_affine (show (75 / 64 : ℝ) < 19 / 16 by norm_num)]
    rfl
  have hroot := isSameCoupon_levelChange K.contDiff_upright K.deriv_upright_pos
    (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
    fun x y => G.vertexMap v (K.across (1 / 4 + x / 2), y, 0)
  have hq : ∀ s : ℝ, levelLine (1 / 3) (2 / 3) s = 1 / 3 + s / 3 := fun s => by
    rw [levelLine]; ring
  have hq' : ∀ s : ℝ, levelLine (37 / 32) (75 / 64) s = 37 / 32 + s / 64 := fun s => by
    rw [levelLine]; ring
  simp only [hq] at hroot
  rw [hfig, ← σ.iSup_comp]
  refine image_eq_of_sameCoupon id ?_ ?_ ?_
  · simp only [FusedData.chartFigure, hlane, htop, iSup_sup_eq, Prod.fst_sup, sup_eq_union,
      union_empty]
    simp only [union_assoc]
  all_goals simp only [FusedData.chartFigure, Prod.snd_sup, Prod.snd_iSup, curveFigure,
    curveFigureOn_snd, sup_eq_union, iSup_eq_iUnion, iUnion_empty, empty_union, singleton_union,
    forall_mem_insert, forall_mem_range, exists_mem_insert, exists_range_iff]
  all_goals simp only [Fd, stackData, Matrix.cons_val, hq']
  · exact ⟨Or.inl ⟨hφ.symm, hroot⟩, fun i => Or.inr ⟨i, rfl, IsSameCoupon.refl _⟩⟩
  · exact ⟨Or.inl ⟨hφ, hroot.symm⟩, fun i => Or.inr ⟨i, rfl, IsSameCoupon.refl _⟩⟩

end StackProfile

namespace ThickGraph

universe u w v'

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) {L : PlaquetteCurves Γ P} {p : P} {C : Type w}
  [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The legs of a vertex are its leg darts, at the places `-1`, `0` and `1`. -/
theorem legDarts_spec (hΓ : Γ.IsTrivalent) (v : V) (i : Fin 3) :
    (G.legDarts v)[i.1]'i.2 = G.legDart v i ∧
      legPosition Γ G.base ((G.legDarts v)[i.1]'i.2) = ![-1, 0, 1] i := by
  have h : (G.legDarts v)[i.1]'i.2 = G.legDart v i := by fin_cases i <;> rfl
  refine ⟨h, ?_⟩
  rw [h, legPosition_legDart hΓ]
  fin_cases i <;> norm_num [legColumn]

omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The darts at a vertex are its three legs. -/
theorem iSup_dartsAt_eq (hΓ : Γ.IsTrivalent) (v : V) {α : Type*} [CompleteLattice α] (g : D → α) :
    (⨆ d : {d // Γ.vert d = v}, g d.1) = ⨆ i : Fin 3, g ((G.legDarts v)[i.1]'i.2) :=
  le_antisymm (iSup_le fun ⟨d, hd⟩ => by
    subst hd
    obtain ⟨i, hi⟩ := exists_legDart (G := G) hΓ d
    exact le_iSup_of_le i (congrArg g (hi.symm.trans (G.legDarts_spec hΓ _ i).1.symm)).le)
    (iSup_le fun i => le_iSup (fun d : {d // Γ.vert d = v} => g d.1)
      ⟨_, (G.legDarts_spec hΓ v i).1.symm ▸ vert_legDart v i⟩)

omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lanes of the windows of a vertex are the lines over the edges of its legs, from left to
right in the chart of the vertex. -/
theorem exists_windowLine {n : E → ℕ} {line : ∀ e, Fin (n e) → LineIndex L p}
    (hline : ∀ i, ∃ k, line (lineEdge L p i) k = i)
    (hedge : ∀ e k, lineEdge L p (line e k) = e)
    (hanti : ∀ e, StrictAnti fun k => G.lineU L p (line e k))
    {X : C} {dir : Bool} {up : E → Bool} {col : E → C} {a : ∀ e, Fin (n e) → C × Bool}
    (ha : ∀ e k, a e k = (Sum.elim (fun _ => X) col (line e k),
      G.lineDir L p dir up (line e k))) (v : V) :
    ∃ lineOf : LaneIndex (G.windowRow a v) → LineIndex L p,
      (∀ b, lineEdge L p (lineOf b) = Γ.edge ((G.legDarts v)[b.1.1]'b.1.2)) ∧
      (∀ b, rowEnd (G.windowRow a v b.1) b.2 = (Sum.elim (fun _ => X) col (lineOf b),
        !(G.isHead ((G.legDarts v)[b.1.1]'b.1.2) == G.lineDir L p dir up (lineOf b)))) ∧
      (∀ (i : Fin 3) l, lineEdge L p l = Γ.edge ((G.legDarts v)[i.1]'i.2) →
        ∃ j, lineOf ⟨i, j⟩ = l) ∧
      ∀ i j j', j < j' →
        outward (G.isHead ((G.legDarts v)[i.1]'i.2)) * G.lineU L p (lineOf ⟨i, j⟩) <
          outward (G.isHead ((G.legDarts v)[i.1]'i.2)) * G.lineU L p (lineOf ⟨i, j'⟩) := by
  have hlen : ∀ i : Fin 3, (ends (G.windowRow a v i)).length =
      n (Γ.edge ((G.legDarts v)[i.1]'i.2)) := fun i => by
    rw [windowRow, ends_listRow, endList]
    cases G.isHead _ <;> simp
  let num : ∀ b : LaneIndex (G.windowRow a v),
      Fin (n (Γ.edge ((G.legDarts v)[b.1.1]'b.1.2))) := fun b =>
    bif G.isHead ((G.legDarts v)[b.1.1]'b.1.2) then (Fin.cast (hlen b.1) b.2).rev
    else Fin.cast (hlen b.1) b.2
  refine ⟨fun b => line _ (num b), fun b => hedge _ _, fun b => ?_, fun i l hl => ?_,
    fun i j j' h' => ?_⟩
  · cases hb : G.isHead ((G.legDarts v)[b.1.1]'b.1.2) <;>
      simp [rowEnd, windowRow, ends_listRow, endList, num, hb, ha, Fin.cast]
  · obtain ⟨k, hk⟩ : ∃ k, line (Γ.edge ((G.legDarts v)[i.1]'i.2)) k = l := hl ▸ hline l
    refine ⟨Fin.cast (hlen i).symm
      (bif G.isHead ((G.legDarts v)[i.1]'i.2) then k.rev else k), ?_⟩
    simp only [num]
    cases G.isHead ((G.legDarts v)[i.1]'i.2) <;> simp [hk]
  · simp only [num]
    cases G.isHead ((G.legDarts v)[i.1]'i.2) <;>
      simp only [outward, cond_true, cond_false, Bool.false_eq_true, if_false, if_true]
    · have : G.lineU L p (line _ (Fin.cast (hlen i) j')) <
          G.lineU L p (line _ (Fin.cast (hlen i) j)) := hanti _ h'
      linarith
    · have : G.lineU L p (line _ (Fin.cast (hlen i) j).rev) <
          G.lineU L p (line _ (Fin.cast (hlen i) j').rev) := hanti _ (Fin.rev_lt_rev.2 h')
      linarith

/-- The sides of the rectangle of a leg at place `x` that spans the band `(l, u)` of its edge,
seen from either end. -/
theorem legRectangle_spec {l u : ℝ} (hl : l ∈ Ioo (-1 : ℝ) 0) (hu : u ∈ Ioo (0 : ℝ) 1) (b : Bool)
    (x : ℝ) :
    (x + cond b l (-u) / 4 < x ∧ x < x + (cond b l (-u) + (u - l)) / 4 ∧
      x - 1 / 4 < x + cond b l (-u) / 4 ∧ x + (cond b l (-u) + (u - l)) / 4 < x + 1 / 4) ∧
    ∀ w ∈ Ioo l u, x + outward b * (w / 4) ∈
      Ioo (x + cond b l (-u) / 4) (x + (cond b l (-u) + (u - l)) / 4) := by
  obtain ⟨h1, h2⟩ := hl
  obtain ⟨h3, h4⟩ := hu
  cases b <;> simp only [outward, cond_true, cond_false, Bool.false_eq_true, if_false, if_true] <;>
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun w ⟨hw, hw'⟩ => ⟨by linarith, by linarith⟩⟩

omit [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The end of a line at a vertex is a point of the top row over its place. -/
theorem exists_rowY_topRow (K : StackProfile) {v : V}
    (htop : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1)
    {X : C} {dir : Bool} {up : E → Bool} {col : E → C} (l : LineIndex L p) (b : Bool)
    (hv : Γ.vert (G.endDart (lineEdge L p l) b) = v) :
    ∃ j, K.across (rowY (G.topRow L p v X dir up col) j) =
        G.laneEndPlace (lineEdge L p l) (G.lineU L p l) b ∧
      rowEnd (G.topRow L p v X dir up col) j =
        (Sum.elim (fun _ => X) col l, !(b == G.lineDir L p dir up l)) := by
  obtain ⟨j, hj⟩ := (mem_boundary_pts_iff _).1
    ((G.mem_boundary_topRow_iff_line (X := X) (dir := dir) (up := up) (col := col) htop _).2
      ⟨l, b, hv, rfl⟩)
  simp only [Prod.mk.injEq, true_and] at hj
  exact ⟨j, by rw [← hj.1, K.across_rowAt (K.mem_range_across
    (G.laneEndPlace_mem _ _ (lineU_mem l)))], Prod.ext hj.2.1.symm hj.2.2.symm⟩

/-- **The data of a vertex with the fused ends of the bands at it**: the coupon of the top row in
the box of the stack and, at each dart, its fused end are the figure in the chart of data that
are a drawing, with the coupons of the maps at the legs. -/
theorem exists_isChartGood_fused (K : StackProfile) (v : V) (hK : K.upright 1 ≤ 37 / 32)
    (htop : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1)
    {n : E → ℕ} {line : ∀ e, Fin (n e) → LineIndex L p}
    (hline : ∀ i, ∃ k, line (lineEdge L p i) k = i)
    (hedge : ∀ e k, lineEdge L p (line e k) = e)
    (hanti : ∀ e, StrictAnti fun k => G.lineU L p (line e k))
    {X : C} {dir : Bool} {up : E → Bool} {col : E → C} {a : ∀ e, Fin (n e) → C × Bool}
    (ha : ∀ e k, a e k = (Sum.elim (fun _ => X) col (line e k),
      G.lineDir L p dir up (line e k)))
    {lo hi : E → ℝ} (hlo : ∀ e, lo e ∈ Ioo (-1 : ℝ) 1) (hhi : ∀ e, hi e ∈ Ioo (-1 : ℝ) 1)
    (hu : ∀ i, G.lineU L p i ∈ Ioo (lo (lineEdge L p i)) (hi (lineEdge L p i)))
    (up' : E → Bool) (col' : E → C)
    (φ₀ : 𝟙_ C ⟶ obj (G.topRow L p v X dir up col))
    (f : ∀ d, obj (listRow (G.endList a d)) ⟶
      obj (FreeMonoidalCategory.of (G.legEnd up' col' d))) :
    ∃ Fd : FusedData (G.windowRow a v), Fd.IsChartGood ∧
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
        (Fd.chartFigure G v (fun i => G.legEnd up' col' ((G.legDarts v)[i.1]'i.2))
          (φ₀ ≫ (rowTransport (ends_topRow_eq_windows hline hedge hanti ha)).hom)
          fun i => f ((G.legDarts v)[i.1]'i.2)) =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
        ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (G.topRow L p v X dir up col) φ₀
            ).figure.map (K.stackBox G v) ⊔
          ⨆ d : {d // Γ.vert d = v}, G.fusedEnd (lineEdge L p) (G.lineU L p)
            (G.lineDir L p dir up) (Sum.elim (fun _ => X) col) (K.upright 1) lo hi up' col'
            (fun d => Arrow.mk ((rowIso (listRow (G.endList a d))).hom ≫ f d ≫
              (rowIso (FreeMonoidalCategory.of (G.legEnd up' col' d))).inv)) d.1) := by
  have hu1 : ∀ i, G.lineU L p i ∈ Ioo (-1 : ℝ) 1 := fun i => lineU_mem i
  have hpos := fun j => (G.legDarts_spec L.trivalent v j).2
  have hvert : ∀ j : Fin 3, Γ.vert ((G.legDarts v)[j.1]'j.2) = v := fun j => by
    rw [(G.legDarts_spec L.trivalent v j).1, vert_legDart]
  obtain ⟨lineOf, hlineOf, hend, hsurj, hmono⟩ :=
    G.exists_windowLine hline hedge hanti ha v
  let place : LaneIndex (G.windowRow a v) → ℝ := fun b =>
    G.laneEndPlace (Γ.edge ((G.legDarts v)[b.1.1]'b.1.2)) (G.lineU L p (lineOf b))
      (G.isHead ((G.legDarts v)[b.1.1]'b.1.2))
  have hplace : ∀ b, ∃ j, K.across (rowY (G.topRow L p v X dir up col) j) = place b ∧
      rowEnd (G.topRow L p v X dir up col) j = rowEnd (G.windowRow a v b.1) b.2 := fun b => by
    obtain ⟨j, hj, hj'⟩ := G.exists_rowY_topRow K htop (X := X) (dir := dir) (up := up) (col := col)
      (lineOf b) (G.isHead ((G.legDarts v)[b.1.1]'b.1.2))
      (by rw [hlineOf, G.endDart_isHead, hvert b.1])
    exact ⟨j, by rw [hj, hlineOf], hj'.trans (hend b).symm⟩
  -- the rectangles
  let cl : Fin 3 → ℝ := fun i => legPosition Γ G.base ((G.legDarts v)[i.1]'i.2) +
    cond (G.isHead ((G.legDarts v)[i.1]'i.2)) (lo (Γ.edge ((G.legDarts v)[i.1]'i.2)))
      (-hi (Γ.edge ((G.legDarts v)[i.1]'i.2))) / 4
  let cr : Fin 3 → ℝ := fun i => legPosition Γ G.base ((G.legDarts v)[i.1]'i.2) +
    (cond (G.isHead ((G.legDarts v)[i.1]'i.2)) (lo (Γ.edge ((G.legDarts v)[i.1]'i.2)))
      (-hi (Γ.edge ((G.legDarts v)[i.1]'i.2))) + (hi (Γ.edge ((G.legDarts v)[i.1]'i.2)) -
        lo (Γ.edge ((G.legDarts v)[i.1]'i.2)))) / 4
  have hband : ∀ e, lo e < 0 ∧ 0 < hi e := fun e => by
    have h := hu (Sum.inr e)
    simpa only [lineU, lineEdge, Sum.elim_inr, id_eq, mem_Ioo] using h
  have hrect := fun i : Fin 3 => legRectangle_spec
    (l := lo (Γ.edge ((G.legDarts v)[i.1]'i.2))) (u := hi (Γ.edge ((G.legDarts v)[i.1]'i.2)))
    ⟨(hlo _).1, (hband _).1⟩ ⟨(hband _).2, (hhi _).2⟩ (G.isHead ((G.legDarts v)[i.1]'i.2))
    (legPosition Γ G.base ((G.legDarts v)[i.1]'i.2))
  have hin : ∀ b, place b ∈ Ioo (cl b.1) (cr b.1) := fun b => by
    have h := hu (lineOf b)
    rw [hlineOf] at h
    simpa only [place, laneEndPlace, G.endDart_isHead] using (hrect b.1).2 _ h
  have hc4 : ∀ i, cl i < ![-1, 0, 1] i ∧ ![-1, 0, 1] i < cr i ∧
      ![-1, 0, 1] i - 1 / 4 < cl i ∧ cr i < ![-1, 0, 1] i + 1 / 4 := fun i => by
    simpa only [cl, cr, hpos] using (hrect i).1
  have hval : ∀ i : Fin 3, -1 ≤ (![-1, 0, 1] : Fin 3 → ℝ) i ∧
      (![-1, 0, 1] : Fin 3 → ℝ) i ≤ 1 := fun i => by fin_cases i <;> simp
  have hgap : ∀ i j : Fin 3, i < j →
      (![-1, 0, 1] : Fin 3 → ℝ) i + 1 ≤ ![-1, 0, 1] j := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | norm_num
  have hsep : ∀ i j, i < j → cr i < cl j := fun i j h => by
    linarith [hgap i j h, (hc4 i).2.2.2, (hc4 j).2.2.1]
  have hlt : ∀ b b', laneLt b b' → place b < place b' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ (h | ⟨h, h'⟩)
    · exact (hin ⟨i, j⟩).2.trans ((hsep i i' h).trans (hin ⟨i', j'⟩).1)
    · obtain rfl : i = i' := h
      simp only [place, laneEndPlace, G.endDart_isHead]
      linarith [hmono i j j' h']
  obtain ⟨Fd, hFd, hfig⟩ := K.exists_isChartGood G v hK
    (t := fun i => G.legEnd up' col' ((G.legDarts v)[i.1]'i.2)) φ₀
    (φ₀ ≫ (rowTransport (ends_topRow_eq_windows hline hedge hanti ha)).hom)
    (fun i => f ((G.legDarts v)[i.1]'i.2)) (ends_topRow_eq_windows hline hedge hanti ha)
    (arrow_comp_rowTransport (Z := FreeMonoidalCategory.unit)
      (ends_topRow_eq_windows hline hedge hanti ha) φ₀).symm place hplace hlt cl cr
    (fun i => ⟨by linarith [(hval i).1, (hc4 i).2.2.1], by linarith [(hval i).2, (hc4 i).2.2.2],
      (hc4 i).1, (hc4 i).2.1⟩) hsep hin
  refine ⟨Fd, hFd, hfig.trans (congrArg (fun T => Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
    ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (G.topRow L p v X dir up col) φ₀
      ).figure.map (K.stackBox G v) ⊔ T)) ?_)⟩
  have hlanes : ∀ (i : Fin 3) (g : LineIndex L p → Figure C),
      (⨆ j, g (lineOf ⟨i, j⟩)) =
        ⨆ (l) (_ : lineEdge L p l = Γ.edge ((G.legDarts v)[i.1]'i.2)), g l := fun i g =>
    le_antisymm (iSup_le fun j => le_iSup₂_of_le _ (hlineOf _) le_rfl)
      (iSup₂_le fun l hl => by
        obtain ⟨j, hj⟩ := hsurj i l hl
        exact le_iSup_of_le j (congrArg g hj).ge)
  have hsq : ∀ w : Fin 3 → (unitSquare → ℝ × ℝ × ℝ) × Arrow C,
      ((∅, range w) : Figure C) = ⨆ i, (∅, {w i}) := fun w =>
    Prod.ext (by simp) (by rw [Prod.snd_iSup, iSup_eq_iUnion, iUnion_singleton_eq_range])
  rw [G.iSup_dartsAt_eq L.trivalent, hsq, iSup_sigma, ← iSup_sup_eq, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  rw [G.fusedEnd_eq_chart hu1 (K.upright_zero ▸ strictMono_of_deriv_pos K.deriv_upright_pos
    zero_lt_one) hlo hhi, hvert i, ← hlanes i]
  congr 1
  congr 1
  · refine iSup_congr fun j => ?_
    rw [hend]
  · rw [hpos]
    rfl
  · refine congrArg (fun w => ((∅, {w}) : Figure C)) (Prod.ext (funext fun q => ?_) rfl)
    simp only [Set.domRestrict, cl, cr]
    ring_nf

end ThickGraph

end LatticeConjectures.Skein
