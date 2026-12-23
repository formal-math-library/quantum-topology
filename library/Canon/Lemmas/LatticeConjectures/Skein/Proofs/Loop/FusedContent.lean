/-
A coupon below three coupons in the box of a vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.SameCoupon
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.FusedStandard
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.StateBoxes
import Canon.Lemmas.Tangle.GraphVelocity

/-!
# The content of the box of a vertex

Above the height `49/64` the box of a vertex is a product in the chart of the vertex. A coupon
below three coupons drawn there in the chart, with any smooth lanes between them, is up to the
parameters of its squares the image of a diagram in the cube, which has the value of the
composite.

## Main definitions

* `LatticeConjectures.Skein.FusedData.chartFigure`: the figure of data in the chart of a vertex.
* `LatticeConjectures.Skein.FusedData.IsChartGood`: data that are a drawing in the chart.
* `LatticeConjectures.Skein.BoxProfile.IsContent`: profiles of boxes with room for such drawings.

## Main results

* `LatticeConjectures.Skein.exists_boxProfile_isContent`: there are such profiles.
* `LatticeConjectures.Skein.FusedData.IsChartGood.exists_diagram_chartFigure`: the diagram.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open Filter
open scoped ContDiff Topology Manifold

universe v u w

noncomputable section

namespace LatticeConjectures.Skein

/-- A function with positive derivative has on each interval a smooth inverse that is defined on
the whole line. -/
theorem exists_inverse_extension {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, 0 < deriv f x)
    {a b : ℝ} (hab : a < b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ Icc a b, g (f x) = x) ∧
      ∀ y ∈ Ioo (f a) (f b), f (g y) = y ∧ g y ∈ Ioo a b ∧ 0 < deriv g y := by
  obtain ⟨g₀, hg₀, hg₀s⟩ := exists_leftInverse_of_deriv_pos hf hd
  have hm := strictMono_of_deriv_pos hd
  set k := fun y => smoothStep (f (a - 1)) (f a) y * (1 - smoothStep (f b) (f (b + 1)) y) with hk
  set c := fun y => f a + k y * (y - f a) with hc
  have hcs : ContDiff ℝ ∞ c := contDiff_const.add (((contDiff_smoothStep _ _).mul
    (contDiff_const.sub (contDiff_smoothStep _ _))).mul (contDiff_id.sub contDiff_const))
  have h1 : f (a - 1) < f a := hm (by linarith)
  have h2 : f b < f (b + 1) := hm (by linarith)
  have hcid : ∀ y ∈ Icc (f a) (f b), c y = y := fun y hy => by
    simp only [hc, hk, smoothStep_of_ge h1 hy.1, smoothStep_of_le h2 hy.2]
    ring
  have hrange : ∀ y, c y ∈ range f := fun y => by
    have h3 : c y ∈ Icc (f (a - 1)) (f (b + 1)) := by
      have hab' := hm hab
      rcases le_or_gt y (f (a - 1)) with h | h
      · simp only [hc, hk, smoothStep_of_le h1 h, zero_mul, add_zero]
        exact ⟨h1.le, by linarith⟩
      rcases le_or_gt (f (b + 1)) y with h' | h'
      · simp only [hc, hk, smoothStep_of_ge h2 h', sub_self, mul_zero, zero_mul, add_zero]
        exact ⟨h1.le, by linarith⟩
      · have k0 : 0 ≤ k y :=
          mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
        have k1 : k y ≤ 1 :=
          mul_le_one₀ (smoothStep_le_one _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
            (sub_le_self _ (smoothStep_nonneg _ _ _))
        simp only [hc, mem_Icc]
        constructor <;> nlinarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show a - 1 ≤ b + 1 by linarith)
      hf.continuous.continuousOn h3
    exact ⟨x, hx⟩
  have hg : ContDiff ℝ ∞ (g₀ ∘ c) := contDiff_iff_contDiffAt.2 fun y => by
    obtain ⟨x, hx⟩ := hrange y
    exact (hx ▸ hg₀s x).comp y hcs.contDiffAt
  have hleft : ∀ x ∈ Icc a b, g₀ (c (f x)) = x := fun x hx => by
    rw [hcid _ ⟨hm.monotone hx.1, hm.monotone hx.2⟩, hg₀]
  have hval : ∀ y ∈ Ioo (f a) (f b), f (g₀ (c y)) = y ∧ g₀ (c y) ∈ Ioo a b := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo hab.le hf.continuous.continuousOn hy
    rw [hleft x (Ioo_subset_Icc_self hx)]
    exact ⟨rfl, hx⟩
  refine ⟨g₀ ∘ c, hg, hleft, fun y hy => ⟨(hval y hy).1, (hval y hy).2, ?_⟩⟩
  have hev : f ∘ (g₀ ∘ c) =ᶠ[𝓝 y] id :=
    eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz => (hval z hz).1
  have h3 := hev.deriv_eq.symm.trans (((hf.differentiable (by simp) _).hasDerivAt.comp y
    (hg.differentiable (by simp) y).hasDerivAt).deriv)
  rw [deriv_id] at h3
  by_contra! h4
  linarith [mul_nonpos_of_nonneg_of_nonpos (hd ((g₀ ∘ c) y)).le h4]

/-- The parameter between the images of two levels of the image of a point between the levels. -/
def levelChange (h : ℝ → ℝ) (a b s : ℝ) : ℝ :=
  (h (levelLine a b s) - h a) / (h b - h a)

section LevelChange

variable {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ x, 0 < deriv h x) {a b : ℝ} (hab : a < b)

include hh in
/-- The parameter between the images of two levels is smooth. -/
theorem contDiff_levelChange : ContDiff ℝ ∞ (levelChange h a b) :=
  ((hh.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).sub contDiff_const).div_const _

include hh hd hab in
/-- The parameter between the images of two levels increases. -/
theorem deriv_levelChange_pos (s : ℝ) : 0 < deriv (levelChange h a b) s := by
  have h1 : HasDerivAt (levelLine a b) (b - a) s :=
    (((hasDerivAt_id s).const_mul (b - a)).const_add a).congr_deriv (mul_one _)
  have h2 := ((((hh.differentiable (by simp)) _).hasDerivAt.comp s h1).sub_const (h a)).div_const
    (h b - h a)
  rw [show levelChange h a b = fun s => ((h ∘ levelLine a b) s - h a) / (h b - h a) from rfl,
    h2.deriv]
  exact div_pos (mul_pos (hd _) (sub_pos.2 hab))
    (sub_pos.2 (strictMono_of_deriv_pos hd hab))

/-- The parameter between the images of two levels at the lower level. -/
theorem levelChange_zero : levelChange h a b 0 = 0 := by
  simp [levelChange, levelLine]

include hd hab in
/-- The parameter between the images of two levels at the upper level. -/
theorem levelChange_one : levelChange h a b 1 = 1 := by
  simp [levelChange, levelLine, (sub_pos.2 (strictMono_of_deriv_pos hd hab)).ne']

include hh hd hab in
/-- The parameters between the images of two levels fill the unit interval. -/
theorem image_levelChange : levelChange h a b '' Icc 0 1 = Icc 0 1 := by
  rw [(contDiff_levelChange hh).continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one
      ((strictMono_of_deriv_pos (deriv_levelChange_pos hh hd hab)).monotone.monotoneOn _),
    levelChange_zero, levelChange_one hd hab]

include hd hab in
/-- The image of a point between two levels has this parameter between their images. -/
theorem levelLine_levelChange (s : ℝ) :
    levelLine (h a) (h b) (levelChange h a b s) = h (levelLine a b s) := by
  have := (sub_pos.2 (strictMono_of_deriv_pos hd hab)).ne'
  rw [levelLine, levelChange]
  field_simp
  ring

end LevelChange

/-- A square read with the heights between two levels in their images is the same coupon as the
square read with the levels between the two images. -/
theorem isSameCoupon_levelChange {X : Type*} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ x, 0 < deriv h x) {a b : ℝ} (hab : a < b) (Φ : ℝ → ℝ → X) :
    IsSameCoupon (unitSquare.domRestrict fun q => Φ q.1 (levelLine (h a) (h b) q.2))
      (unitSquare.domRestrict fun q => Φ q.1 (h (levelLine a b q.2))) := by
  have hm := strictMono_of_deriv_pos (deriv_levelChange_pos hh hd hab)
  have himg := image_levelChange hh hd hab
  refine isSameCoupon_of_height (hm.strictMonoOn _)
    (contDiff_levelChange hh).continuous.continuousOn levelChange_zero (levelChange_one hd hab)
    (fun q => ⟨q.2.1, himg.subset (mem_image_of_mem _ q.2.2)⟩) fun q => ?_
  exact congrArg (Φ q.1.1) (levelLine_levelChange hd hab _).symm

namespace BoxProfile

/-- A box with room for the content of a vertex above the height `49/64`. -/
structure IsContent (P : BoxProfile) : Prop where
  across_zero : P.across 0 = -(191 / 128)
  across_top : P.across (1 / 4) = -1 ∧ P.across (5 / 8) = 0 ∧ P.across (7 / 8) = 1
  across_one : P.across 1 = 191 / 128
  height_eightNinths : P.height (8 / 9) = 49 / 64

end BoxProfile

/-- There are boxes with room for the content of a vertex, with a given bottom and given
sides across the sheets. -/
theorem exists_boxProfile_isContent {y₀ δ : ℝ} (hy₀ : y₀ ∈ Ioo (-(1 / 2) : ℝ) (1 / 4))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 4)) :
    ∃ P : BoxProfile, P.IsContent ∧ P.height 0 = y₀ ∧ P.depth 0 = -δ ∧ P.depth 1 = δ := by
  obtain ⟨a, ha, ha', ham, hal⟩ := exists_bounded_interpolation
    (lo := -(3 / 2)) (hi := 3 / 2) (by norm_num)
    [((0 : ℝ), -(191 / 128 : ℝ)), (1 / 4, -1), (5 / 8, 0), (7 / 8, 1), (1, 191 / 128)]
    (by norm_num) (by norm_num)
  obtain ⟨b, hb, hb', hbm, hbl⟩ := exists_bounded_interpolation
    (lo := -(1 / 2)) (hi := 5 / 4) (by norm_num)
    [(0, y₀), (1 / 3, 1 / 4), (2 / 3, 3 / 4), (8 / 9, 49 / 64), (1, 19 / 16)]
    (by norm_num; repeat' constructor
        all_goals linarith [hy₀.1, hy₀.2])
    (by simp only [one_div, List.mem_cons, List.not_mem_nil, or_false, mem_Ioo, forall_eq_or_imp,
      forall_eq]; norm_num; repeat' constructor
        all_goals linarith [hy₀.1, hy₀.2])
  obtain ⟨c, hc, hc', hcm, hcl⟩ := exists_bounded_interpolation
    (lo := -(1 / 4)) (hi := 1 / 4) (by norm_num) [(0, -δ), (1 / 2, 0), (1, δ)]
    (by norm_num; linarith [hδ.1])
    (by simp only [one_div, List.mem_cons, List.not_mem_nil, or_false, mem_Ioo, forall_eq_or_imp,
      neg_lt_neg_iff, Left.neg_neg_iff, inv_pos, Nat.ofNat_pos, and_self, forall_eq,
      true_and]; norm_num; repeat' constructor
        all_goals linarith [hδ.1, hδ.2])
  exact ⟨⟨a, b, c, ha, hb, hc, ha', hb', hc', ham, hbm, hcm, hbl (1 / 3, 1 / 4) (by simp),
    hbl (2 / 3, 3 / 4) (by simp), hbl (1, 19 / 16) (by simp), hcl (1 / 2, 0) (by simp)⟩,
    ⟨hal (0, -(191 / 128)) (by simp), ⟨hal (1 / 4, -1) (by simp), hal (5 / 8, 0) (by simp),
      hal (7 / 8, 1) (by simp)⟩, hal (1, 191 / 128) (by simp),
      hbl (8 / 9, 49 / 64) (by simp)⟩,
    hbl (0, y₀) (by simp), hcl (0, -δ) (by simp), hcl (1, δ) (by simp)⟩

section Box

variable {D : Type w} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ) {C : Type u} [Category.{v} C]
  {P : BoxProfile}

/-- In the middle plane near the top a box is a product in the chart of its vertex. -/
theorem BoxProfile.vertexBox_middle (P : BoxProfile) (v : V) {y h : ℝ} (hh : 8 / 9 ≤ h) :
    P.vertexBox G v (1 / 2, y, h) = G.vertexMap v (P.across y, P.height h, 0) ∧
      fderiv ℝ (P.vertexBox G v) (1 / 2, y, h) (1, 0, 0) =
        deriv P.depth (1 / 2) •
          fderiv ℝ (G.vertexMap v) (P.across y, P.height h, 0) (0, 0, 1) := by
  refine ⟨congrArg (G.vertexMap v) (P.coords_top hh), ?_⟩
  rw [BoxProfile.vertexBox, fderiv_comp _
    (((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (vertexCoreDom_subset (P.coords_mem _)))).differentiableAt (by simp))
    (P.contDiff_coords.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
    P.fderiv_coords_middle, P.coords_top hh,
    show ((0, 0, deriv P.depth (1 / 2)) : ℝ × ℝ × ℝ) =
      deriv P.depth (1 / 2) • (0, 0, 1) by simp, map_smul]

/-- The box carries a curve of the middle plane near the top to the curve of the chart. -/
theorem BoxProfile.map_middleCurve (P : BoxProfile) (v : V) {a b : ℝ} (ha : 8 / 9 < a)
    (hab : a < b) {x x' : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hx' : ContDiff ℝ ∞ x')
    (heq : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ᶠ r in 𝓝 s, P.across (x' r) = x (levelChange P.height a b r)) (top : Bool) (X : C) :
    (curveFigure (fun s => ((1 / 2 : ℝ), x' s, levelLine a b s)) (fun _ => (1, 0, 0))
        (outward top) X).map (P.vertexBox G v) =
      curveFigure (fun s => G.vertexMap v (x s, levelLine (P.height a) (P.height b) s, 0))
        (fun s => fderiv ℝ (G.vertexMap v)
          (x s, levelLine (P.height a) (P.height b) s, 0) (0, 0, 1)) (outward top) X := by
  have hbox : Differentiable ℝ (P.vertexBox G v) :=
    (contDiffOn_univ.1 (P.isPositiveMap_vertexBox G v).contDiffOn).differentiable (by simp)
  have hline : ∀ c d : ℝ, ContDiff ℝ ∞ (levelLine c d) := fun c d =>
    contDiff_const.add (contDiff_const.mul contDiff_id)
  set τ := levelChange P.height a b
  have hτ : ContDiff ℝ ∞ τ := contDiff_levelChange P.contDiff_height
  rw [curveFigure, curveFigureOn_map hbox
    ((contDiff_const.prodMk (hx'.prodMk (hline a b))).differentiable (by simp))]
  refine curveFigureOn_eq_of_change (image_levelChange P.contDiff_height P.deriv_height_pos hab)
    X fun s hs => ?_
  have hlev : 8 / 9 < levelLine a b s := by
    simp only [levelLine]
    nlinarith [hs.1]
  have hnear : ∀ᶠ r in 𝓝 s, P.across (x' r) = x (τ r) ∧ 8 / 9 < levelLine a b r :=
    (heq s hs).and ((hline a b).continuous.continuousAt.eventually (Ioi_mem_nhds hlev))
  have hpt : ∀ r, P.across (x' r) = x (τ r) ∧ 8 / 9 < levelLine a b r →
      P.coords (1 / 2, x' r, levelLine a b r) =
        (x (τ r), levelLine (P.height a) (P.height b) (τ r), 0) := fun r hr => by
    rw [P.coords_top hr.2.le, hr.1, levelLine_levelChange P.deriv_height_pos hab]
  have hs' := hpt s hnear.self_of_nhds
  refine ⟨congrArg (G.vertexMap v) hs', ⟨deriv τ s, ?_, ?_⟩,
    deriv P.depth (1 / 2), P.deriv_depth_pos _, ?_⟩
  · have := deriv_levelChange_pos P.contDiff_height P.deriv_height_pos hab s
    cases top <;> simpa [outward] using this
  · refine (Filter.EventuallyEq.deriv_eq (f := (fun r => G.vertexMap v
      (x r, levelLine (P.height a) (P.height b) r, 0)) ∘ τ)
      (hnear.mono fun r hr => congrArg (G.vertexMap v) (hpt r hr))).trans ?_
    refine (HasDerivAt.scomp s (DifferentiableAt.hasDerivAt ?_)
      (hτ.differentiable (by simp) s).hasDerivAt).deriv
    refine (((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (vertexCoreDom_subset (hs' ▸ P.coords_mem _)))).differentiableAt (by simp)).comp (τ s)
      ((hx.prodMk ((hline _ _).prodMk contDiff_const)).differentiable (by simp) _)
  · simp only [(P.vertexBox_middle G v hlev.le).2, (hnear.self_of_nhds).1,
      ← levelLine_levelChange P.deriv_height_pos hab]
    rfl

/-- The box carries a rectangle of the middle plane near the top to a square that is the same
coupon as the rectangle of the chart. -/
theorem BoxProfile.isSameCoupon_middleSquare (P : BoxProfile) (v : V) {a b : ℝ} (ha : 8 / 9 ≤ a)
    (hab : a < b) {r r' : ℝ → ℝ} (heq : ∀ s ∈ Icc (0 : ℝ) 1, P.across (r' s) = r s) :
    IsSameCoupon
      (unitSquare.domRestrict fun q =>
        G.vertexMap v (r q.1, levelLine (P.height a) (P.height b) q.2, 0))
      (P.vertexBox G v ∘ unitSquare.domRestrict fun q =>
        ((1 / 2 : ℝ), r' q.1, levelLine a b q.2)) := by
  have hlev := isSameCoupon_levelChange P.contDiff_height P.deriv_height_pos hab
    fun x y => G.vertexMap v (r x, y, 0)
  refine ⟨hlev.choose, fun q => ?_, hlev.choose_spec.2⟩
  refine Eq.trans ?_ (hlev.choose_spec.1 q)
  change P.vertexBox G v (1 / 2, r' q.1.1, levelLine a b q.1.2) = _
  rw [(P.vertexBox_middle G v (h := levelLine a b q.1.2)
      (by simp only [levelLine]; nlinarith [q.2.2.1])).1, heq _ q.2.1]
  rfl

variable [MonoidalCategory C] [RightRigidCategory C]
  {W : Fin 3 → FreeMonoidalCategory (C × Bool)} (Fd : FusedData W) {t : Fin 3 → C × Bool}

namespace FusedData

/-- The figure in space of data in the chart of a vertex. The top lines end at the height
`19/16`. -/
def chartFigure (v : V) (t : Fin 3 → C × Bool) (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) : Figure C :=
  (⨆ a, curveFigure
      (fun s => G.vertexMap v (Fd.lane a s, levelLine (Fd.level 1) (Fd.level 2) s, 0))
      (fun s => fderiv ℝ (G.vertexMap v)
        (Fd.lane a s, levelLine (Fd.level 1) (Fd.level 2) s, 0) (0, 0, 1))
      (outward (rowEnd (W a.1) a.2).2) (rowEnd (W a.1) a.2).1) ⊔
    (⨆ i, curveFigure
      (fun s => G.vertexMap v (Fd.topLine i s, levelLine (Fd.level 3) (19 / 16) s, 0))
      (fun s => fderiv ℝ (G.vertexMap v)
        (Fd.topLine i s, levelLine (Fd.level 3) (19 / 16) s, 0) (0, 0, 1))
      (outward (t i).2) (t i).1) ⊔
    (∅, insert (unitSquare.domRestrict fun q =>
        G.vertexMap v (Fd.root q.1, levelLine (Fd.level 0) (Fd.level 1) q.2, 0),
        Arrow.mk ((rowIso (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).hom ≫ φ ≫
          (rowIso (bottomRow W)).inv))
      (range fun i => (unitSquare.domRestrict fun q =>
        G.vertexMap v (Fd.coupon i q.1, levelLine (Fd.level 2) (Fd.level 3) q.2, 0),
        Arrow.mk ((rowIso (W i)).hom ≫ f i ≫ (rowIso (FreeMonoidalCategory.of (t i))).inv))))

/-- The conditions that make data a drawing in the chart of a vertex: levels in order above
`49/64` and below `19/16`, the rectangles beside each other, the lines ordered, ending on their
rectangles and on the three legs of the vertex. -/
structure IsChartGood : Prop where
  level_strictMono : StrictMono Fd.level
  level_mem : ∀ i, Fd.level i ∈ Ioo (49 / 64 : ℝ) (19 / 16)
  contDiff_root : ContDiff ℝ ∞ Fd.root
  contDiff_coupon : ∀ i, ContDiff ℝ ∞ (Fd.coupon i)
  contDiff_lane : ∀ a, ContDiff ℝ ∞ (Fd.lane a)
  contDiff_topLine : ∀ i, ContDiff ℝ ∞ (Fd.topLine i)
  deriv_root_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv Fd.root x
  deriv_coupon_pos : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (Fd.coupon i) x
  root_mem : -(191 / 128) < Fd.root 0 ∧ Fd.root 1 < 191 / 128
  coupon_mem : ∀ i, -(191 / 128) < Fd.coupon i 0 ∧ Fd.coupon i 1 < 191 / 128
  coupon_lt : ∀ i j, i < j → Fd.coupon i 1 < Fd.coupon j 0
  lane_mem : ∀ a, ∀ s ∈ Icc (0 : ℝ) 1, Fd.lane a s ∈ Ioo (-(191 / 128) : ℝ) (191 / 128)
  lane_lt : ∀ a b, laneLt a b → ∀ s ∈ Icc (0 : ℝ) 1, Fd.lane a s < Fd.lane b s
  lane_zero : ∀ a, Fd.lane a 0 ∈ Ioo (Fd.root 0) (Fd.root 1)
  lane_one : ∀ a, Fd.lane a 1 ∈ Ioo (Fd.coupon a.1 0) (Fd.coupon a.1 1)
  topLine_mem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, Fd.topLine i s ∈ Ioo (-(191 / 128) : ℝ) (191 / 128)
  topLine_lt : ∀ i j, i < j → ∀ s ∈ Icc (0 : ℝ) 1, Fd.topLine i s < Fd.topLine j s
  topLine_zero : ∀ i, Fd.topLine i 0 ∈ Ioo (Fd.coupon i 0) (Fd.coupon i 1)
  topLine_one : ∀ i, ∀ᶠ s in 𝓝[Icc 0 1] 1, Fd.topLine i s = ![-1, 0, 1] i

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A function increasing on the unit interval between the sides keeps between them. -/
theorem mem_sides {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv r x)
    (h0 : -(191 / 128) < r 0) (h1 : r 1 < 191 / 128) :
    ∀ x ∈ Icc (0 : ℝ) 1, r x ∈ Ioo (-(191 / 128) : ℝ) (191 / 128) := by
  intro x hx
  have hm := (strictMonoOn_of_deriv_pos_Icc hr hr').monotoneOn
  exact ⟨h0.trans_le (hm (left_mem_Icc.2 zero_le_one) hx hx.1),
    (hm hx (right_mem_Icc.2 zero_le_one) hx.2).trans_lt h1⟩

/-- The data in the coordinates of the cube, for inverses `g` of the position along the row and
`k` of the height `h`. -/
def pullback (h g k : ℝ → ℝ) : FusedData W where
  level i := k (Fd.level i)
  root := g ∘ Fd.root
  coupon i := g ∘ Fd.coupon i
  lane a := g ∘ Fd.lane a ∘ levelChange h (k (Fd.level 1)) (k (Fd.level 2))
  topLine i := g ∘ Fd.topLine i ∘ levelChange h (k (Fd.level 3)) 1

variable {Fd}

omit [Finite D] [DecidableEq D] [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- Data that are a drawing in the chart are one in the coordinates of the cube. -/
theorem IsChartGood.exists_pullback (h : Fd.IsChartGood) (hP : P.IsContent) :
    ∃ g k : ℝ → ℝ,
      (∀ y ∈ Ioo (-(191 / 128) : ℝ) (191 / 128), P.across (g y) = y) ∧
      (∀ i, k (Fd.level i) ∈ Ioo (8 / 9 : ℝ) 1 ∧ P.height (k (Fd.level i)) = Fd.level i) ∧
      (Fd.pullback P.height g k).IsGood := by
  obtain ⟨g, hg, hgl, hgv⟩ :=
    exists_inverse_extension P.contDiff_across P.deriv_across_pos (zero_lt_one (α := ℝ))
  rw [hP.across_zero, hP.across_one] at hgv
  obtain ⟨k, -, hkl, hkv⟩ := exists_inverse_extension P.contDiff_height P.deriv_height_pos
    (show (8 / 9 : ℝ) < 1 by norm_num)
  rw [hP.height_eightNinths, P.height_one] at hkv
  have hhm := strictMono_of_deriv_pos P.deriv_height_pos
  have hgm : StrictMonoOn g (Ioo (-(191 / 128)) (191 / 128)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hg.continuous.continuousOn fun y hy =>
      (hgv y (interior_subset hy)).2.2
  set l := fun i => k (Fd.level i) with hl
  have hlm : ∀ i, l i ∈ Ioo (8 / 9 : ℝ) 1 := fun i => (hkv _ (h.level_mem i)).2.1
  have hlh : ∀ i, P.height (l i) = Fd.level i := fun i => (hkv _ (h.level_mem i)).1
  have hll : StrictMono l := fun i j hij => hhm.lt_iff_lt.1 (by
    rw [hlh, hlh]; exact h.level_strictMono hij)
  set τ := levelChange P.height (l 1) (l 2) with hτ
  set τ' := levelChange P.height (l 3) 1 with hτ'
  have hτs : ContDiff ℝ ∞ τ := contDiff_levelChange P.contDiff_height
  have hτs' : ContDiff ℝ ∞ τ' := contDiff_levelChange P.contDiff_height
  have hl12 : l 1 < l 2 := hll (by decide)
  have hτI : MapsTo τ (Icc 0 1) (Icc 0 1) := fun s hs =>
    (image_levelChange P.contDiff_height P.deriv_height_pos hl12).subset (mem_image_of_mem τ hs)
  have hτI' : MapsTo τ' (Icc 0 1) (Icc 0 1) := fun s hs =>
    (image_levelChange P.contDiff_height P.deriv_height_pos (hlm 3).2).subset
      (mem_image_of_mem τ' hs)
  have hτ0 : τ 0 = 0 := levelChange_zero
  have hτ1 : τ 1 = 1 := levelChange_one P.deriv_height_pos hl12
  have hτ0' : τ' 0 = 0 := levelChange_zero
  have hτ1' : τ' 1 = 1 := levelChange_one P.deriv_height_pos (hlm 3).2
  have hder : ∀ {r : ℝ → ℝ}, ContDiff ℝ ∞ r → (∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv r x) →
      -(191 / 128) < r 0 → r 1 < 191 / 128 →
        ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv (g ∘ r) x := by
    intro r hr hr' h0 h1 x hx
    rw [((hg.differentiable (by simp) _).hasDerivAt.comp x
      (hr.differentiable (by simp) x).hasDerivAt).deriv]
    exact mul_pos (hgv _ (mem_sides hr hr' h0 h1 x hx)).2.2 (hr' x hx)
  have hroot := mem_sides h.contDiff_root h.deriv_root_pos h.root_mem.1 h.root_mem.2
  have hcoup := fun i => mem_sides (h.contDiff_coupon i) (h.deriv_coupon_pos i) (h.coupon_mem i).1
    (h.coupon_mem i).2
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have htop : ∀ i, g (![-1, 0, 1] i) = topPlace i := fun i => by
    obtain ⟨ha, hb, hc⟩ := hP.across_top
    fin_cases i <;> simp only [topPlace]
    exacts [ha ▸ hgl _ (by norm_num), hb ▸ hgl _ (by norm_num), hc ▸ hgl _ (by norm_num)]
  refine ⟨g, k, fun y hy => (hgv y hy).1, fun i => ⟨hlm i, hlh i⟩,
    { level_strictMono := hll
      level_mem := fun i => ⟨lt_trans (by norm_num) (hlm i).1, (hlm i).2⟩
      contDiff_root := hg.comp h.contDiff_root
      contDiff_coupon := fun i => hg.comp (h.contDiff_coupon i)
      contDiff_lane := fun a => hg.comp ((h.contDiff_lane a).comp hτs)
      contDiff_topLine := fun i => hg.comp ((h.contDiff_topLine i).comp hτs')
      deriv_root_pos := hder h.contDiff_root h.deriv_root_pos h.root_mem.1 h.root_mem.2
      deriv_coupon_pos := fun i => hder (h.contDiff_coupon i) (h.deriv_coupon_pos i)
        (h.coupon_mem i).1 (h.coupon_mem i).2
      root_mem := ⟨(hgv _ (hroot 0 e0)).2.1.1, (hgv _ (hroot 1 e1)).2.1.2⟩
      coupon_mem := fun i => ⟨(hgv _ (hcoup i 0 e0)).2.1.1, (hgv _ (hcoup i 1 e1)).2.1.2⟩
      coupon_lt := fun i j hij => hgm (hcoup i 1 e1) (hcoup j 0 e0) (h.coupon_lt i j hij)
      lane_mem := fun a s hs => (hgv _ (h.lane_mem a _ (hτI hs))).2.1
      lane_lt := fun a b hab s hs => hgm (h.lane_mem a _ (hτI hs)) (h.lane_mem b _ (hτI hs))
        (h.lane_lt a b hab _ (hτI hs))
      lane_zero := fun a => by
        change g (Fd.lane a (τ 0)) ∈ Ioo _ _
        rw [hτ0]
        exact ⟨hgm (hroot 0 e0) (h.lane_mem a 0 e0) (h.lane_zero a).1,
          hgm (h.lane_mem a 0 e0) (hroot 1 e1) (h.lane_zero a).2⟩
      lane_one := fun a => by
        change g (Fd.lane a (τ 1)) ∈ Ioo _ _
        rw [hτ1]
        exact ⟨hgm (hcoup a.1 0 e0) (h.lane_mem a 1 e1) (h.lane_one a).1,
          hgm (h.lane_mem a 1 e1) (hcoup a.1 1 e1) (h.lane_one a).2⟩
      topLine_mem := fun i s hs => (hgv _ (h.topLine_mem i _ (hτI' hs))).2.1
      topLine_lt := fun i j hij s hs => hgm (h.topLine_mem i _ (hτI' hs))
        (h.topLine_mem j _ (hτI' hs)) (h.topLine_lt i j hij _ (hτI' hs))
      topLine_zero := fun i => by
        change g (Fd.topLine i (τ' 0)) ∈ Ioo _ _
        rw [hτ0']
        exact ⟨hgm (hcoup i 0 e0) (h.topLine_mem i 0 e0) (h.topLine_zero i).1,
          hgm (h.topLine_mem i 0 e0) (hcoup i 1 e1) (h.topLine_zero i).2⟩
      topLine_one := fun i => by
        have ht : Tendsto τ' (𝓝[Icc 0 1] 1) (𝓝[Icc 0 1] 1) := by
          simpa only [hτ1'] using (hτs'.continuous.continuousWithinAt
            (s := Icc (0 : ℝ) 1) (x := 1)).tendsto_nhdsWithin hτI'
        filter_upwards [ht.eventually (h.topLine_one i)] with s hs
        change g (Fd.topLine i (τ' s)) = topPlace i
        rw [hs, htop] }⟩

/-- The box carries the figure in the coordinates of the cube to the figure in the chart, up to
the parameters of the squares. -/
theorem IsChartGood.image_figure_pullback (h : Fd.IsChartGood) (v : V) {g k : ℝ → ℝ}
    (hgv : ∀ y ∈ Ioo (-(191 / 128) : ℝ) (191 / 128), P.across (g y) = y)
    (hk : ∀ i, k (Fd.level i) ∈ Ioo (8 / 9 : ℝ) 1 ∧ P.height (k (Fd.level i)) = Fd.level i)
    (hgood : (Fd.pullback P.height g k).IsGood) (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
        (((Fd.pullback P.height g k).figure t φ f).map (P.vertexBox G v)) =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Fd.chartFigure G v t φ f) := by
  set l := fun i => k (Fd.level i) with hl
  have hlm : ∀ i, l i ∈ Ioo (8 / 9 : ℝ) 1 := fun i => (hk i).1
  have hlh : ∀ i, P.height (l i) = Fd.level i := fun i => (hk i).2
  have hll : StrictMono l := hgood.level_strictMono
  set τ := levelChange P.height (l 1) (l 2) with hτ
  set τ' := levelChange P.height (l 3) 1 with hτ'
  have hτs : ContDiff ℝ ∞ τ := contDiff_levelChange P.contDiff_height
  have hτs' : ContDiff ℝ ∞ τ' := contDiff_levelChange P.contDiff_height
  have hl12 : l 1 < l 2 := hll (by decide)
  have hτI : MapsTo τ (Icc 0 1) (Icc 0 1) := fun s hs =>
    (image_levelChange P.contDiff_height P.deriv_height_pos hl12).subset (mem_image_of_mem τ hs)
  have hτI' : MapsTo τ' (Icc 0 1) (Icc 0 1) := fun s hs =>
    (image_levelChange P.contDiff_height P.deriv_height_pos (hlm 3).2).subset
      (mem_image_of_mem τ' hs)
  have hroot := mem_sides h.contDiff_root h.deriv_root_pos h.root_mem.1 h.root_mem.2
  have hcoup := fun i => mem_sides (h.contDiff_coupon i) (h.deriv_coupon_pos i) (h.coupon_mem i).1
    (h.coupon_mem i).2
  have hnear : ∀ {x σ : ℝ → ℝ}, ContDiff ℝ ∞ x → ContDiff ℝ ∞ σ → MapsTo σ (Icc 0 1) (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, x s ∈ Ioo (-(191 / 128) : ℝ) (191 / 128)) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ r in 𝓝 s, P.across ((g ∘ x ∘ σ) r) = x (σ r) :=
    fun hx hσ hσI hxm s hs => ((hx.continuous.comp hσ.continuous).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (hxm _ (hσI hs)))).mono fun r hr => hgv _ hr
  have hlane : ∀ (a : LaneIndex W) (top : Bool) (X : C),
      (curveFigure (fun s => ((1 / 2 : ℝ), g (Fd.lane a (τ s)), levelLine (l 1) (l 2) s))
          (fun _ => (1, 0, 0)) (outward top) X).map (P.vertexBox G v) =
        curveFigure (fun s => G.vertexMap v
            (Fd.lane a s, levelLine (Fd.level 1) (Fd.level 2) s, 0))
          (fun s => fderiv ℝ (G.vertexMap v)
            (Fd.lane a s, levelLine (Fd.level 1) (Fd.level 2) s, 0) (0, 0, 1))
          (outward top) X := fun a top X => by
    simp only [← hlh]
    exact P.map_middleCurve G v (hlm 1).1 hl12 (h.contDiff_lane a)
      (hgood.contDiff_lane a) (hnear (h.contDiff_lane a) hτs hτI (h.lane_mem a)) top X
  have hline : ∀ (i : Fin 3) (top : Bool) (X : C),
      (curveFigure (fun s => ((1 / 2 : ℝ), g (Fd.topLine i (τ' s)), levelLine (l 3) 1 s))
          (fun _ => (1, 0, 0)) (outward top) X).map (P.vertexBox G v) =
        curveFigure (fun s => G.vertexMap v
            (Fd.topLine i s, levelLine (Fd.level 3) (19 / 16) s, 0))
          (fun s => fderiv ℝ (G.vertexMap v)
            (Fd.topLine i s, levelLine (Fd.level 3) (19 / 16) s, 0) (0, 0, 1))
          (outward top) X := fun i top X => by
    rw [← hlh 3, ← P.height_one]
    exact P.map_middleCurve G v (hlm 3).1 (hlm 3).2 (h.contDiff_topLine i)
      (hgood.contDiff_topLine i) (hnear (h.contDiff_topLine i) hτs' hτI' (h.topLine_mem i)) top X
  have hsame : ∀ {r : ℝ → ℝ} (i j : Fin 4), i < j →
      (∀ s ∈ Icc (0 : ℝ) 1, r s ∈ Ioo (-(191 / 128) : ℝ) (191 / 128)) →
      IsSameCoupon
        (unitSquare.domRestrict fun q =>
          G.vertexMap v (r q.1, levelLine (Fd.level i) (Fd.level j) q.2, 0))
        (P.vertexBox G v ∘ unitSquare.domRestrict fun q =>
          ((1 / 2 : ℝ), g (r q.1), levelLine (l i) (l j) q.2)) := fun {r} i j hij hr => by
    rw [← hlh i, ← hlh j]
    exact P.isSameCoupon_middleSquare G v (hlm i).1.le (hll hij) (r' := g ∘ r)
      fun s hs => hgv _ (hr s hs)
  simp only [hl, hτ, hτ'] at hlane hline hsame
  simp only [FusedData.figure, FusedData.laneCurve, FusedData.topCurve, pullback,
    Function.comp_apply,
    Figure.map_sup, Figure.map_iSup, hlane, hline]
  refine image_eq_of_sameCoupon id (by simp [chartFigure, Figure.map]) ?_ ?_
  all_goals simp only [chartFigure, Prod.snd_sup, Prod.snd_iSup, curveFigure, curveFigureOn_snd,
    Figure.map, sup_eq_union, iSup_eq_iUnion, iUnion_empty, empty_union, image_insert_eq,
    forall_mem_insert, forall_mem_image, forall_mem_range, exists_mem_insert, exists_mem_image,
    exists_range_iff]
  · exact ⟨Or.inl ⟨trivial, (hsame 0 1 (by decide) hroot).symm⟩,
      fun i => Or.inr ⟨i, rfl, (hsame 2 3 (by decide) (hcoup i)).symm⟩⟩
  · exact ⟨Or.inl ⟨trivial, hsame 0 1 (by decide) hroot⟩,
      fun i => Or.inr ⟨i, rfl, hsame 2 3 (by decide) (hcoup i)⟩⟩


variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The content of the box of a vertex.** Data that are a drawing in the chart are, up to the
parameters of the squares, the image in the box of a diagram with the value of the composite. -/
theorem IsChartGood.exists_diagram_chartFigure (hθ : TensorCat.IsRibbon θ) (h : Fd.IsChartGood)
    (hP : P.IsContent) (v : V) (φ : 𝟙_ C ⟶ obj (bottomRow W))
    (f : ∀ i, obj (W i) ⟶ obj (FreeMonoidalCategory.of (t i))) :
    ∃ Λ : Diagram (boundary (C := C) FreeMonoidalCategory.unit) (boundary (topRow t)),
      Λ.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
          (rowEval FreeMonoidalCategory.unit).hom ≫
            RibbonDiagramB.eval θ (fusedExpr W t φ f) ≫ (rowEval (topRow t)).inv ∧
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Λ.figure.map (P.vertexBox G v)) =
          Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Fd.chartFigure G v t φ f) := by
  obtain ⟨g, k, hgv, hk, hgood⟩ := h.exists_pullback hP
  obtain ⟨Λ, hfig, hval⟩ := hgood.exists_diagram_figure hθ φ f
  exact ⟨Λ, hval, hfig ▸ h.image_figure_pullback G v hgv hk hgood φ f⟩

end FusedData

end Box

end LatticeConjectures.Skein
