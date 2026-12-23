/-
The value of a round coupon with a fan of legs.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.DiscCoupon
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Closed.CouponLevel

/-!
# The value of a round coupon

The part of the picture of a standard form in a column over a foot consists of a round coupon, legs
that leave it radially and then run vertically upwards, and legs that run down in the same way.  Its
value is the colour of the coupon.

## Main definitions

* `FurtherNotions.KirbyStack.Column.figure`: this part of the picture.

## Main results

* `FurtherNotions.KirbyStack.Column.exists_diagram`: its value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open FurtherNotions.RelativeHandlebody (spread ofUnitInterval)
open ShortProofs.SurgeryHQFT (straightFigure pts_eq_range_rowEnd exists_straightCoupon)
open Real (sin cos)
open scoped ContDiff Topology Real

universe v u

noncomputable section

namespace FurtherNotions.KirbyStack.Column

variable (K : Column)

/-- The height over the foot of the points at the height `t` of the slab. -/
def elevation (t : ℝ) : ℝ :=
  K.size * t - K.reach false

/-- The leg on the side `top` of the foot which ends over the point `y` of the unit interval. -/
def leg (top : Bool) (y t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, toUnitInterval (K.place + (ofUnitInterval y - K.place) *
    spread (outward top * K.elevation t)), t)

/-- The heights at which this leg runs outside the foot. -/
def legTimes (top : Bool) (y : ℝ) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ 0 < outward top * K.elevation t ∧ 1 / 64 ≤
    ((ofUnitInterval y - K.place) * spread (outward top * K.elevation t)) ^ 2 + K.elevation t ^ 2}

/-- The square of the coupon. -/
def disc (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, toUnitInterval (K.place + sin (angle q.1) / 8),
    (K.reach false + (2 * q.2 - 1) * (cos (angle q.1) / 8)) / K.size)

variable {C : Type u} [Category.{v} C]

/-- **The picture of a foot** with legs to the points of the boundaries `A` and `B`. -/
def figure (A B : Boundary C) (a : Arrow C) : Figure C :=
  (⨆ top : Bool, ⨆ j, curveFigureOn
      (K.legTimes top ((if top then B else A).pointList.get j).1.2)
      (K.leg top ((if top then B else A).pointList.get j).1.2)
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (outward ((if top then B else A).pointList.get j).2.2.2)
      ((if top then B else A).pointList.get j).2.2.1) ⊔
    (∅, {(unitSquare.domRestrict K.disc, a)})

variable {K} {X Y : FreeMonoidalCategory (C × Bool)} {y : Leg X Y → ℝ} {l r u v : ℝ}

omit [Category.{v} C] in
/-- The distance from the foot at which a leg leaves it. -/
theorem start_le_iff (p : Leg X Y) {d : ℝ} : K.start y 0 p ≤ d ↔
    0 < d ∧ 1 / 64 ≤ (K.offset y p * spread d) ^ 2 + d ^ 2 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨h1, h2⟩ := K.start_mem (y := y) h0 p
  rcases lt_or_ge (1 / 4) d with h | h
  · exact ⟨fun _ => ⟨by linarith, by nlinarith [sq_nonneg (K.offset y p * spread d)]⟩,
      fun _ => by linarith⟩
  have hb : cos (Real.arctan (8 * K.offset y p / 3)) ^ 2 *
      (1 + (8 * K.offset y p / 3) ^ 2) = 1 := by
    rw [Real.cos_sq_arctan, one_div_mul_cancel]
    positivity
  have hc := Real.cos_arctan_pos (8 * K.offset y p / 3)
  rw [RelativeHandlebody.spread_of_le h, start]
  set b := cos (Real.arctan (8 * K.offset y p / 3))
  have e : (K.offset y p * (8 * d / 3)) ^ 2 + d ^ 2 = (1 + (8 * K.offset y p / 3) ^ 2) * d ^ 2 := by
    ring
  have hpos : 0 < 1 + (8 * K.offset y p / 3) ^ 2 := by positivity
  rw [e]
  constructor
  · intro h3
    have h4 : b / 8 ≤ d := by linarith
    have h5 : (b / 8) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    exact ⟨by linarith [div_pos hc (by norm_num : (0 : ℝ) < 8)],
      le_of_eq_of_le (by linear_combination (-1 / 64) * hb) (mul_le_mul_of_nonneg_left h5 hpos.le)⟩
  · rintro ⟨h3, h4⟩
    have h5 : (b / 8) ^ 2 ≤ d ^ 2 := by
      have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg b)
      have h7 : b ^ 2 * ((1 + (8 * K.offset y p / 3) ^ 2) * d ^ 2) = d ^ 2 := by
        linear_combination d ^ 2 * hb
      linarith
    linarith [(le_abs_self _).trans (abs_le_of_sq_le_sq h5 h3.le)]

omit [Category.{v} C] in
/-- A leg of the drawing with round bases runs over these heights. -/
theorem Icc_eq_legTimes (p : Leg X Y) :
    Icc ((K.stage y l r 0 v).height p 0) ((K.stage y l r 0 v).height p 1) =
      K.legTimes (side p) (y p) := by
  have hs := K.size_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨h1, h2⟩ := K.start_mem (y := y) h0 p
  ext t
  have key : t ∈ K.legTimes (side p) (y p) ↔
      t ∈ Icc (0 : ℝ) 1 ∧ K.start y 0 p ≤ outward (side p) * K.elevation t := by
    rw [start_le_iff, mul_pow (outward _), sq (outward _), outward_mul_self, one_mul]
    rfl
  rw [key]
  show (_ + _ * K.dist y 0 p 0) / K.size ≤ t ∧ t ≤ (_ + _ * K.dist y 0 p 1) / K.size ↔ _
  rw [div_le_iff₀ hs, le_div_iff₀ hs, elevation]
  have h3 := K.lt_reach false
  have h4 := K.lt_reach true
  rcases p with j | j
  · simp only [dist, side, Sum.isRight_inl, outward, Bool.false_eq_true, if_false, sub_zero,
      sub_self, mem_Icc]
    constructor
    · rintro ⟨h5, h6⟩
      have h7 : 0 ≤ t := by nlinarith
      refine ⟨⟨h7, ?_⟩, by linarith⟩
      by_contra h8
      nlinarith [show K.reach false < K.size by rw [size]; linarith]
    · rintro ⟨⟨h5, h6⟩, h7⟩
      constructor <;> nlinarith
  · simp only [dist, side, Sum.isRight_inr, outward, if_true, mem_Icc]
    constructor
    · rintro ⟨h5, h6⟩
      have h7 : t * K.size ≤ 1 * K.size := by rw [size] at *; linarith
      refine ⟨⟨?_, le_of_mul_le_mul_right h7 hs⟩, by linarith⟩
      by_contra h8
      nlinarith
    · rintro ⟨⟨h5, h6⟩, h7⟩
      constructor
      · linarith
      · have := mul_le_mul_of_nonneg_right h6 hs.le
        rw [size] at *
        linarith

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A B : Boundary C}

/-- **The value of a round coupon with a fan of legs** is its colour. -/
theorem exists_diagram (K : Column) (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) (hl : 0 < l) (hlr : l < r) (hr : r < 1)
    (hAB : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
      a.1.2 ∈ Ioo l r ∧ |ofUnitInterval a.1.2 - K.place| < 3 / 8) (f : A.evalObj ⟶ B.evalObj) :
    ∃ D : Diagram A B, D.presentedVal hθ hA hB = f ∧ D.figure = K.figure A B (Arrow.mk f) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set X := listRow A.colWord with hX
  set Y := listRow B.colWord with hY
  set eA : Fin (ends X).length ≃ Fin A.pointList.length :=
    finCongr (LatticeConjectures.Skein.length_ends_listRow_colWord A) with heA
  set eB : Fin (ends Y).length ≃ Fin B.pointList.length :=
    finCongr (LatticeConjectures.Skein.length_ends_listRow_colWord B) with heB
  set g : obj X ⟶ obj Y := (rowEval X).inv ≫
    eqToHom (congrArg tensorList
      (LatticeConjectures.Skein.map_ptObj_pointList_boundary_colWord A)).symm ≫ f ≫
    eqToHom (congrArg tensorList
      (LatticeConjectures.Skein.map_ptObj_pointList_boundary_colWord B)) ≫ (rowEval Y).hom with hg
  have harr : Arrow.mk ((rowIso X).hom ≫ g ≫ (rowIso Y).inv) = Arrow.mk f :=
    LatticeConjectures.Skein.arrow_mk_rowIso_conj _ _ f
  set y : Leg X Y → ℝ := Sum.elim (fun j => (A.pointList.get (eA j)).1.2)
    fun j => (B.pointList.get (eB j)).1.2 with hy
  have hends : K.IsEnds y l r :=
    { mem := by
        rintro (j | j)
        · exact (hAB false _ (A.get_pointList_mem _)).1
        · exact (hAB true _ (B.get_pointList_mem _)).1
      offset_lt := by
        rintro (j | j)
        · exact (hAB false _ (A.get_pointList_mem _)).2
        · exact (hAB true _ (B.get_pointList_mem _)).2
      strictMono_inl := fun i j hij => hA.get_pointList_lt (show eA i < eA j from hij)
      strictMono_inr := fun i j hij => hB.get_pointList_lt (show eB i < eB j from hij)
      left_pos := hl
      lt := hlr
      right_lt := hr }
  have hAp := pts_eq_range_rowEnd hA
  have hBp := pts_eq_range_rowEnd hB
  obtain ⟨D₀, hD₀⟩ := (hends.isGood_stage_zero h0).exists_diagram (A := A) (B := B) g hAp hBp
  obtain ⟨D₁, hD₁⟩ := (hends.isGood_stage_zero h1).exists_diagram (A := A) (B := B) g hAp hBp
  obtain ⟨D₂, hD₂⟩ := (hends.isGood_stage_one h1).exists_diagram (A := A) (B := B) g hAp hBp
  have hdist : ∀ p : Leg X Y, ContDiff ℝ ∞ fun z : ℝ × ℝ => K.dist y z.1 p z.2 := fun p => by
    have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => K.start y z.1 p :=
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add contDiff_fst).div_const _
    cases p
    · exact h2.add ((contDiff_const.sub h2).mul (contDiff_const.sub contDiff_snd))
    · exact h2.add ((contDiff_const.sub h2).mul contDiff_snd)
  have hspread := RelativeHandlebody.contDiff_spread
  have e1 : D₀.presentedVal hθ hA hB = D₁.presentedVal hθ hA hB := by
    refine PlaneCoupon.presentedVal_eq_of_family hθ (fun u => K.stage y l r u 0)
      (fun p => ?_) (fun p => ?_) ?_ ?_ contDiff_const (fun u hu => hends.isGood_stage_zero hu) g
      hAp hBp hA hB hD₀ hD₁
    · exact (contDiff_const.mul (contDiff_toUnitInterval.comp (contDiff_const.add
        (contDiff_const.mul (hspread.comp (hdist p)))))).add contDiff_const
    · exact (contDiff_const.add (contDiff_const.mul (hdist p))).div_const _
    · exact (contDiff_const.mul (contDiff_toUnitInterval.comp (contDiff_const.add
        ((((contDiff_const.sub contDiff_fst).mul (Real.contDiff_sin.comp
          (contDiff_angle.comp contDiff_snd))).add (contDiff_fst.mul
            (contDiff_slope.comp contDiff_snd))).div_const _)))).add
              (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_snd)))
    · exact ((((contDiff_const.sub contDiff_fst).mul (Real.contDiff_cos.comp
        (contDiff_angle.comp contDiff_snd))).add contDiff_fst).div_const _).div_const _
  have e2 : D₁.presentedVal hθ hA hB = D₂.presentedVal hθ hA hB := by
    have hd : ∀ p : Leg X Y, ContDiff ℝ ∞ fun z : ℝ × ℝ => K.dist y 1 p z.2 := fun p =>
      (K.contDiff_dist p).comp contDiff_snd
    refine PlaneCoupon.presentedVal_eq_of_family hθ (fun v => K.stage y l r 1 v)
      (fun p => ?_) (fun p => ?_) ?_ ?_ contDiff_const (fun v hv => hends.isGood_stage_one hv) g
      hAp hBp hA hB hD₁ hD₂
    · exact ((contDiff_const.sub contDiff_fst).mul (contDiff_toUnitInterval.comp
        (contDiff_const.add (contDiff_const.mul (hspread.comp (hd p)))))).add
          (contDiff_fst.mul contDiff_const)
    · exact (contDiff_const.add (contDiff_const.mul (hd p))).div_const _
    · exact ((contDiff_const.sub contDiff_fst).mul (contDiff_toUnitInterval.comp
        (contDiff_const.add (((contDiff_const.mul (Real.contDiff_sin.comp
          (contDiff_angle.comp contDiff_snd))).add (contDiff_const.mul
            (contDiff_slope.comp contDiff_snd))).div_const _)))).add
              (contDiff_fst.mul (contDiff_const.add (contDiff_const.mul contDiff_snd)))
    · exact (((contDiff_const.mul (Real.contDiff_cos.comp
        (contDiff_angle.comp contDiff_snd))).add contDiff_const).div_const _).div_const _
  have hs := K.size_pos
  have hrf := K.lt_reach false
  have hrt := K.lt_reach true
  have hrA : ∀ j, rowEnd X j = ((A.pointList.get (eA j)).2.2.1,
      (A.pointList.get (eA j)).2.2.2) := fun j => by
    rw [← LatticeConjectures.Skein.rowEnd_listRow_colWord A (eA j)]
    exact congrArg _ (Fin.ext rfl)
  have hrB : ∀ j, rowEnd Y j = ((B.pointList.get (eB j)).2.2.1,
      (B.pointList.get (eB j)).2.2.2) := fun j => by
    rw [← LatticeConjectures.Skein.rowEnd_listRow_colWord B (eB j)]
    exact congrArg _ (Fin.ext rfl)
  obtain ⟨E, hE, hEf⟩ := exists_straightCoupon hθ hA hB hl hlr hr
    (s₀ := (K.reach false - 1 / 8) / K.size) (s₁ := (K.reach false + 1 / 8) / K.size)
    (fun a ha => (hAB false a ha).1) (fun a ha => (hAB true a ha).1)
    (div_pos (by linarith) hs) (div_lt_div_of_pos_right (by linarith) hs)
    ((div_lt_one hs).2 (by rw [size]; linarith)) f
  -- the legs of the two drawings
  have affine : ∀ {u v : ℝ} (p : Leg X Y) (s : ℝ), (K.stage y l r u v).height p s =
      ((K.reach (side p) - K.start y u p) / K.size) * s + (K.stage y l r u v).height p 0 := by
    intro u v p s
    rcases p with j | j <;> simp only [stage, dist, side, outward, Sum.isRight_inl,
      Sum.isRight_inr, if_true, Bool.false_eq_true, if_false] <;> ring
  have hpos : ∀ {u : ℝ} (_ : u ∈ Icc (0 : ℝ) 1) (p : Leg X Y),
      0 < (K.reach (side p) - K.start y u p) / K.size := fun hu p =>
    div_pos (by linarith [K.lt_reach (side p), (K.start_mem (y := y) hu p).2]) hs
  have vertical : ∀ (p : Leg X Y) {a b : ℝ} (_ : (K.stage y l r 1 1).height p 0 = a)
      (_ : (K.stage y l r 1 1).height p 1 = b) (σ : ℝ) (Z : C),
      curveFigure ((K.stage y l r 1 1).curve p) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z =
        curveFigureOn (Icc a b) (fun z => ((1 / 2 : ℝ), y p, z))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
    rintro p _ _ rfl rfl σ Z
    have hgood := hends.isGood_stage_one h1
    refine LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine (hpos h1 p) rfl
      ((affine p 1).trans (by rw [mul_one])).symm ?_ (by fun_prop) (fun s _ => ?_) _ _ _
    · exact (contDiff_const.prodMk ((hgood.contDiff_place p).prodMk
        (hgood.contDiff_height p))).differentiable (n := ∞) (by simp)
    · rw [PlaneCoupon.curve, affine]
      simp [stage]
  have radial : ∀ (p : Leg X Y) (σ : ℝ) (Z : C),
      curveFigure ((K.stage y l r 0 0).curve p) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z =
        curveFigureOn (K.legTimes (side p) (y p)) (K.leg (side p) (y p))
          (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := by
    intro p σ Z
    have hgood := hends.isGood_stage_zero h0
    rw [← Icc_eq_legTimes (l := l) (r := r) (v := 0)]
    refine LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine (hpos h0 p) rfl
      ((affine p 1).trans (by rw [mul_one])).symm ?_ ?_ (fun s _ => ?_) _ _ _
    · exact (contDiff_const.prodMk ((hgood.contDiff_place p).prodMk
        (hgood.contDiff_height p))).differentiable (n := ∞) (by simp)
    · have h2 : ContDiff ℝ ∞ K.elevation := (contDiff_const.mul contDiff_id).sub contDiff_const
      exact (contDiff_const.prodMk ((contDiff_toUnitInterval.comp (contDiff_const.add
        (contDiff_const.mul (hspread.comp (contDiff_const.mul h2))))).prodMk
          contDiff_id)).differentiable (n := ∞) (by simp)
    · rw [← affine, leg]
      have h2 : outward (side p) * K.elevation ((K.stage y l r 0 0).height p s) =
          K.dist y 0 p s := by
        show _ * (K.size * ((_ + _) / K.size) - K.reach false) = _
        rw [mul_div_cancel₀ _ hs.ne', add_sub_cancel_left, ← mul_assoc, outward_mul_self, one_mul]
      rw [h2]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show (1 - 0) * _ + 0 * _ = _
      rw [sub_zero, one_mul, zero_mul, add_zero]
      rfl
  have hfig₂ : D₂.figure = E.figure := by
    rw [PlaneCoupon.figure_of_shape g hD₂, hEf, straightFigure, harr, iSup_sum, iSup_bool_eq,
      sup_comm (⨆ j : _, _)]
    refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
    · refine Eq.trans ?_ eB.iSup_comp
      refine iSup_congr fun j => ?_
      simp only [legDir, legCol, hrB j, if_true]
      refine vertical (Sum.inr j) ?_ ?_ _ _
      · simp [stage, dist, start, outward, side]
      · simp only [stage, dist, start, outward, side, size, Sum.isRight_inr, if_true] at hs ⊢
        field_simp
        ring
    · refine Eq.trans ?_ eA.iSup_comp
      refine iSup_congr fun j => ?_
      simp only [legDir, legCol, hrA j, Bool.false_eq_true, if_false]
      refine vertical (Sum.inl j) ?_ ?_ _ _
      · simp only [stage, dist, start, outward, side, Sum.isRight_inl, Bool.false_eq_true, if_false]
        ring
      · simp only [stage, dist, start, outward, side, Sum.isRight_inl, Bool.false_eq_true, if_false]
        ring
    · refine congrArg (fun w => ((∅ : Set _), ({(unitSquare.domRestrict w, Arrow.mk f)} : Set _)))
        (funext fun z => ?_)
      simp only [PlaneCoupon.square, stage]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp
        ring
      · simp
        field_simp
        ring
  have hfig₀ : D₀.figure = K.figure A B (Arrow.mk f) := by
    rw [PlaneCoupon.figure_of_shape g hD₀, figure, harr, iSup_sum, iSup_bool_eq,
      sup_comm (⨆ j : _, _)]
    refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
    · refine Eq.trans ?_ eB.iSup_comp
      refine iSup_congr fun j => ?_
      simp only [legDir, legCol, hrB j]
      exact radial (Sum.inr j) _ _
    · refine Eq.trans ?_ eA.iSup_comp
      refine iSup_congr fun j => ?_
      simp only [legDir, legCol, hrA j]
      exact radial (Sum.inl j) _ _
    · refine congrArg (fun w => ((∅ : Set _), ({(unitSquare.domRestrict w, Arrow.mk f)} : Set _)))
        (funext fun z => ?_)
      simp only [PlaneCoupon.square, stage, disc]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · simp
      · simp
        ring
  exact ⟨D₀, by rw [e1, e2, Diagram.presentedVal_eq_of_figure_eq hθ hA hB hfig₂, hE], hfig₀⟩

end FurtherNotions.KirbyStack.Column

end
