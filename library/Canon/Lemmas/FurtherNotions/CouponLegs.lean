import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.EvalLaws.PlanarArcFamily
import Canon.Lemmas.RibbonGraph.MergeFamily

/-!
# Coupons absorb rebracketings

In the drawing of a coupon of a coloured ribbon graph (`RibbonDiagramB.figure`) the square and its
legs lie in the plane of first coordinate `1 / 2`, and the legs are graphs of functions of the
height. Such drawings form a convex set: two of them with the same rows and the same colour differ
by a straight deformation of the square and of the functions.

A coupon between two rebracketings of its rows is drawn by such a drawing as well, with longer
legs. So it can be deformed into the drawing of one coupon.

## Main definitions

* `FurtherNotions.CouponLegs.Layout`: the position of a coupon and of its legs in the plane.

## Main results

* `FurtherNotions.CouponLegs.Layout.IsFlat.isDeformationStep`: positions with the same rows and the
  same colour differ by a smooth deformation through ribbon diagrams.
* `FurtherNotions.CouponLegs.isDeformableTo_coupon`: a coupon between two rebracketings can be deformed
  into a coupon whose colour is composed with the values of the rebracketings.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.CouponLegs

/-! ### Graphs of functions of the height -/

/-- The graph of a function in the plane of first coordinate `1 / 2`, over the heights from `a`
to `b`. -/
def path (a b : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, f s, a + (b - a) * s)

/-- The graph of a smooth function is a smooth curve. -/
theorem contDiff_path (a b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (path a b f) := by
  unfold path
  fun_prop

/-- The derivative of the graph of a smooth function. -/
theorem deriv_path (a b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (path a b f) s = (0, deriv f s, b - a) := by
  have h1 : HasDerivAt f (deriv f s) s := (hf.differentiable (by simp) s).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => a + (b - a) * s) (b - a) s := by
    simpa using ((hasDerivAt_id s).const_mul (b - a)).const_add a
  exact ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (h1.prodMk h2)).deriv

/-- The tangent of the graph of a smooth function and the first coordinate vector are linearly
independent. -/
theorem linearIndependent_path {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (s : ℝ) : LinearIndependent ℝ ![deriv (path a b f) s, ((1 : ℝ), (0 : ℝ), (0 : ℝ))] := by
  rw [deriv_path a b hf, LinearIndependent.pair_iff]
  intro x y hxy
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, add_zero, mul_one,
    Prod.mk_eq_zero] at hxy
  exact ⟨(mul_eq_zero.1 hxy.2.2).resolve_right (sub_pos.2 hab).ne', hxy.1⟩

/-- The graph of a function over the heights on one side of a flat rectangle is attached to the
base of the rectangle on that side. -/
theorem isLegAt_path {a b l k w h : ℝ} (hab : a < b) (hw : 0 < w) (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (top : Bool)
    (hk : a + (b - a) * level (!top) = k + h * level top) :
    IsLegAt (path a b f) (fun _ => (1, 0, 0)) (flatPlaque (1 / 2, l, k) w h) (!top) top
      ((f (level !top) - l) / w) := by
  refine ⟨?_, ⟨outward top * deriv f (level !top) / w, (b - a) / h,
    div_pos (sub_pos.2 hab) hh, ?_⟩, ?_⟩
  · refine Prod.ext rfl (Prod.ext ?_ hk)
    show f (level !top) = l + w * ((f (level !top) - l) / w)
    field_simp
    ring
  · have ho : -outward (!top) = outward top := by cases top <;> simp [outward]
    rw [deriv_path a b hf, fderiv_flatPlaque, fderiv_flatPlaque, ho]
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero, zero_add,
      Prod.mk.injEq, true_and]
    constructor <;> field_simp
  · rw [det3_fderiv_flatPlaque]
    positivity

/-- The graph of a function that is constant near an end is vertical there. -/
theorem isVerticalEnd_path {a b y : ℝ} {f : ℝ → ℝ} (top : Bool)
    (hf : ∀ᶠ s in 𝓝 (level top), f s = y) (h : a + (b - a) * level top = level top) :
    IsVerticalEnd (path a b f) (fun _ => (1, 0, 0)) top top (1 / 2, y) (1, 0) :=
  ⟨Prod.ext rfl (Prod.ext hf.self_of_nhds h), rfl,
    (eventually_nhdsWithin_of_eventually_nhds hf).mono fun _ hs => ⟨rfl, hs, rfl⟩⟩

/-! ### Coupons with legs in a plane -/

variable {C : Type u}

/-- Legs on one side of a coupon for the entries of the row `X`, given by the second coordinate
of every leg as a function of its parameter: they keep the order of the row, end over the points
of the boundary of the row, and are attached between the second coordinates `l` and `r`. -/
structure IsLegs (X : FreeMonoidalCategory (C × Bool)) (top : Bool) (l r : ℝ)
    (f : Fin (ends X).length → ℝ → ℝ) : Prop where
  /-- The legs are smooth. -/
  contDiff : ∀ j, ContDiff ℝ ∞ (f j)
  /-- The legs keep the order of the row. -/
  strictMono : ∀ s, StrictMono fun j => f j s
  /-- The legs stay inside the cube. -/
  mem : ∀ j s, f j s ∈ Ioo (0 : ℝ) 1
  /-- Near its free end a leg lies over its point of the boundary. -/
  free : ∀ j, ∀ᶠ s in 𝓝 (level top), f j s = rowY X j
  /-- The other end of a leg lies over the base of the coupon. -/
  attached : ∀ j, f j (level !top) ∈ Ioo l r

/-- A mixture of two strict inequalities is a strict inequality. -/
theorem mix_lt_mix {a b c d t : ℝ} (h : a < b) (h' : c < d) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * a + t * c < (1 - t) * b + t * d := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    linarith
  · nlinarith [mul_lt_mul_of_pos_left h' h0, mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 ht.2)]

/-- A mixture of two systems of legs is a system of legs. -/
theorem IsLegs.mix {X : FreeMonoidalCategory (C × Bool)} {top : Bool} {l r l' r' t : ℝ}
    {f f' : Fin (ends X).length → ℝ → ℝ} (h : IsLegs X top l r f) (h' : IsLegs X top l' r' f')
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLegs X top ((1 - t) * l + t * l') ((1 - t) * r + t * r')
      fun j s => (1 - t) * f j s + t * f' j s where
  contDiff j := (contDiff_const.mul (h.contDiff j)).add (contDiff_const.mul (h'.contDiff j))
  strictMono s _ _ hij := mix_lt_mix (h.strictMono s hij) (h'.strictMono s hij) ht
  mem j s := by
    have h0 := mix_lt_mix (h.mem j s).1 (h'.mem j s).1 ht
    have h1 := mix_lt_mix (h.mem j s).2 (h'.mem j s).2 ht
    constructor <;> linarith
  free j := by
    filter_upwards [h.free j, h'.free j] with s hs hs'
    rw [hs, hs']
    ring
  attached j := ⟨mix_lt_mix (h.attached j).1 (h'.attached j).1 ht,
    mix_lt_mix (h.attached j).2 (h'.attached j).2 ht⟩

/-- The position of a coupon with legs in the plane of first coordinate `1 / 2`: the lower left
corner, the width and the height of its square, and the second coordinates of the legs. -/
structure Layout (X Y : FreeMonoidalCategory (C × Bool)) where
  /-- The second coordinate of the left side of the square. -/
  left : ℝ
  /-- The width of the square. -/
  width : ℝ
  /-- The height of the bottom base of the square. -/
  bottom : ℝ
  /-- The height of the square. -/
  height : ℝ
  /-- The second coordinates of the legs below the square. -/
  low : Fin (ends X).length → ℝ → ℝ
  /-- The second coordinates of the legs above the square. -/
  high : Fin (ends Y).length → ℝ → ℝ

variable {X Y : FreeMonoidalCategory (C × Bool)}

/-- The square lies inside the cube, and the legs join it to the points of the two rows. -/
structure Layout.IsFlat (P : Layout X Y) : Prop where
  left_pos : 0 < P.left
  width_pos : 0 < P.width
  right_lt : P.left + P.width < 1
  bottom_pos : 0 < P.bottom
  height_pos : 0 < P.height
  top_lt : P.bottom + P.height < 1
  low : IsLegs X false P.left (P.left + P.width) P.low
  high : IsLegs Y true P.left (P.left + P.width) P.high

/-- The mixture of two positions. -/
def Layout.mix (P Q : Layout X Y) (t : ℝ) : Layout X Y where
  left := (1 - t) * P.left + t * Q.left
  width := (1 - t) * P.width + t * Q.width
  bottom := (1 - t) * P.bottom + t * Q.bottom
  height := (1 - t) * P.height + t * Q.height
  low j s := (1 - t) * P.low j s + t * Q.low j s
  high j s := (1 - t) * P.high j s + t * Q.high j s

/-- At time `0` the mixture is the first position. -/
theorem Layout.mix_zero (P Q : Layout X Y) : P.mix Q 0 = P := by
  simp [Layout.mix]

/-- At time `1` the mixture is the second position. -/
theorem Layout.mix_one (P Q : Layout X Y) : P.mix Q 1 = Q := by
  simp [Layout.mix]

/-- A mixture of two flat positions is flat. -/
theorem Layout.IsFlat.mix {P Q : Layout X Y} (hP : P.IsFlat) (hQ : Q.IsFlat) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (P.mix Q t).IsFlat := by
  have e : (1 - t) * (P.left + P.width) + t * (Q.left + Q.width) =
      (P.mix Q t).left + (P.mix Q t).width := by
    simp only [Layout.mix]
    ring
  have h1 := mix_lt_mix hP.left_pos hQ.left_pos ht
  have h2 := mix_lt_mix hP.width_pos hQ.width_pos ht
  have h3 := mix_lt_mix hP.right_lt hQ.right_lt ht
  have h4 := mix_lt_mix hP.bottom_pos hQ.bottom_pos ht
  have h5 := mix_lt_mix hP.height_pos hQ.height_pos ht
  have h6 := mix_lt_mix hP.top_lt hQ.top_lt ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, e ▸ hP.low.mix hQ.low ht, e ▸ hP.high.mix hQ.high ht⟩ <;>
    simp only [Layout.mix] <;> linarith

/-- The legs of a coupon in the plane. -/
def Layout.curve (P : Layout X Y) : Leg X Y → ℝ → ℝ × ℝ × ℝ
  | Sum.inl j => path 0 P.bottom (P.low j)
  | Sum.inr j => path (P.bottom + P.height) 1 (P.high j)

/-- The square of a coupon in the plane. -/
def Layout.plaque (P : Layout X Y) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatPlaque (1 / 2, P.left, P.bottom) P.width P.height

/-- The legs of a coupon in a flat position are smooth. -/
theorem Layout.IsFlat.contDiff_curve {P : Layout X Y} (hP : P.IsFlat) :
    ∀ p, ContDiff ℝ ∞ (P.curve p) := by
  rintro (j | j)
  · exact contDiff_path _ _ (hP.low.contDiff j)
  · exact contDiff_path _ _ (hP.high.contDiff j)

/-- A point of a graph determines its parameter and the value of the function. -/
theorem path_inj {a b s s' : ℝ} (hab : a < b) {f f' : ℝ → ℝ} (h : path a b f s = path a b f' s') :
    s = s' ∧ f s = f' s' := by
  have h3 : a + (b - a) * s = a + (b - a) * s' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  exact ⟨mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel h3),
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h⟩

/-- The legs below the coupon are below it. -/
theorem Layout.IsFlat.low_le {P : Layout X Y} (hP : P.IsFlat) (j : Fin (ends X).length) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ (P.curve (Sum.inl j) s).2.2 ∧
      (P.curve (Sum.inl j) s).2.2 ≤ P.bottom ∧
      ((P.curve (Sum.inl j) s).2.2 = 0 → s = 0) ∧
      ((P.curve (Sum.inl j) s).2.2 = P.bottom → s = 1) := by
  have hb := hP.bottom_pos
  have e : (P.curve (Sum.inl j) s).2.2 = P.bottom * s := by
    show 0 + (P.bottom - 0) * s = _
    ring
  rw [e]
  refine ⟨mul_nonneg hb.le hs.1, mul_le_of_le_one_right hb.le hs.2, fun h => ?_, fun h => ?_⟩
  · exact (mul_eq_zero.1 h).resolve_left hb.ne'
  · exact mul_left_cancel₀ hb.ne' (h.trans (mul_one _).symm)

/-- The legs above the coupon are above it. -/
theorem Layout.IsFlat.le_high {P : Layout X Y} (hP : P.IsFlat) (j : Fin (ends Y).length) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P.bottom + P.height ≤ (P.curve (Sum.inr j) s).2.2 ∧
      (P.curve (Sum.inr j) s).2.2 ≤ 1 ∧
      ((P.curve (Sum.inr j) s).2.2 = 1 → s = 1) ∧
      ((P.curve (Sum.inr j) s).2.2 = P.bottom + P.height → s = 0) := by
  have hb := sub_pos.2 hP.top_lt
  have e : (P.curve (Sum.inr j) s).2.2 =
      P.bottom + P.height + (1 - (P.bottom + P.height)) * s := rfl
  rw [e]
  refine ⟨by nlinarith [hs.1], by nlinarith [hs.2], fun h => ?_, fun h => ?_⟩
  · exact mul_left_cancel₀ hb.ne' (by linarith)
  · exact (mul_eq_zero.1 (by linarith : (1 - (P.bottom + P.height)) * s = 0)).resolve_left hb.ne'

/-- The legs of the mixtures of two flat positions depend smoothly on the time and on the parameter.
-/
theorem Layout.contDiff_mix_curve {P Q : Layout X Y} (hP : P.IsFlat) (hQ : Q.IsFlat)
    (p : Leg X Y) : ContDiff ℝ ∞ fun z : ℝ × ℝ => (P.mix Q z.1).curve p z.2 := by
  rcases p with j | j
  · have h1 := hP.low.contDiff j
    have h2 := hQ.low.contDiff j
    simp only [Layout.curve, path, Layout.mix]
    fun_prop
  · have h1 := hP.high.contDiff j
    have h2 := hQ.high.contDiff j
    simp only [Layout.curve, path, Layout.mix]
    fun_prop

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A coupon with legs in the plane, as pieces of ribbons and a coupon in the cube. -/
def Layout.IsFlat.assembly {P : Layout X Y} (hP : P.IsFlat) (f : obj X ⟶ obj Y) :
    Assembly (boundary X) (boundary Y) (Leg X Y) Unit :=
  { couponAssembly X Y f with
    curve := P.curve
    plaque := fun _ => P.plaque
    curve_contDiff := hP.contDiff_curve
    plaque_contDiff := fun _ => contDiff_flatPlaque _ _ _
    fits_curve := fun _ h => absurd rfl h
    independent := by
      rintro (j | j) s -
      · exact linearIndependent_path hP.bottom_pos (hP.low.contDiff j) s
      · exact linearIndependent_path hP.top_lt (hP.high.contDiff j) s
    curve_injective := by
      have hh := hP.height_pos
      rintro (j | j) (j' | j') s s' hs hs' h
      · obtain ⟨rfl, hy⟩ := path_inj hP.bottom_pos h
        exact Or.inl ⟨by rw [(hP.low.strictMono s).injective hy], rfl⟩
      · exfalso
        have h1 := (hP.low_le j hs).2.1
        have h2 := (hP.le_high j' hs').1
        rw [h] at h1
        linarith
      · exfalso
        have h1 := (hP.low_le j' hs').2.1
        have h2 := (hP.le_high j hs).1
        rw [h] at h2
        linarith
      · obtain ⟨rfl, hy⟩ := path_inj hP.top_lt h
        exact Or.inl ⟨by rw [(hP.high.strictMono s).injective hy], rfl⟩
    plaque_upward := fun _ q _ => by
      have := hP.height_pos
      show 0 < (fderiv ℝ (flatPlaque _ _ _) q (0, 1)).2.2
      rw [fderiv_flatPlaque]
      simpa using this
    plaque_immersion := fun _ q _ =>
      fderiv_flatPlaque_injective _ hP.width_pos.ne' hP.height_pos.ne' q
    plaque_injective := fun _ _ _ _ _ _ h =>
      ⟨rfl, flatPlaque_injective _ hP.width_pos.ne' hP.height_pos.ne' h⟩
    plaque_mem_openCube := fun _ q hq => by
      have h1 := hP.left_pos
      have h2 := hP.right_lt
      have h3 := hP.width_pos
      have h4 := hP.bottom_pos
      have h5 := hP.top_lt
      have h6 := hP.height_pos
      refine flatPlaque_mem_openCube ?_ ?_ hq <;>
        simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] <;>
        refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
    curve_plaque := by
      have hh := hP.height_pos
      rintro (j | j) ⟨⟩ s q hs hq h
      · have h3 : (P.curve (Sum.inl j) s).2.2 = P.bottom + P.height * q.2 :=
          congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
        obtain ⟨-, h1, -, h2⟩ := hP.low_le j hs
        have h4 : 0 ≤ P.height * q.2 := mul_nonneg hh.le hq.2.1
        refine ⟨true, false, mem_legList_iff.2 (Or.inl ⟨rfl, j, rfl⟩), h2 (by linarith), ?_⟩
        exact (mul_eq_zero.1 (by linarith : P.height * q.2 = 0)).resolve_left hh.ne'
      · have h3 : (P.curve (Sum.inr j) s).2.2 = P.bottom + P.height * q.2 :=
          congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
        obtain ⟨h1, -, -, h2⟩ := hP.le_high j hs
        have h4 : P.height * q.2 ≤ P.height := mul_le_of_le_one_right hh.le hq.2.2
        refine ⟨false, true, mem_legList_iff.2 (Or.inr ⟨rfl, j, rfl⟩), h2 (by linarith), ?_⟩
        exact mul_left_cancel₀ hh.ne' (by linarith : P.height * q.2 = P.height * 1)
    legs_attached := by
      have hw := hP.width_pos
      have key : ∀ {y : ℝ}, y ∈ Ioo P.left (P.left + P.width) →
          (y - P.left) / P.width ∈ Ioo (0 : ℝ) 1 := fun h =>
        ⟨div_pos (sub_pos.2 h.1) hw, (div_lt_one hw).2 (by linarith [h.2])⟩
      rintro ⟨⟩ top
      cases top
      · refine ⟨List.ofFn fun j => (P.low j 1 - P.left) / P.width, ?_, ?_, forall₂_ofFn fun j =>
          isLegAt_path hP.bottom_pos hw hP.height_pos (hP.low.contDiff j) false
            (by simp [level])⟩
        · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
          exact fun i j hij => div_lt_div_of_pos_right
            (sub_lt_sub_right (hP.low.strictMono 1 hij) _) hw
        · intro x hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
          exact key (hP.low.attached j)
      · refine ⟨List.ofFn fun j => (P.high j 0 - P.left) / P.width, ?_, ?_, forall₂_ofFn fun j =>
          isLegAt_path hP.top_lt hw hP.height_pos (hP.high.contDiff j) true
            (by simp [level])⟩
        · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
          exact fun i j hij => div_lt_div_of_pos_right
            (sub_lt_sub_right (hP.high.strictMono 0 hij) _) hw
        · intro x hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
          exact key (hP.high.attached j)
    curve_mem_openCube := by
      have hb := hP.bottom_pos
      have hh := hP.height_pos
      have ht := hP.top_lt
      rintro (j | j) s hs h
      · have h0 : s ≠ 0 := by
          simpa [level] using h false rfl fun _ top => free_notMem_legList (Sum.inl j) top
        obtain ⟨h1, h2, h3, -⟩ := hP.low_le j hs
        refine ⟨⟨?_, hP.low.mem j s⟩, lt_of_le_of_ne h1 fun e => h0 (h3 e.symm), by linarith⟩
        show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
        constructor <;> norm_num
      · have h0 : s ≠ 1 := by
          simpa [level] using h true rfl fun _ top => free_notMem_legList (Sum.inr j) top
        obtain ⟨h1, h2, h3, -⟩ := hP.le_high j hs
        refine ⟨⟨?_, hP.high.mem j s⟩, by linarith, lt_of_le_of_ne h2 fun e => h0 (h3 e)⟩
        show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
        constructor <;> norm_num
    outer_end := by
      rintro ⟨j | j, e⟩ - hz
      · cases e
        · refine ⟨false, _, (mem_boundary_pts_iff X).2 ⟨j, rfl⟩, rfl, ?_,
            isVerticalEnd_path false (hP.low.free j) (by simp [level])⟩
          show (rowEnd X j).2 = ((false == (rowEnd X j).2) == false)
          cases (rowEnd X j).2 <;> rfl
        · exact absurd (mem_legList_iff.2 (Or.inl ⟨rfl, j, rfl⟩)) (hz () false)
      · cases e
        · exact absurd (mem_legList_iff.2 (Or.inr ⟨rfl, j, rfl⟩)) (hz () true)
        · refine ⟨true, _, (mem_boundary_pts_iff Y).2 ⟨j, rfl⟩, rfl, ?_,
            isVerticalEnd_path true (hP.high.free j) (by simp [level])⟩
          show (rowEnd Y j).2 = ((true == (rowEnd Y j).2) == true)
          cases (rowEnd Y j).2 <;> rfl
    boundary_covered := by
      intro top a ha
      cases top
      · obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 ha
        exact ⟨(Sum.inl j, false), rfl, fun _ top => free_notMem_legList (Sum.inl j) top,
          (isVerticalEnd_path false (hP.low.free j) (by simp [level])).1⟩
      · obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff Y).1 ha
        exact ⟨(Sum.inr j, true), rfl, fun _ top => free_notMem_legList (Sum.inr j) top,
          (isVerticalEnd_path true (hP.high.free j) (by simp [level])).1⟩ }

/-- The data of the coupon with legs at a position. -/
def Layout.dataOf (P : Layout X Y) (f : obj X ⟶ obj Y) :=
  let T := couponAssembly X Y f
  (⟨T.graph, T.diagram.colouring, fun r s => T.M.merged P.curve (T.chain r) s,
    fun r s => T.framing r s, fun _ q => P.plaque q⟩ :
    Σ Γ : RibbonGraphB, Γ.Colouring C × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
      (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ))

/-- The diagram of a coupon in a flat position has the data of the position. -/
theorem Layout.IsFlat.data_diagram {P : Layout X Y} (hP : P.IsFlat) (f : obj X ⟶ obj Y) :
    (hP.assembly f).diagram.data = P.dataOf f :=
  rfl

/-- Coupons with legs in the plane, with the same rows and the same colour, differ by one smooth
deformation. -/
theorem Layout.IsFlat.isDeformationStep {P Q : Layout X Y} (hP : P.IsFlat) (hQ : Q.IsFlat)
    (f : obj X ⟶ obj Y) :
    (hP.assembly f).diagram.IsDeformationStep (hQ.assembly f).diagram := by
  let T := couponAssembly X Y f
  refine ⟨fun r z => T.M.merged (P.mix Q z.1).curve (T.chain r) z.2, fun r z => T.framing r z.2,
    fun _ z => (P.mix Q z.1).plaque z.2, fun r => ?_, fun r => ?_, fun _ => ?_, fun t ht => ?_,
    ?_, ?_⟩
  · exact Matching.contDiffOn_merged_family (γ := fun t => (P.mix Q t).curve)
      (fun _ _ _ h => absurd rfl h)
      (fun p => (contDiff_mix_curve hP hQ p).contDiffOn) _
  · exact ((T.diagram.framing_contDiff r).comp contDiff_snd).contDiffOn
  · refine ContDiff.contDiffOn ?_
    simp only [Layout.plaque, flatPlaque, Layout.mix]
    fun_prop
  · exact ⟨((hP.mix hQ ht).assembly f).diagram, rfl⟩
  · exact (hP.data_diagram f).trans (congrArg (fun R => Layout.dataOf R f) (P.mix_zero Q).symm)
  · exact (hQ.data_diagram f).trans (congrArg (fun R => Layout.dataOf R f) (P.mix_one Q).symm)

/-! ### Figures of legs -/

/-- The figure of a leg of colour `a.1` and sign `a.2` given by the graph of a function. -/
abbrev pathFigure (a b : ℝ) (f : ℝ → ℝ) (z : C × Bool) : Figure C :=
  curveFigure (path a b f) (fun _ => (1, 0, 0)) (outward z.2) z.1

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The retraction of the cube onto a half retracts the interval of heights of a leg. -/
theorem map_squeeze_pathFigure (top : Bool) (a b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (z : C × Bool) : (pathFigure a b f z).map (squeeze top) =
      pathFigure ((level top + a) / 2) ((level top + b) / 2) f z := by
  rw [pathFigure, curveFigure,
    curveFigureOn_map_squeeze top ((contDiff_path a b hf).differentiable (by simp))]
  refine congrArg₂ (fun γ ν => curveFigureOn (Icc 0 1) γ ν (outward z.2) z.1) ?_ ?_
  · funext s
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (level top + (a + (b - a) * s)) / 2 =
      (level top + a) / 2 + ((level top + b) / 2 - (level top + a) / 2) * s
    ring
  · simp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Two legs end to end form the leg of a function that restricts to the two functions. -/
theorem pathFigure_sup {a b d c : ℝ} (hab : a < b) (hbd : b < d) (hc : (d - a) * c = b - a)
    {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (h₁ : ∀ s ∈ Icc (0 : ℝ) 1, f s = h (c * s))
    (h₂ : ∀ s ∈ Icc (0 : ℝ) 1, g s = h (c + (1 - c) * s)) (z : C × Bool) :
    pathFigure a b f z ⊔ pathFigure b d g z = pathFigure a d h z := by
  have had : 0 < d - a := by linarith
  have hc0 : 0 < c := lt_of_mul_lt_mul_left (by linarith : (d - a) * 0 < (d - a) * c) had.le
  have hc1 : c < 1 := lt_of_mul_lt_mul_left (by linarith : (d - a) * c < (d - a) * 1) had.le
  have hd := (contDiff_path a d hh).differentiable (by simp)
  have e₁ : pathFigure a b f z =
      curveFigureOn (Icc 0 c) (path a d h) (fun _ => (1, 0, 0)) (outward z.2) z.1 := by
    rw [← curveFigure_comp_affine hc0]
    refine curveFigureOn_congr one_pos ((contDiff_path a b hf).differentiable (by simp))
      (hd.comp (by fun_prop)) (fun s hs => ?_) (fun _ _ => rfl) _ _
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show f s = h (0 + (c - 0) * s)
      rw [h₁ s hs, sub_zero, zero_add]
    · show a + (b - a) * s = a + (d - a) * (0 + (c - 0) * s)
      rw [← hc]
      ring
  have e₂ : pathFigure b d g z =
      curveFigureOn (Icc c 1) (path a d h) (fun _ => (1, 0, 0)) (outward z.2) z.1 := by
    rw [← curveFigure_comp_affine hc1]
    refine curveFigureOn_congr one_pos ((contDiff_path b d hg).differentiable (by simp))
      (hd.comp (by fun_prop)) (fun s hs => ?_) (fun _ _ => rfl) _ _
    refine Prod.ext rfl (Prod.ext (h₂ s hs) ?_)
    show b + (d - b) * s = a + (d - a) * (c + (1 - c) * s)
    linear_combination (s - 1) * hc
  rw [e₁, e₂, ← curveFigureOn_union, Icc_union_Icc_eq_Icc hc0.le hc1.le]
  rfl

/-! ### The functions of the legs -/

/-- The second coordinate of a leg over the point `y'` of a boundary that slides to `y`, with the
progress `c`, and then bends towards the base of the coupon, with the progress `d`. -/
def bend (c d : ℝ → ℝ) (y' y s : ℝ) : ℝ :=
  (1 - c s) * y' + c s * (y + d s * (1 / 4 - y / 2))

/-- A leg that slides and bends with smooth progress is smooth. -/
theorem contDiff_bend {c d : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (y' y : ℝ) :
    ContDiff ℝ ∞ (bend c d y' y) := by
  unfold bend
  fun_prop

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Legs over the points of the row `X'` that slide to the points of the row `X` and bend towards
a base of the coupon form a system of legs. -/
theorem isLegs_bend {X X' : FreeMonoidalCategory (C × Bool)}
    (h : (ends X').length = (ends X).length) (top : Bool) {c d : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hd : ContDiff ℝ ∞ d) (hc' : ∀ s, c s ∈ Icc (0 : ℝ) 1) (hd' : ∀ s, d s ∈ Icc (0 : ℝ) 1)
    (hfree : ∀ᶠ s in 𝓝 (level top), c s = 0) (hc₁ : c (level !top) = 1)
    (hd₁ : d (level !top) = 1) :
    IsLegs X' top (1 / 4) (1 / 4 + 1 / 2)
      fun j => bend c d (rowY X' j) (rowY X (Fin.cast h j)) where
  contDiff j := contDiff_bend hc hd _ _
  strictMono s i j hij := by
    have h1 := strictMono_rowY X' hij
    have h2 : rowY X (Fin.cast h i) < rowY X (Fin.cast h j) := strictMono_rowY X hij
    have h3 := (hd' s).2
    refine mix_lt_mix h1 ?_ (hc' s)
    nlinarith
  mem j s := by
    have h1 := rowY_mem X' j
    have h2 := rowY_mem X (Fin.cast h j)
    have h3 := hd' s
    have h4 := mix_lt_mix h1.1 (c := 0)
      (d := rowY X (Fin.cast h j) + d s * (1 / 4 - rowY X (Fin.cast h j) / 2))
      (by nlinarith [h2.1, h3.1, h3.2]) (hc' s)
    have h5 := mix_lt_mix h1.2 (d := 1)
      (c := rowY X (Fin.cast h j) + d s * (1 / 4 - rowY X (Fin.cast h j) / 2))
      (by nlinarith [h2.2, h3.1, h3.2]) (hc' s)
    refine ⟨lt_of_eq_of_lt ?_ h4, lt_of_lt_of_eq h5 ?_⟩ <;> ring
  free j := by
    filter_upwards [hfree] with s hs
    rw [bend, hs]
    ring
  attached j := by
    have h2 := rowY_mem X (Fin.cast h j)
    rw [bend, hc₁, hd₁]
    constructor <;> linarith [h2.1, h2.2]

/-! ### Figures of coupons and of rebracketings -/

/-- The figure of legs and of a coloured square. -/
def legsFigure {X Y : FreeMonoidalCategory (C × Bool)} (b t : ℝ)
    (low : Fin (ends X).length → ℝ → ℝ) (high : Fin (ends Y).length → ℝ → ℝ)
    (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (φ : Arrow C) : Figure C :=
  (⨆ j, pathFigure 0 b (low j) (rowEnd X j)) ⊔ (⨆ j, pathFigure t 1 (high j) (rowEnd Y j)) ⊔
    (∅, {(unitSquare.domRestrict κ, φ)})

/-- The figure of a coupon with legs in the plane. -/
theorem Layout.IsFlat.figure_diagram {P : Layout X Y} (hP : P.IsFlat) (f : obj X ⟶ obj Y) :
    (hP.assembly f).diagram.figure = legsFigure P.bottom (P.bottom + P.height) P.low P.high
      P.plaque (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) := by
  rw [Assembly.figure_diagram]
  refine Prod.ext ?_ ?_
  · ext w
    simp only [legsFigure, Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union, Set.iSup_eq_iUnion,
      mem_union, mem_iUnion, mem_empty_iff_false, or_false]
    exact Sum.exists
  · simp only [legsFigure, Prod.snd_sup, Prod.snd_iSup, Set.sup_eq_union, Set.iSup_eq_iUnion,
      curveFigure, curveFigureOn_snd, iUnion_empty, empty_union]
    exact range_const (ι := Unit)
      (c := (unitSquare.domRestrict P.plaque, Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)))

/-- The figure of a coupon. -/
theorem figure_coupon (X Y : FreeMonoidalCategory (C × Bool)) (f : obj X ⟶ obj Y) :
    (RibbonDiagramB.coupon X Y f).figure = legsFigure (1 / 3) (2 / 3)
      (fun j s => (leg false (rowY X j) s).2.1) (fun j s => (leg true (rowY Y j) s).2.1) square
      (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) := by
  have e₁ : ∀ y, leg false y = path 0 (1 / 3) fun s => (leg false y s).2.1 := fun y => by
    funext s
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (0 : ℝ) + s / 3 = 0 + (1 / 3 - 0) * s
    ring
  have e₂ : ∀ y, leg true y = path (2 / 3) 1 fun s => (leg true y s).2.1 := fun y => by
    funext s
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (2 / 3 : ℝ) + s / 3 = 2 / 3 + (1 - 2 / 3) * s
    ring
  have h₁ : ∀ j, legFigure false ((places X)[j.1]'(by rw [length_places]; exact j.2)) (rowEnd X j) =
      pathFigure 0 (1 / 3) (fun s => (leg false (rowY X j) s).2.1) (rowEnd X j) := fun j =>
    congrArg (fun γ => curveFigure γ (fun _ => (1, 0, 0)) (outward (rowEnd X j).2) (rowEnd X j).1)
      (e₁ (rowY X j))
  have h₂ : ∀ j, legFigure true ((places Y)[j.1]'(by rw [length_places]; exact j.2)) (rowEnd Y j) =
      pathFigure (2 / 3) 1 (fun s => (leg true (rowY Y j) s).2.1) (rowEnd Y j) := fun j =>
    congrArg (fun γ => curveFigure γ (fun _ => (1, 0, 0)) (outward (rowEnd Y j).2) (rowEnd Y j).1)
      (e₂ (rowY Y j))
  rw [RibbonDiagramB.figure, iSup_legFigure_eq, iSup_legFigure_eq]
  simp only [h₁, h₂]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A framed point in the middle of a place of a row that slides to a place of another row. -/
theorem tubeFigure_slide {X Y : FreeMonoidalCategory (C × Bool)} {m m' : Block}
    (hm : m ∈ places X) (hm' : m' ∈ places Y) (a : C × Bool) :
    (point a).tubeFigure (Block.slide m m') =
      pathFigure 0 1
        (PlanarArc.slideY (m.app (1 / 2, 1 / 2)).2 (m'.app (1 / 2, 1 / 2)).2 (1 / 3)) a := by
  obtain ⟨h1, h2⟩ := app_lin_of_mem_places X hm
  obtain ⟨h1', h2'⟩ := app_lin_of_mem_places Y hm'
  rw [Boundary.tubeFigure_eq_iSup_curveFigure _ (Block.contDiff_slide m m')]
  refine (iSup_iSup_eq_left (b := ((1 / 2, 1 / 2), (1, 0), a.1, a.2))).trans ?_
  have happ : ∀ t p, (Block.slide m m' t).app p = (1 - smoothStep (1 / 3) (2 / 3) t) • m.app p +
      smoothStep (1 / 3) (2 / 3) t • m'.app p := fun t p => by
    simp only [Block.slide, Block.app, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    module
  have hlin : ∀ t p, (Block.slide m m' t).lin p = (1 - smoothStep (1 / 3) (2 / 3) t) • m.lin p +
      smoothStep (1 / 3) (2 / 3) t • m'.lin p := fun t p => by
    simp only [Block.slide, Block.lin, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    module
  have e₃ : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  refine congrArg₂ (fun γ ν => curveFigure γ ν (outward a.2) a.1) ?_ ?_
  · funext t
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [happ, h1, h1', Prod.fst_add, Prod.smul_fst, smul_eq_mul, path]
      ring
    · simp only [happ, Prod.snd_add, Prod.smul_snd, smul_eq_mul, path, PlanarArc.slideY, e₃]
      ring
    · simp [path]
  · funext t
    simp only [hlin, h2, h2', ← add_smul, sub_add_cancel, one_smul]

/-- The figure of a rebracketing of a row. -/
theorem figure_struct {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y)
    (h : (ends X).length = (ends Y).length) :
    (RibbonDiagramB.struct s : RibbonDiagramB C X Y).figure =
      ⨆ j, pathFigure 0 1 (PlanarArc.slideY (rowY X j) (rowY Y (Fin.cast h j)) (1 / 3))
        (rowEnd X j) := by
  have hX := length_places X
  have hY := length_places Y
  refine (iSup_mem_list_eq_iSup_fin (((places X).zip (places Y)).zip (ends X))
    (by rw [List.length_zip, List.length_zip, hX, hY, ← h, min_self, min_self])
    (fun z => (point z.2).tubeFigure (Block.slide z.1.1 z.1.2))).trans ?_
  refine iSup_congr fun j => ?_
  simp only [List.getElem_zip]
  exact tubeFigure_slide (X := X) (Y := Y) (List.getElem_mem _) (List.getElem_mem _) _

/-! ### Coupons between rebracketings -/

/-- The progress with which a leg of a coupon between two rebracketings slides from its point of
the outer row to its point of the inner row. -/
def slideStep (top : Bool) (s : ℝ) : ℝ :=
  if top then 1 - smoothStep (1 / 3) (2 / 3) ((4 * s - 1) / 3)
  else smoothStep (1 / 3) (2 / 3) (7 / 6 * s)

/-- The progress with which such a leg bends from its point of the inner row to the base of the
coupon. -/
def bendStep (top : Bool) (s : ℝ) : ℝ :=
  legStep top (if top then 4 * s else 7 * s - 6)

/-- The progress of the slide is smooth. -/
theorem contDiff_slideStep (top : Bool) : ContDiff ℝ ∞ (slideStep top) := by
  have h := contDiff_smoothStep (1 / 3) (2 / 3)
  unfold slideStep
  cases top <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

/-- The progress of the bend is smooth. -/
theorem contDiff_bendStep (top : Bool) : ContDiff ℝ ∞ (bendStep top) := by
  have h := contDiff_legStep top
  unfold bendStep
  cases top <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

/-- The progress of the slide lies between `0` and `1`. -/
theorem slideStep_mem (top : Bool) (s : ℝ) : slideStep top s ∈ Icc (0 : ℝ) 1 := by
  cases top
  · exact ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  · exact ⟨sub_nonneg.2 (smoothStep_le_one _ _ _), sub_le_self _ (smoothStep_nonneg _ _ _)⟩

section

variable {X X' Y Y' : FreeMonoidalCategory (C × Bool)}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A ribbon that slides to a leg below a coupon forms one leg with it. -/
theorem low_sup (y' y : ℝ) (z : C × Bool) :
    (pathFigure 0 1 (PlanarArc.slideY y' y (1 / 3)) z).map (squeeze false) ⊔
        ((pathFigure 0 (1 / 3) (fun s => (leg false y s).2.1) z).map (squeeze false)).map
          (squeeze true) =
      pathFigure 0 (7 / 12) (bend (slideStep false) (bendStep false) y' y) z := by
  have h₁ := PlanarArc.contDiff_slideY y' y (1 / 3)
  have h₂ : ContDiff ℝ ∞ fun s => (leg false y s).2.1 := (contDiff_leg false y).snd.fst
  rw [map_squeeze_pathFigure _ _ _ h₁, map_squeeze_pathFigure _ _ _ h₂,
    map_squeeze_pathFigure _ _ _ h₂]
  have e : ((level true + (level false + 0) / 2) / 2 : ℝ) = 1 / 2 := by norm_num [level]
  have e' : ((level true + (level false + 1 / 3) / 2) / 2 : ℝ) = 7 / 12 := by norm_num [level]
  have e₀ : ((level false + 0) / 2 : ℝ) = 0 := by norm_num [level]
  have e₁ : ((level false + 1) / 2 : ℝ) = 1 / 2 := by norm_num [level]
  rw [e, e', e₀, e₁]
  refine pathFigure_sup (c := 6 / 7) (by norm_num) (by norm_num) (by norm_num) h₁ h₂
    (contDiff_bend (contDiff_slideStep false) (contDiff_bendStep false) _ _)
    (fun s hs => ?_) (fun s hs => ?_) z
  · have h3 : bendStep false (6 / 7 * s) = 0 :=
      legStep_of_free false (by simp only [Bool.false_eq_true, if_false]; linarith [hs.2])
    have h4 : slideStep false (6 / 7 * s) = smoothStep (1 / 3) (2 / 3) s :=
      congrArg (smoothStep (1 / 3) (2 / 3)) (by ring)
    rw [bend, h3, h4, PlanarArc.slideY, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
    ring
  · have h3 : slideStep false (6 / 7 + (1 - 6 / 7) * s) = 1 :=
      smoothStep_of_ge (by norm_num) (by linarith [hs.1])
    have h4 : bendStep false (6 / 7 + (1 - 6 / 7) * s) = legStep false s :=
      congrArg (legStep false) (by simp only [Bool.false_eq_true, if_false]; ring)
    rw [bend, h3, h4, leg_apply]
    ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A leg above a coupon that continues by a sliding ribbon forms one leg with it. -/
theorem high_sup (y y' : ℝ) (z : C × Bool) :
    ((pathFigure (2 / 3) 1 (fun s => (leg true y s).2.1) z).map (squeeze false)).map
          (squeeze true) ⊔
        ((pathFigure 0 1 (PlanarArc.slideY y y' (1 / 3)) z).map (squeeze true)).map (squeeze true) =
      pathFigure (2 / 3) 1 (bend (slideStep true) (bendStep true) y' y) z := by
  have h₁ := PlanarArc.contDiff_slideY y y' (1 / 3)
  have h₂ : ContDiff ℝ ∞ fun s => (leg true y s).2.1 := (contDiff_leg true y).snd.fst
  rw [map_squeeze_pathFigure _ _ _ h₁, map_squeeze_pathFigure _ _ _ h₁,
    map_squeeze_pathFigure _ _ _ h₂, map_squeeze_pathFigure _ _ _ h₂]
  have e : ((level true + (level false + 2 / 3) / 2) / 2 : ℝ) = 2 / 3 := by norm_num [level]
  have e' : ((level true + (level false + 1) / 2) / 2 : ℝ) = 3 / 4 := by norm_num [level]
  have e₀ : ((level true + (level true + 0) / 2) / 2 : ℝ) = 3 / 4 := by norm_num [level]
  have e₁ : ((level true + (level true + 1) / 2) / 2 : ℝ) = 1 := by norm_num [level]
  rw [e, e', e₀, e₁]
  refine pathFigure_sup (c := 1 / 4) (by norm_num) (by norm_num) (by norm_num) h₂ h₁
    (contDiff_bend (contDiff_slideStep true) (contDiff_bendStep true) _ _)
    (fun s hs => ?_) (fun s hs => ?_) z
  · have h3 : slideStep true (1 / 4 * s) = 1 :=
      sub_eq_self.2 (smoothStep_of_le (by norm_num) (by linarith [hs.2]))
    have h4 : bendStep true (1 / 4 * s) = legStep true s :=
      congrArg (legStep true) (by simp only [if_true]; ring)
    rw [bend, h3, h4, leg_apply]
    ring
  · have h3 : bendStep true (1 / 4 + (1 - 1 / 4) * s) = 0 :=
      legStep_of_free true (by simp only [if_true]; linarith [hs.1])
    have h4 : slideStep true (1 / 4 + (1 - 1 / 4) * s) = 1 - smoothStep (1 / 3) (2 / 3) s :=
      congrArg (fun t => 1 - smoothStep (1 / 3) (2 / 3) t) (by ring)
    rw [bend, h3, h4, PlanarArc.slideY, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
    ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a coloured square under a map of space. -/
theorem map_square (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (κ : unitSquare → ℝ × ℝ × ℝ) (φ : Arrow C) :
    Figure.map h (∅, {(κ, φ)}) = (∅, {(h ∘ κ, φ)}) := by
  simp [Figure.map]

/-- A supremum over the numbers below `n` is a supremum over the numbers below `m = n`. -/
theorem iSup_fin_cast {α : Type*} [CompleteLattice α] {m n : ℕ} (h : m = n) (F : Fin n → α) :
    ⨆ j, F j = ⨆ j, F (Fin.cast h j) := by
  subst h
  rfl

/-- The figure of a coupon between two rebracketings is the figure of a coupon with longer
legs. -/
theorem figure_struct_coupon_struct (s : X' ⟶ X) (f : obj X ⟶ obj Y) (s' : Y ⟶ Y')
    (hX : (ends X').length = (ends X).length) (hY : (ends Y').length = (ends Y).length) :
    ((RibbonDiagramB.struct s).comp ((RibbonDiagramB.coupon X Y f).comp
      (RibbonDiagramB.struct s'))).figure =
      legsFigure (7 / 12) (2 / 3)
        (fun j => bend (slideStep false) (bendStep false) (rowY X' j) (rowY X (Fin.cast hX j)))
        (fun j => bend (slideStep true) (bendStep true) (rowY Y' j) (rowY Y (Fin.cast hY j)))
        (squeeze true ∘ squeeze false ∘ square)
        (Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) := by
  have eX : ∀ j, rowEnd X' j = rowEnd X (Fin.cast hX j) := fun j => by
    simp only [rowEnd, Fin.val_cast, ends_eq_of_hom s]
  have eY : ∀ j, rowEnd Y' j = rowEnd Y (Fin.cast hY j) := fun j => by
    simp only [rowEnd, Fin.val_cast, ends_eq_of_hom s']
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure, figure_coupon, figure_struct s hX,
    figure_struct s' hY.symm]
  simp only [legsFigure, Figure.map_sup, Figure.map_iSup, ← low_sup, ← high_sup, iSup_sup_eq,
    eX, eY]
  rw [iSup_fin_cast hX, iSup_fin_cast hY, iSup_fin_cast hY, map_square, map_square]
  have key : ∀ P Q R S T : Figure C, P ⊔ (Q ⊔ R ⊔ T ⊔ S) = P ⊔ Q ⊔ (R ⊔ S) ⊔ T :=
    fun P Q R S T => by ac_rfl
  exact key _ _ _ _ _

/-- The colour of a coupon between two rebracketings is the composite of its colour with their
values. -/
theorem arrow_rowMap (s : X' ⟶ X) (f : obj X ⟶ obj Y) (s' : Y ⟶ Y') :
    Arrow.mk ((rowIso X').hom ≫ (rowMap s ≫ f ≫ rowMap s') ≫ (rowIso Y').inv) =
      Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) := by
  have h₁ := rowIso_hom_comp_rowMap s
  have h₂ : rowMap s' ≫ (rowIso Y').inv = (rowIso Y).inv ≫
      eqToHom (congrArg tensorList (endObjs_eq_of_hom s')) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact rowIso_hom_comp_rowMap s'
  refine Eq.trans (congrArg Arrow.mk ?_) (Assembly.arrow_mk_eqToHom
    (congrArg tensorList (endObjs_eq_of_hom s)) (congrArg tensorList (endObjs_eq_of_hom s'))
    ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))
  rw [Category.assoc, Category.assoc, reassoc_of% h₁, h₂]
  simp only [Category.assoc]

/-- The position of a coupon that is drawn alone. -/
def alone (X Y : FreeMonoidalCategory (C × Bool)) : Layout X Y :=
  ⟨1 / 4, 1 / 2, 1 / 3, 1 / 3, fun j s => (leg false (rowY X j) s).2.1,
    fun j s => (leg true (rowY Y j) s).2.1⟩

/-- The position of a coupon that is drawn between two rebracketings. -/
def between (hX : (ends X').length = (ends X).length) (hY : (ends Y').length = (ends Y).length) :
    Layout X' Y' :=
  ⟨1 / 4, 1 / 2, 7 / 12, 1 / 12,
    fun j => bend (slideStep false) (bendStep false) (rowY X' j) (rowY X (Fin.cast hX j)),
    fun j => bend (slideStep true) (bendStep true) (rowY Y' j) (rowY Y (Fin.cast hY j))⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs of a coupon that is drawn alone form a system of legs. -/
theorem isLegs_leg (X : FreeMonoidalCategory (C × Bool)) (top : Bool) :
    IsLegs X top (1 / 4) (1 / 4 + 1 / 2) fun j s => (leg top (rowY X j) s).2.1 := by
  have hfree : ∀ᶠ s in 𝓝 (level top), legStep top s = 0 := by
    cases top
    · filter_upwards [Iio_mem_nhds (by simp [level] : level false < (1 / 3 : ℝ))] with s hs
      exact legStep_of_free false (le_of_lt hs)
    · filter_upwards [Ioi_mem_nhds (by norm_num [level] : (2 / 3 : ℝ) < level true)] with s hs
      exact legStep_of_free true (le_of_lt hs)
  have h := isLegs_bend (X := X) (X' := X) rfl top (contDiff_legStep top) (d := fun _ => 1)
    contDiff_const (fun s => ⟨legStep_nonneg top s, legStep_le_one top s⟩)
    (fun _ => ⟨zero_le_one, le_rfl⟩) hfree
    (legStep_of_attached top (by cases top <;> norm_num [level])) rfl
  refine (congrArg (IsLegs X top (1 / 4) (1 / 4 + 1 / 2)) ?_).mp h
  funext j s
  rw [bend, leg_apply]
  show _ = rowY X j + legStep top s * (1 / 4 - rowY X j / 2)
  simp only [Fin.cast_eq_self]
  ring

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The position of a coupon that is drawn alone is flat. -/
theorem isFlat_alone (X Y : FreeMonoidalCategory (C × Bool)) : (alone X Y).IsFlat := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, isLegs_leg X false, isLegs_leg Y true⟩ <;> norm_num [alone]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The position of a coupon that is drawn between two rebracketings is flat. -/
theorem isFlat_between (hX : (ends X').length = (ends X).length)
    (hY : (ends Y').length = (ends Y).length) : (between hX hY).IsFlat := by
  have h : ∀ top s, bendStep top s ∈ Icc (0 : ℝ) 1 := fun top s =>
    ⟨legStep_nonneg top _, legStep_le_one top _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    isLegs_bend hX false (contDiff_slideStep false) (contDiff_bendStep false)
      (slideStep_mem false) (h false) ?_ (smoothStep_of_ge (by norm_num) ?_)
      (legStep_of_attached false ?_),
    isLegs_bend hY true (contDiff_slideStep true) (contDiff_bendStep true)
      (slideStep_mem true) (h true) ?_ (sub_eq_self.2 (smoothStep_of_le (by norm_num) ?_))
      (legStep_of_attached true ?_)⟩
  iterate 6 norm_num [between]
  · filter_upwards [Iio_mem_nhds (by norm_num [level] : level false < (2 / 7 : ℝ))] with s hs
    exact smoothStep_of_le (by norm_num) (by linarith [mem_Iio.1 hs])
  · norm_num [level]
  · norm_num [level]
  · filter_upwards [Ioi_mem_nhds (by norm_num [level] : (3 / 4 : ℝ) < level true)] with s hs
    exact sub_eq_zero.2 (smoothStep_of_ge (by norm_num) (by linarith [mem_Ioi.1 hs])).symm
  · norm_num [level]
  · norm_num [level]

/-- **Coupons absorb rebracketings.**  A diagram that draws a coupon between two rebracketings of
its rows can be deformed into a diagram that draws one coupon, whose colour is composed with the
values of the rebracketings. -/
theorem isDeformableTo_coupon (s : X' ⟶ X) (f : obj X ⟶ obj Y) (s' : Y ⟶ Y')
    {D D' : Diagram (boundary X') (boundary Y')}
    (hD : D.figure = ((RibbonDiagramB.struct s).comp ((RibbonDiagramB.coupon X Y f).comp
      (RibbonDiagramB.struct s'))).figure)
    (hD' : D'.figure = (RibbonDiagramB.coupon X' Y' (rowMap s ≫ f ≫ rowMap s')).figure) :
    D.IsDeformableTo D' := by
  have hX := congrArg List.length (ends_eq_of_hom s)
  have hY := congrArg List.length (ends_eq_of_hom s').symm
  set g : obj X' ⟶ obj Y' := rowMap s ≫ f ≫ rowMap s' with hg
  have h₁ : D.figure = ((isFlat_between hX hY).assembly g).diagram.figure := by
    have e : squeeze true ∘ squeeze false ∘ square =
        flatPlaque (1 / 2, 1 / 4, 7 / 12) (1 / 2) (1 / 12) := by
      funext q
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show 1 / 4 + q.1 / 2 = 1 / 4 + 1 / 2 * q.1
        ring
      · show (level true + (level false + (1 / 3 + q.2 / 3)) / 2) / 2 = 7 / 12 + 1 / 12 * q.2
        simp only [level, if_true, Bool.false_eq_true, if_false]
        ring
    rw [hD, figure_struct_coupon_struct s f s' hX hY, Layout.IsFlat.figure_diagram, hg,
      arrow_rowMap, e, (by norm_num : (2 / 3 : ℝ) = 7 / 12 + 1 / 12)]
    rfl
  have h₂ : D'.figure = ((isFlat_alone X' Y').assembly g).diagram.figure := by
    rw [hD', figure_coupon, Layout.IsFlat.figure_diagram, square_eq_flatPlaque,
      (by norm_num : (2 / 3 : ℝ) = 1 / 3 + 1 / 3)]
    rfl
  have h₃ : ((isFlat_between hX hY).assembly g).diagram.IsDeformableTo
      ((isFlat_alone X' Y').assembly g).diagram :=
    Relation.EqvGen.rel _ _ (Or.inr ((isFlat_between hX hY).isDeformationStep
      (isFlat_alone X' Y') g))
  exact (Diagram.isDeformableTo_of_figure_eq h₁).trans
    (h₃.trans (Diagram.isDeformableTo_of_figure_eq h₂.symm))

end

end FurtherNotions.CouponLegs
