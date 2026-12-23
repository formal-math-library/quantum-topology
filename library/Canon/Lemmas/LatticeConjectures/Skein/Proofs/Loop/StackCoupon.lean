/-
The coupon of a vertex and the feet of its legs as a diagram in the box of the vertex.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.UprightCoupon
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutTurns
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.ArchCurves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackColumn
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.VertexRow
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.Eval.Centred
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# The coupon of a vertex in the box of a stack profile

The lower right quarter of the box of a vertex holds the square of the vertex and the legs from
it up to the height `25 / 32`. Read in that quarter they form a diagram with one upright coupon,
whose value is the colour of the coupon.

## Main definitions

* `LatticeConjectures.Skein.StackProfile.couponRow`,
  `LatticeConjectures.Skein.StackProfile.couponLevel`,
  `LatticeConjectures.Skein.StackProfile.footLevel`: the coordinates of the square and the legs.
* `LatticeConjectures.Skein.ThickGraph.couponBoundary`: the feet of the legs on the top of the
  quarter.
* `LatticeConjectures.Skein.ThickGraph.couponStack`: the diagram.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_couponStack`: the diagram, its figure in space
  and its value.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Filter RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- The bend of the width of a square, cut off outside a neighbourhood of the unit interval. -/
def widthBend (x : ℝ) : ℝ :=
  bend (2 * x - 1) * (RibbonGraphB.smoothStep (-(1 / 8)) (-(1 / 16)) x *
    (1 - RibbonGraphB.smoothStep (17 / 16) (9 / 8) x))

/-- The cut bend is smooth. -/
theorem contDiff_widthBend : ContDiff ℝ ∞ widthBend :=
  (contDiff_bend.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    ((RibbonGraphB.contDiff_smoothStep _ _).mul
      (contDiff_const.sub (RibbonGraphB.contDiff_smoothStep _ _)))

/-- Round the unit interval the cut bend is the bend. -/
theorem widthBend_eq {x : ℝ} (hx : x ∈ Icc (-(1 / 16) : ℝ) (17 / 16)) :
    widthBend x = bend (2 * x - 1) := by
  rw [widthBend, RibbonGraphB.smoothStep_of_ge (by norm_num) hx.1,
    RibbonGraphB.smoothStep_of_le (by norm_num) hx.2]
  ring

/-- The cut bend has absolute value at most `9 / 8`. -/
theorem abs_widthBend_le (x : ℝ) : |widthBend x| ≤ 9 / 8 := by
  rcases le_or_gt x (-(1 / 8)) with h | h
  · rw [widthBend, RibbonGraphB.smoothStep_of_le (by norm_num) h]; norm_num
  rcases le_or_gt (9 / 8) x with h' | h'
  · rw [widthBend, RibbonGraphB.smoothStep_of_ge (a := 17 / 16) (by norm_num) h']; norm_num
  have hb : |bend (2 * x - 1)| ≤ 9 / 8 := by
    rw [bend, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> nlinarith
  rw [widthBend, abs_mul]
  have h1 := RibbonGraphB.smoothStep_nonneg (-(1 / 8)) (-(1 / 16)) x
  have h2 := RibbonGraphB.smoothStep_le_one (-(1 / 8)) (-(1 / 16)) x
  have h3 := RibbonGraphB.smoothStep_nonneg (17 / 16) (9 / 8) x
  have h4 := RibbonGraphB.smoothStep_le_one (17 / 16) (9 / 8) x
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by nlinarith, by nlinarith⟩)).trans hb

/-- The velocity of the bend of the width is positive on the unit interval. -/
theorem exists_hasDerivAt_widthBend {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ δ > (0 : ℝ), HasDerivAt widthBend δ x := by
  obtain ⟨δ, hδ, h⟩ := exists_hasDerivAt_bend_affine hx
  refine ⟨δ, hδ, h.congr_of_eventuallyEq ?_⟩
  filter_upwards [Icc_mem_nhds (show -(1 / 16) < x by linarith [hx.1])
    (show x < 17 / 16 by linarith [hx.2])] with y hy
  exact widthBend_eq hy

namespace StackProfile

variable (K : StackProfile)

/-- The coordinate along the row is smooth on its range, with the reciprocal velocity. -/
theorem hasDerivAt_rowAt {x : ℝ} (hx : x ∈ range K.across) :
    ContDiffAt ℝ ∞ K.rowAt x ∧ HasDerivAt K.rowAt (deriv K.across (K.rowAt x))⁻¹ x := by
  set f : ℝ → ℝ × ℝ × ℝ := fun x => (x, K.upright 0, depthPlace 0)
  have hf : ContDiff ℝ ∞ f := contDiff_id.prodMk contDiff_const
  have hmem : f x ∈ range K.coords := by
    obtain ⟨r, rfl⟩ := hx
    exact ⟨(0, r, 0), rfl⟩
  have hsm : ContDiffAt ℝ ∞ K.rowAt x :=
    ((K.contDiffOn_back.2.contDiffAt (K.contDiffOn_back.1.mem_nhds hmem)).comp x
      hf.contDiffAt).snd.fst
  have hev : ∀ᶠ y in 𝓝 x, K.across (K.rowAt y) = y := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      (K.contDiffOn_back.1.mem_nhds hmem)] with y hy
    obtain ⟨p, hp⟩ := hy
    exact K.across_rowAt ⟨p.2.1, congrArg Prod.fst hp⟩
  have hd := (hsm.differentiableAt (by simp)).hasDerivAt
  have h1 := ((K.contDiff_across.differentiable (by simp)) (K.rowAt x)).hasDerivAt.comp x hd
  have h2 := (h1.congr_of_eventuallyEq (hev.mono fun y hy => hy.symm)).unique (hasDerivAt_id x)
  refine ⟨hsm, ?_⟩
  rwa [← eq_inv_of_mul_eq_one_right h2]

/-- The place along the row of a width of the square, in the right quarter. -/
def couponRow (x : ℝ) : ℝ :=
  2 * K.rowAt (29 / 25 * widthBend x) - 1

/-- The level of a height of the square, in the lower quarter. -/
def couponLevel (y : ℝ) : ℝ :=
  4 * K.heightAt (1 / 2 + 1 / 4 * bend (2 * y - 1))

/-- The level of a parameter of a leg, in the lower quarter. -/
def footLevel (s : ℝ) : ℝ :=
  4 * K.heightAt (49 / 64 + 1 / 64 * bend (2 * s - 1))

/-- The places of a square and of the legs lie in the range of the row. -/
theorem mem_range_width (x : ℝ) : 29 / 25 * widthBend x ∈ range K.across := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_widthBend_le x)
  exact K.mem_range_across ⟨by linarith, by linarith⟩

/-- The heights of a square and of the legs lie in the range of the height. -/
theorem mem_range_levels (hK : 1 ≤ K.upright 1) (y : ℝ) :
    1 / 2 + 1 / 4 * bend (2 * y - 1) ∈ range K.upright ∧
      49 / 64 + 1 / 64 * bend (2 * y - 1) ∈ range K.upright := by
  obtain ⟨h1, h2⟩ := bend_mem (2 * y - 1)
  constructor <;> exact K.mem_range_upright ⟨by linarith, by linarith⟩

/-- A place of the right half of the row, in its quarter. -/
theorem twice_rowAt_mem {x : ℝ} (hx : x ∈ Ioo (-(39 / 32) : ℝ) (11 / 8)) :
    2 * K.rowAt x - 1 ∈ Ioo (0 : ℝ) 1 := by
  have hr : x ∈ range K.across := K.mem_range_across ⟨by linarith [hx.1], hx.2.le⟩
  have hA := strictMono_of_deriv_pos K.deriv_across_pos
  have h0 : 1 / 2 < K.rowAt x :=
    hA.lt_iff_lt.1 (by rw [K.across_rowAt hr, K.across_half]; exact hx.1)
  have h1 : K.rowAt x < 1 :=
    hA.lt_iff_lt.1 (by rw [K.across_rowAt hr, K.across_one]; exact hx.2)
  constructor <;> linarith

/-- A height of the lower quarter, in that quarter. -/
theorem four_heightAt_le (hK : 1 ≤ K.upright 1) {y : ℝ} (hy : y ∈ Ioc (0 : ℝ) (25 / 32)) :
    4 * K.heightAt y ∈ Ioc (0 : ℝ) 1 ∧ (y < 25 / 32 → 4 * K.heightAt y < 1) := by
  have hr : y ∈ range K.upright := K.mem_range_upright ⟨hy.1.le, by linarith [hy.2]⟩
  have hU := strictMono_of_deriv_pos K.deriv_upright_pos
  have h0 : 0 < K.heightAt y :=
    hU.lt_iff_lt.1 (by rw [K.upright_heightAt hr, K.upright_zero]; exact hy.1)
  have h1 : K.heightAt y ≤ 1 / 4 :=
    hU.le_iff_le.1 (by rw [K.upright_heightAt hr, K.upright_quarter]; exact hy.2)
  refine ⟨⟨by linarith, by linarith⟩, fun h => ?_⟩
  have : K.heightAt y < 1 / 4 :=
    hU.lt_iff_lt.1 (by rw [K.upright_heightAt hr, K.upright_quarter]; exact h)
  linarith

/-- The coordinates of the square and of the legs are smooth. -/
theorem contDiff_couponRow : ContDiff ℝ ∞ K.couponRow :=
  (contDiff_const.mul (contDiff_iff_contDiffAt.2 fun x =>
    (K.hasDerivAt_rowAt (K.mem_range_width x)).1.comp x
      (contDiff_const.mul contDiff_widthBend).contDiffAt)).sub contDiff_const

/-- The levels of the square and of the legs are smooth. -/
theorem contDiff_levels (hK : 1 ≤ K.upright 1) :
    ContDiff ℝ ∞ K.couponLevel ∧ ContDiff ℝ ∞ K.footLevel := by
  have hb : ContDiff ℝ ∞ fun y : ℝ => bend (2 * y - 1) :=
    contDiff_bend.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ⟨contDiff_const.mul (contDiff_iff_contDiffAt.2 fun y =>
      ContDiffAt.comp (g := K.heightAt) (f := fun y : ℝ => 1 / 2 + 1 / 4 * bend (2 * y - 1)) y
        (K.contDiffAt_heightAt (K.mem_range_levels hK y).1).1
        (contDiff_const.add (contDiff_const.mul hb)).contDiffAt),
    contDiff_const.mul (contDiff_iff_contDiffAt.2 fun y =>
      ContDiffAt.comp (g := K.heightAt) (f := fun y : ℝ => 49 / 64 + 1 / 64 * bend (2 * y - 1)) y
        (K.contDiffAt_heightAt (K.mem_range_levels hK y).2).1
        (contDiff_const.add (contDiff_const.mul hb)).contDiffAt)⟩

/-- On the unit interval the coordinates grow. -/
theorem exists_hasDerivAt_coupon (hK : 1 ≤ K.upright 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∃ δ > (0 : ℝ), HasDerivAt K.couponRow δ x) ∧
      (∃ δ > (0 : ℝ), HasDerivAt K.couponLevel δ x) ∧
      ∃ δ > (0 : ℝ), HasDerivAt K.footLevel δ x := by
  obtain ⟨a, ha, ha'⟩ := exists_hasDerivAt_widthBend hx
  obtain ⟨b, hb, hb'⟩ := exists_hasDerivAt_bend_affine hx
  have hA := K.deriv_across_pos
  have hU := K.deriv_upright_pos
  have h1 : HasDerivAt K.couponRow
      (2 * ((deriv K.across (K.rowAt (29 / 25 * widthBend x)))⁻¹ * (29 / 25 * a))) x :=
    ((HasDerivAt.comp (h₂ := K.rowAt) x (K.hasDerivAt_rowAt (K.mem_range_width x)).2
      (ha'.const_mul (29 / 25))).const_mul 2).sub_const 1
  have h2 : HasDerivAt K.couponLevel
      (4 * ((deriv K.upright (K.heightAt (1 / 2 + 1 / 4 * bend (2 * x - 1))))⁻¹ *
        (1 / 4 * b))) x :=
    (HasDerivAt.comp (h₂ := K.heightAt) x (K.hasDerivAt_heightAt (K.mem_range_levels hK x).1)
      ((hb'.const_mul (1 / 4)).const_add (1 / 2))).const_mul 4
  have h3 : HasDerivAt K.footLevel
      (4 * ((deriv K.upright (K.heightAt (49 / 64 + 1 / 64 * bend (2 * x - 1))))⁻¹ *
        (1 / 64 * b))) x :=
    (HasDerivAt.comp (h₂ := K.heightAt) x (K.hasDerivAt_heightAt (K.mem_range_levels hK x).2)
      ((hb'.const_mul (1 / 64)).const_add (49 / 64))).const_mul 4
  refine ⟨⟨_, ?_, h1⟩, ⟨_, ?_, h2⟩, ⟨_, ?_, h3⟩⟩
  · have := hA (K.rowAt (29 / 25 * widthBend x))
    positivity
  · have := hU (K.heightAt (1 / 2 + 1 / 4 * bend (2 * x - 1)))
    positivity
  · have := hU (K.heightAt (49 / 64 + 1 / 64 * bend (2 * x - 1)))
    positivity

/-- On the unit interval the coordinates are strictly increasing. -/
theorem strictMonoOn_coupon (hK : 1 ≤ K.upright 1) :
    StrictMonoOn K.couponRow (Icc 0 1) ∧ StrictMonoOn K.couponLevel (Icc 0 1) ∧
      StrictMonoOn K.footLevel (Icc 0 1) := by
  have key : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      (∀ x ∈ Icc (0 : ℝ) 1, ∃ δ > (0 : ℝ), HasDerivAt f δ x) →
      StrictMonoOn f (Icc 0 1) :=
    fun hf h => strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.continuous.continuousOn fun x hx => by
      obtain ⟨δ, hδ, hd⟩ := h x (interior_subset hx)
      rwa [hd.deriv]
  exact ⟨key K.contDiff_couponRow fun x hx => (K.exists_hasDerivAt_coupon hK hx).1,
    key (K.contDiff_levels hK).1 fun x hx => (K.exists_hasDerivAt_coupon hK hx).2.1,
    key (K.contDiff_levels hK).2 fun x hx => (K.exists_hasDerivAt_coupon hK hx).2.2⟩

/-- The differential of the square in the quarter. -/
theorem exists_hasFDerivAt_plaque (hK : 1 ≤ K.upright 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ),
      HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), K.couponRow q.1, K.couponLevel q.2))
        (ContinuousLinearMap.prod 0 ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (b • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
  obtain ⟨⟨a, ha, ha'⟩, -, -⟩ := K.exists_hasDerivAt_coupon hK hq.1
  obtain ⟨-, ⟨b, hb, hb'⟩, -⟩ := K.exists_hasDerivAt_coupon hK hq.2
  refine ⟨a, ha, b, hb, ?_⟩
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => K.couponRow q.1)
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    ha'.comp_hasFDerivAt (f := Prod.fst) q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => K.couponLevel q.2)
      (b • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hb'.comp_hasFDerivAt (f := Prod.snd) q hasFDerivAt_snd
  exact (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (h1.prodMk h2)

/-- The legs start on the square and end on the top of the quarter. -/
theorem coupon_levels : K.couponLevel 1 = K.footLevel 0 ∧ K.footLevel 1 = 1 := by
  refine ⟨?_, ?_⟩
  · norm_num [couponLevel, footLevel, bend]
  · rw [footLevel, show 49 / 64 + 1 / 64 * bend (2 * 1 - 1) = K.upright (1 / 4) by
      rw [K.upright_quarter]; norm_num [bend], K.heightAt_upright]
    norm_num

/-- The square lies below the top of the quarter, the legs up to it. -/
theorem coupon_mem (hK : 1 ≤ K.upright 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    K.couponRow x ∈ Ioo (0 : ℝ) 1 ∧ K.couponLevel x ∈ Ioo (0 : ℝ) 1 ∧
      K.footLevel x ∈ Ioc (0 : ℝ) 1 ∧ (x ≠ 1 → K.footLevel x < 1) := by
  have hb := strictMonoOn_bend.monotoneOn
  have hb1 : bend 1 = 1 := by norm_num [bend]
  have hb0 : bend (-1) = -1 := by norm_num [bend]
  have hm : 2 * x - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1 := hb1 ▸ hb hm (right_mem_Icc.2 (by norm_num)) hm.2
  have h0 := hb0 ▸ hb (left_mem_Icc.2 (by norm_num)) hm hm.1
  refine ⟨?_, ?_, ?_, fun hne => ?_⟩
  · refine K.twice_rowAt_mem ?_
    rw [widthBend_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    constructor <;> linarith
  · have h := K.four_heightAt_le hK (y := 1 / 2 + 1 / 4 * bend (2 * x - 1))
      ⟨by linarith, by linarith⟩
    exact ⟨h.1.1, h.2 (by linarith)⟩
  · exact (K.four_heightAt_le hK (y := 49 / 64 + 1 / 64 * bend (2 * x - 1))
      ⟨by linarith, by linarith⟩).1
  · calc K.footLevel x < K.footLevel 1 :=
          (K.strictMonoOn_coupon hK).2.2 hx (right_mem_Icc.2 zero_le_one)
            (lt_of_le_of_ne hx.2 hne)
      _ = 1 := K.coupon_levels.2

universe u v w

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- The plane of the vertex in the lower right quarter of its box, and the derivative of the box
across it. -/
theorem fderiv_stackBox_quarter (v : V) {x y r h : ℝ} (hx : K.across r = x)
    (hy : K.upright h = y) :
    K.stackBox G v (1 / 2, r, h) = G.vertexMap v (x, y, 0) ∧
      fderiv ℝ (K.stackBox G v ∘ fun p : ℝ × ℝ × ℝ => (p.1, (1 + p.2.1) / 2, p.2.2 / 4))
          (1 / 2, 2 * r - 1, 4 * h) (1, 0, 0) =
        deriv depthPlace (1 / 2) • fderiv ℝ (G.vertexMap v) (x, y, 0) (0, 0, 1) := by
  refine ⟨by simp [stackBox, coords, hx, hy, ← depthPlace_half], ?_⟩
  set Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    K.stackBox G v ∘ fun p => (p.1, (1 + p.2.1) / 2, p.2.2 / 4) with hQ
  have hQd : Differentiable ℝ Q :=
    ((contDiffOn_univ.1 (K.isPositiveMap_stackBox G v).contDiffOn).differentiable
      (by simp)).comp (by fun_prop)
  have hline : HasDerivAt (fun d : ℝ => ((d, 2 * r - 1, 4 * h) : ℝ × ℝ × ℝ)) (1, 0, 0)
      (1 / 2) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h1 := (hQd (1 / 2, 2 * r - 1, 4 * h)).hasFDerivAt.comp_hasDerivAt (1 / 2) hline
  obtain ⟨c, -, hc⟩ := hasDerivAt_depthPlace (1 / 2)
  have hl : HasDerivAt (fun d : ℝ => ((x, y, depthPlace d) : ℝ × ℝ × ℝ)) (c • (0, 0, 1))
      (1 / 2) :=
    ((hasDerivAt_const _ x).prodMk ((hasDerivAt_const _ y).prodMk hc)).congr_deriv (by simp)
  have hdom : K.coords (1 / 2, r, h) = (x, y, depthPlace (1 / 2)) := by simp [coords, hx, hy]
  have hm : DifferentiableAt ℝ (G.vertexMap v) (x, y, depthPlace (1 / 2)) :=
    ((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
      (hdom ▸ vertexCoreDom_subset (K.coords_mem _)))).differentiableAt (by simp)
  have h2 := hm.hasFDerivAt.comp_hasDerivAt (1 / 2 : ℝ) hl
  have hfun : Q ∘ (fun d : ℝ => ((d, 2 * r - 1, 4 * h) : ℝ × ℝ × ℝ)) =
      G.vertexMap v ∘ fun d => (x, y, depthPlace d) := funext fun d => by
    simp [hQ, stackBox, coords, hx, hy]
  rw [hfun] at h1
  rw [h1.unique h2, hc.deriv, map_smul, depthPlace_half]

end StackProfile

namespace ThickGraph

universe u v w

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ) (K : StackProfile)
  {C : Type w}

/-- The feet of the legs of a vertex on the top of the quarter. -/
def couponBoundary (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C) (v : V) :
    Boundary C where
  pts := range fun d : {d : D // Γ.vert d = v} =>
    ((1 / 2, 2 * K.rowAt (legPosition Γ G.base d.1) - 1), (1, 0), (G.legEnd up col d.1).1,
      (G.legEnd up col d.1).2)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨d, rfl⟩
    obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base d.1
    exact ⟨by norm_num, K.twice_rowAt_mem ⟨by linarith, by linarith⟩⟩
  framing_ne_zero := by
    rintro _ ⟨d, rfl⟩
    simp [Prod.ext_iff]
  position_injective := by
    rintro _ ⟨d, rfl⟩ _ ⟨d', rfl⟩ h
    obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base d.1
    obtain ⟨h1', h2'⟩ := legPosition_mem Γ G.base d'.1
    simp only [Prod.mk.injEq, true_and] at h
    have he : K.rowAt (legPosition Γ G.base d.1) = K.rowAt (legPosition Γ G.base d'.1) := by
      linarith
    have hpos := congrArg K.across he
    rw [K.across_rowAt (K.mem_range_across ⟨by linarith, by linarith⟩),
      K.across_rowAt (K.mem_range_across ⟨by linarith, by linarith⟩)] at hpos
    rw [Subtype.ext (G.legPosition_inj hΓ (d.2.trans d'.2.symm) hpos)]

/-- The feet of the legs are centred. -/
theorem isCentred_couponBoundary (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C) (v : V) :
    (G.couponBoundary K hΓ up col v).IsCentred := by
  rintro _ ⟨d, rfl⟩
  exact ⟨rfl, rfl⟩

/-- The darts of a vertex are its three legs, over the marked points of the square. -/
theorem legDart_spec (hΓ : Γ.IsTrivalent) (v : V) :
    (∀ i, Γ.vert (G.legDart v i) = v) ∧
      (∀ d, Γ.vert d = v → ∃ i, G.legDart v i = d) ∧
      Function.Injective (G.legDart v) ∧
      ∀ i, 29 / 25 * widthBend (![1 / 10, 1 / 2, 9 / 10] i) =
        legPosition Γ G.base (G.legDart v i) := by
  refine ⟨vert_legDart v, fun d hd => hd ▸ exists_legDart hΓ d, fun i j hij => ?_, fun i => ?_⟩
  · have h := congrArg (legPosition Γ G.base) hij
    rw [legPosition_legDart hΓ, legPosition_legDart hΓ] at h
    fin_cases i <;> fin_cases j <;> simp [legColumn] at h ⊢ <;> norm_num at h
  · rw [legPosition_legDart hΓ]
    fin_cases i <;>
      (rw [widthBend_eq (by norm_num)]; norm_num [bend, legColumn])

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (hΓ : Γ.IsTrivalent) (up : E → Bool) (col : E → C) (v : V)

/-- The graph of a coupon with three legs on its top. -/
abbrev footGraph : RibbonGraphB where
  ribbons := 3
  coupons := 1
  dir i := (G.legEnd up col (G.legDart v i)).2
  annular _ := false
  legs _ top := bif top then [(0, false), (1, false), (2, false)] else []
  legs_nodup _ top := by cases top <;> simp
  legs_disjoint c top c' top' hne := by
    obtain rfl : c = c' := Subsingleton.elim c c'
    cases top <;> cases top' <;> simp at hne ⊢
  annular_not_leg _ _ _ _ h := by simp at h

/-- The top of the coupon carries the object of the vertex. -/
theorem baseColour_footGraph (c : Fin (G.footGraph up col v).coupons) :
    G.coupColour up col v = (G.footGraph up col v).baseColour
      (fun i => col (Γ.edge (G.legDart v i))) c true := by
  rw [← G.obj_vertexRow up col v, vertexRow, obj_listRow, List.map_map]
  simp only [baseColour, footGraph, cond_true, legDarts, List.map_cons, List.map_nil]
  congr 1
  have key : ∀ a : C × Bool,
      signedObj a = if ((false == a.2) == false) then a.1 else a.1ᘁ := by
    rintro ⟨X, _ | _⟩ <;> rfl
  simp only [Function.comp_apply, key]
  rfl

include hΓ in
omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The feet of the legs stand on the coupon at a tenth, a half and nine tenths of its top. -/
theorem isLegAt_couponFoot (hK : 1 ≤ K.upright 1) (i : Fin 3) :
    IsLegAt (fun s => ((1 / 2 : ℝ), 2 * K.rowAt (legPosition Γ G.base (G.legDart v i)) - 1,
        K.footLevel s)) (fun _ => (1, 0, 0))
      (fun q : ℝ × ℝ => ((1 / 2 : ℝ), K.couponRow q.1, K.couponLevel q.2))
      false true (![1 / 10, 1 / 2, 9 / 10] i) := by
  obtain ⟨-, -, -, hw⟩ := G.legDart_spec hΓ v
  have hx : ![(1 / 10 : ℝ), 1 / 2, 9 / 10] i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i <;> norm_num
  have hrow : K.couponRow (![1 / 10, 1 / 2, 9 / 10] i) =
      2 * K.rowAt (legPosition Γ G.base (G.legDart v i)) - 1 := by
    rw [StackProfile.couponRow, hw]
  obtain ⟨-, -, ε, hε, he⟩ :=
    K.exists_hasDerivAt_coupon hK (x := level false) (by simp [level])
  obtain ⟨δ', hδ', δ, hδ, hp⟩ := K.exists_hasFDerivAt_plaque hK
    (q := (![(1 / 10 : ℝ), 1 / 2, 9 / 10] i, level true)) ⟨hx, by simp [level]⟩
  refine ⟨?_, ⟨0, ε / δ, by positivity, ?_⟩, ?_⟩
  · simp only [level, Bool.false_eq_true, if_false, if_true, hrow, K.coupon_levels.1]
  · rw [((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk he)).deriv, hp.fderiv]
    simp [outward, Prod.ext_iff]
    field_simp
  · simp only [hp.fderiv]
    simp only [det3, ContinuousLinearMap.prod_apply, zero_apply, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul, mul_one, ContinuousLinearMap.coe_snd', mul_zero,
      sub_self, zero_sub, mul_neg, sub_neg_eq_add, zero_add, add_zero]
    positivity

/-- **The coupon of a vertex and the feet of its legs** in the lower right quarter of its box. -/
def couponStack (hK : 1 ≤ K.upright 1) (φ : 𝟙_ C ⟶ G.coupColour up col v) :
    Diagram Boundary.empty (G.couponBoundary K hΓ up col v) where
  graph := G.footGraph up col v
  colouring :=
    { ribbon := fun i => col (Γ.edge (G.legDart v i))
      coupon := fun c => φ ≫ eqToHom (G.baseColour_footGraph up col v c) }
  strand i s := (1 / 2, 2 * K.rowAt (legPosition Γ G.base (G.legDart v i)) - 1, K.footLevel s)
  framing _ _ := (1, 0, 0)
  plaque _ q := (1 / 2, K.couponRow q.1, K.couponLevel q.2)
  boundary_covered top a ha := by
    cases top
    · exact absurd ha (notMem_empty a)
    obtain ⟨d, rfl⟩ := ha
    obtain ⟨i, hi⟩ := (G.legDart_spec hΓ v).2.1 d.1 d.2
    refine ⟨(i, true), ⟨rfl, fun c t => by cases t <;> simp⟩, ?_⟩
    simp [level, hi, K.coupon_levels.2]
  plaque_upward c q hq := by
    obtain ⟨a, ha, b, hb, hp⟩ := K.exists_hasFDerivAt_plaque hK hq
    rw [hp.fderiv]
    simpa using hb
  strand_contDiff i :=
    contDiff_const.prodMk (contDiff_const.prodMk (K.contDiff_levels hK).2)
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ :=
    contDiff_const.prodMk ((K.contDiff_couponRow.comp contDiff_fst).prodMk
      ((K.contDiff_levels hK).1.comp contDiff_snd))
  framing_independent i s hs := by
    obtain ⟨-, -, δ, hδ, h⟩ := K.exists_hasDerivAt_coupon hK hs
    rw [((hasDerivAt_const s _).prodMk ((hasDerivAt_const s _).prodMk h)).deriv,
      LinearIndependent.pair_iff]
    intro a b hab
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, zero_add, add_zero,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hδ.ne', or_false, true_and] at hab
    exact ⟨hab.2, hab.1⟩
  plaque_immersion c q hq := by
    obtain ⟨a, ha, b, hb, hp⟩ := K.exists_hasFDerivAt_plaque hK hq
    rw [hp.fderiv]
    intro x y hxy
    simpa [Prod.ext_iff, ha.ne', hb.ne'] using hxy
  annular_periodic r h := by simp at h
  strand_injective i j s s' hs hs' h := by
    simp only [Prod.mk.injEq, true_and] at h
    obtain ⟨hv, -, hinj, -⟩ := G.legDart_spec hΓ v
    refine ⟨hinj (G.legPosition_inj hΓ ((hv i).trans (hv j).symm) ?_),
      Or.inl ((K.strictMonoOn_coupon hK).2.2.injOn hs hs' h.2)⟩
    obtain ⟨a1, a2⟩ := legPosition_mem Γ G.base (G.legDart v i)
    obtain ⟨b1, b2⟩ := legPosition_mem Γ G.base (G.legDart v j)
    rw [← K.across_rowAt (x := legPosition Γ G.base (G.legDart v i))
        (K.mem_range_across ⟨by linarith, by linarith⟩),
      ← K.across_rowAt (x := legPosition Γ G.base (G.legDart v j))
        (K.mem_range_across ⟨by linarith, by linarith⟩)]
    congr 1
    linarith [h.1]
  plaque_injective c c' q q' hq hq' h := by
    simp only [Prod.mk.injEq, true_and] at h
    exact ⟨Subsingleton.elim c c', Prod.ext ((K.strictMonoOn_coupon hK).1.injOn hq.1 hq'.1 h.1)
      ((K.strictMonoOn_coupon hK).2.1.injOn hq.2 hq'.2 h.2)⟩
  strand_plaque i c s q hs hq h := by
    simp only [Prod.mk.injEq, true_and] at h
    obtain ⟨-, hl, hf⟩ := K.strictMonoOn_coupon hK
    have a1 := hf.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1
    have a2 := hl.monotoneOn hq.2 (right_mem_Icc.2 zero_le_one) hq.2.2
    rw [K.coupon_levels.1] at a2
    refine ⟨false, true, by fin_cases i <;> simp, ?_, ?_⟩
    · exact hf.injOn hs (by simp [level]) (by simp only [level]; norm_num; linarith [h.2])
    · exact hl.injOn hq.2 (by simp [level])
        (by simp only [level]; norm_num; linarith [h.2, K.coupon_levels.1])
  legs_attached c top := by
    cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    have key : ∀ (i : Fin 3) (x : ℝ), x = ![1 / 10, 1 / 2, 9 / 10] i → IsLegAt _ _ _ false true x :=
      fun i _ h => h ▸ G.isLegAt_couponFoot K hΓ v hK i
    refine ⟨[1 / 10, 1 / 2, 9 / 10], by simp [List.sortedLT_iff_pairwise]; norm_num,
      by simp; norm_num, ?_⟩
    exact .cons (key 0 _ rfl) (.cons (key 1 _ rfl) (.cons (key 2 _ rfl) .nil))
  strand_mem_openCube i s hs hfree := by
    have hne : s ≠ 1 := by
      simpa [level] using hfree true ⟨rfl, fun c t => by cases t <;> simp⟩
    obtain ⟨-, -, h3, h4⟩ := K.coupon_mem hK hs
    obtain ⟨a1, a2⟩ := legPosition_mem Γ G.base (G.legDart v i)
    exact ⟨⟨by norm_num, K.twice_rowAt_mem ⟨by linarith, by linarith⟩⟩, h3.1, h4 hne⟩
  plaque_mem_openCube c q hq :=
    ⟨⟨by norm_num, (K.coupon_mem hK hq.1).1⟩, (K.coupon_mem hK hq.2).2.1⟩
  free_end := by
    rintro ⟨i, e⟩ ⟨-, hfree⟩
    cases e
    · exact absurd (show (i, false) ∈ (G.footGraph up col v).legs 0 true by
        fin_cases i <;> simp) (hfree 0 true)
    refine ⟨true, _, ⟨⟨G.legDart v i, (G.legDart_spec hΓ v).1 i⟩, rfl⟩, rfl, ?_,
      by simp [level, K.coupon_levels.2], rfl, Eventually.of_forall fun _ => ⟨rfl, rfl, rfl⟩⟩
    simp [upward]

/-- **In space** the diagram is the square of the vertex and the feet of the legs. -/
theorem figure_couponStack (hK : 1 ≤ K.upright 1) (φ : 𝟙_ C ⟶ G.coupColour up col v) :
    (G.couponStack K hΓ up col v hK φ).figure.map
        (K.stackBox G v ∘ fun p => (p.1, (1 + p.2.1) / 2, p.2.2 / 4)) =
      (⨆ d : {d : D // Γ.vert d = v}, curveFigureOn (Icc (3 / 4) (25 / 32))
          (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
          (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d.1, y, 0) (0, 0, 1))
          (outward (G.legEnd up col d.1).2) (col (Γ.edge d.1))) ⊔
        (∅, {(unitSquare.domRestrict fun q => G.vertexMap v (couponSquare q), Arrow.mk φ)}) := by
  set Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    K.stackBox G v ∘ fun p => (p.1, (1 + p.2.1) / 2, p.2.2 / 4) with hQ
  have hQd : Differentiable ℝ Q :=
    ((contDiffOn_univ.1 (K.isPositiveMap_stackBox G v).contDiffOn).differentiable
      (by simp)).comp (by fun_prop)
  have hQv : ∀ x y : ℝ, x ∈ range K.across → y ∈ range K.upright →
      Q (1 / 2, 2 * K.rowAt x - 1, 4 * K.heightAt y) = G.vertexMap v (x, y, 0) ∧
      fderiv ℝ Q (1 / 2, 2 * K.rowAt x - 1, 4 * K.heightAt y) (1, 0, 0) =
        deriv depthPlace (1 / 2) • fderiv ℝ (G.vertexMap v) (x, y, 0) (0, 0, 1) := by
    intro x y hx hy
    obtain ⟨h1, h2⟩ := K.fderiv_stackBox_quarter G v (K.across_rowAt hx) (K.upright_heightAt hy)
    refine ⟨?_, h2⟩
    rw [hQ, Function.comp_apply, ← h1]
    congr 1
    simp
  have hfig : (G.couponStack K hΓ up col v hK φ).figure =
      (⨆ i : Fin 3, curveFigure ((G.couponStack K hΓ up col v hK φ).strand i)
        (fun _ => (1, 0, 0)) (outward (G.legEnd up col (G.legDart v i)).2)
        (col (Γ.edge (G.legDart v i)))) ⊔
        (∅, {(unitSquare.domRestrict fun q : ℝ × ℝ =>
          ((1 / 2 : ℝ), K.couponRow q.1, K.couponLevel q.2),
          Arrow.mk ((G.couponStack K hΓ up col v hK φ).colouring.coupon (0 : Fin 1)))}) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion]
      ext z
      simp only [sup_eq_union, union_empty, mem_iUnion]
      rfl
    · rw [Prod.snd_sup, Prod.snd_iSup]
      simp only [curveFigure, curveFigureOn_snd, iSup_eq_iUnion, iUnion_empty, sup_eq_union,
        empty_union]
      exact range_unique (ι := Fin 1)
  have harrow : ∀ {Y : C} (h : G.coupColour up col v = Y),
      Arrow.mk (φ ≫ eqToHom h) = Arrow.mk φ := by
    rintro Y rfl
    simp
  rw [hfig, Figure.map_sup, Figure.map_iSup]
  congr 1
  · obtain ⟨hvert, hsurj, -, -⟩ := G.legDart_spec hΓ v
    have hev : Function.Surjective fun i : Fin 3 =>
        (⟨G.legDart v i, hvert i⟩ : {d : D // Γ.vert d = v}) := fun d => by
      obtain ⟨i, hi⟩ := hsurj d.1 d.2
      exact ⟨i, Subtype.ext hi⟩
    rw [← hev.iSup_comp]
    refine iSup_congr fun i => ?_
    have hstrand : Differentiable ℝ ((G.couponStack K hΓ up col v hK φ).strand i) :=
      ((G.couponStack K hΓ up col v hK φ).strand_contDiff i).differentiable (by simp)
    rw [curveFigure, curveFigureOn_map hQd hstrand]
    obtain ⟨a1, a2⟩ := legPosition_mem Γ G.base (G.legDart v i)
    set x := legPosition Γ G.base (G.legDart v i)
    have hx : x ∈ range K.across := K.mem_range_across ⟨by linarith, by linarith⟩
    refine curveFigureOn_eq_of_change (h := fun s => 49 / 64 + 1 / 64 * bend (2 * s - 1)) ?_ _
      fun s hs => ⟨(hQv x _ hx (K.mem_range_levels hK s).2).1, ?_,
        _, ?_, (hQv x _ hx (K.mem_range_levels hK s).2).2⟩
    · have hc : Continuous fun s : ℝ => 49 / 64 + 1 / 64 * bend (2 * s - 1) :=
        continuous_const.add (continuous_const.mul (contDiff_bend.continuous.comp (by fun_prop)))
      rw [hc.continuousOn.image_Icc_of_monotoneOn zero_le_one fun a ha b hb hab => ?_]
      · norm_num [bend]
      · have := strictMonoOn_bend.monotoneOn (a := 2 * a - 1)
          ⟨by linarith [ha.1], by linarith [ha.2]⟩ (b := 2 * b - 1)
          ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)
        linarith
    · obtain ⟨δ, hδ, hb⟩ := exists_hasDerivAt_bend_affine hs
      refine ⟨1 / 64 * δ, ?_, ?_⟩
      · cases (G.legEnd up col (G.legDart v i)).2 <;> simp only [outward, Bool.false_eq_true,
          ↓reduceIte, one_div, neg_mul, one_mul, mul_neg, mul_one, neg_neg, inv_pos, Nat.ofNat_pos,
          mul_pos_iff_of_pos_left] <;> positivity
      · have hfun : Q ∘ (G.couponStack K hΓ up col v hK φ).strand i =
            (fun y => G.vertexMap v (x, y, 0)) ∘ fun s => 49 / 64 + 1 / 64 * bend (2 * s - 1) :=
          funext fun t => (hQv x _ hx (K.mem_range_levels hK t).2).1
        rw [hfun]
        refine deriv.scomp s ?_ ((hb.const_mul (1 / 64)).const_add (49 / 64)).differentiableAt
          |>.trans (by rw [((hb.const_mul (1 / 64)).const_add (49 / 64)).deriv])
        obtain ⟨h1, h2⟩ := bend_mem (2 * s - 1)
        exact (((G.vertexMap_positive v).contDiffOn.contDiffAt (isOpen_vertexDom.mem_nhds
          (G.legLine_mem_vertexDom (d := G.legDart v i) (y := 49 / 64 + 1 / 64 * bend (2 * s - 1))
            ⟨by linarith, by linarith⟩))).differentiableAt (by simp)).comp
              (f := fun y : ℝ => ((x, y, 0) : ℝ × ℝ × ℝ)) _ (by fun_prop)
    · obtain ⟨c, hc, h⟩ := hasDerivAt_depthPlace (1 / 2)
      rwa [h.deriv]
  · refine Prod.ext (by simp [Figure.map]) ?_
    simp only [Figure.map, image_singleton]
    congr 2
    · funext q
      have hy := (K.mem_range_levels hK q.1.2).1
      change Q (1 / 2, K.couponRow q.1.1, K.couponLevel q.1.2) = G.vertexMap v (couponSquare q.1)
      rw [StackProfile.couponRow, StackProfile.couponLevel,
        (hQv _ _ (K.mem_range_width _) hy).1,
        widthBend_eq ⟨by linarith [q.2.1.1], by linarith [q.2.1.2]⟩]
      rfl
    · exact harrow _

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The coupon of a vertex in its box.** Some diagram from the empty boundary to the feet of
the legs is in space the square of the vertex and the feet of the legs, and its value is the
colour of the coupon. -/
theorem exists_couponStack (hθ : TensorCat.IsRibbon θ) (hΓ : Γ.IsTrivalent) (up : E → Bool)
    (col : E → C) (v : V) (hK : 1 ≤ K.upright 1) (φ : 𝟙_ C ⟶ G.coupColour up col v) :
    ∃ (BC : Boundary C) (hB : BC.IsCentred) (DC : Diagram Boundary.empty BC),
      (∀ a, a ∈ BC.pts ↔ ∃ d : {d : D // Γ.vert d = v},
        a = ((1 / 2, 2 * K.rowAt (legPosition Γ G.base d.1) - 1), (1, 0),
          (G.legEnd up col d.1).1, (G.legEnd up col d.1).2)) ∧
      DC.figure.map (K.stackBox G v ∘ fun p => (p.1, (1 + p.2.1) / 2, p.2.2 / 4)) =
        (⨆ d : {d : D // Γ.vert d = v}, curveFigureOn (Icc (3 / 4) (25 / 32))
            (fun y => G.vertexMap v (legPosition Γ G.base d.1, y, 0))
            (fun y => fderiv ℝ (G.vertexMap v) (legPosition Γ G.base d.1, y, 0) (0, 0, 1))
            (outward (G.legEnd up col d.1).2) (col (Γ.edge d.1))) ⊔
          (∅, {(unitSquare.domRestrict fun q => G.vertexMap v (couponSquare q), Arrow.mk φ)}) ∧
      Arrow.mk (DC.presentedVal hθ Boundary.isCentred_empty hB) = Arrow.mk φ := by
  refine ⟨_, G.isCentred_couponBoundary K hΓ up col v, G.couponStack K hΓ up col v hK φ,
    fun a => exists_congr fun d => eq_comm, G.figure_couponStack K hΓ up col v hK φ, ?_⟩
  refine (arrow_presentedVal_of_uprightCoupon hθ
    (G.isCentred_couponBoundary K hΓ up col v) (G.couponStack K hΓ up col v hK φ)
    (c := (0 : Fin 1)) (fun c => Subsingleton.elim (α := Fin 1) c 0) (fun (r : Fin 3) => ?_)
    (y := fun r => 2 * K.rowAt (legPosition Γ G.base (G.legDart v r)) - 1)
    (h := fun _ => K.footLevel) (ρ := K.couponRow) (η := K.couponLevel)
    (fun _ => (K.strictMonoOn_coupon hK).2.2) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (K.strictMonoOn_coupon hK).1 fun _ _ => rfl).trans ?_
  · change (r, false) ∈ [((0 : Fin 3), false), (1, false), (2, false)]
    fin_cases r <;> decide
  · have harrow : ∀ {Y : C} (h : G.coupColour up col v = Y),
        Arrow.mk (φ ≫ eqToHom h) = Arrow.mk φ := by
      rintro Y rfl
      simp
    exact harrow _

end ThickGraph

end LatticeConjectures.Skein
