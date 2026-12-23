/-
A box of an edge bent into the shape of a U.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.BendMaps
import Canon.Lemmas.LatticeConjectures.Skein.Model.Exists
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.BandBox
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# The bent box of an edge

The cube is carried into the chart of an edge bent by half a turn: the left half of its bottom
face lies across the edge near its tail, the right half across it near the head, and near both
the height runs into the edge. A straight line along the edge near its middle line comes from an
arc in the cube with one nondegenerate maximum of the height, so that straight lanes over the
edge are nested caps in the box. Two coupons that stand upright on the halves of the bottom face
are then upright in the charts of the two vertices of the edge.

The planar map behind it is made of three shears (`Skein.Loop.BendMaps`): the row is moved towards
the middle as the height grows, the height is measured from a concave arch, and the time of the edge
is moved in proportion to the place across it, so that both legs become rectangles.

## Main definitions

* `LatticeConjectures.Skein.BendProfile`: the profiles of a bent box.
* `LatticeConjectures.Skein.BendProfile.coords`, `LatticeConjectures.Skein.BendProfile.bendBox`:
  the coordinates and the box of an edge.

## Main results

* `LatticeConjectures.Skein.exists_bendProfile`: profiles through given lanes.
* `LatticeConjectures.Skein.BendProfile.coords_left`,
  `LatticeConjectures.Skein.BendProfile.coords_right`: the legs are rectangles.
* `LatticeConjectures.Skein.BendProfile.exists_lanePoint`: a line along the edge is an arc.
-/

open CombinatorialMapB Set RibbonGraphB Real Function Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-! ### The profiles and the box -/

/-- The profiles of a bent box: the width of its legs, the places of the row, and the positions
along and across the edge. -/
structure BendProfile where
  /-- The width and the length of the legs. -/
  width : ℝ
  /-- The place in the row. -/
  row : ℝ → ℝ
  /-- The position along the edge. -/
  along : ℝ → ℝ
  /-- The position across the edge. -/
  across : ℝ → ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 48
  width_small : ∀ y, |deriv bendSide y| * (2 * width) < 1
  contDiff_row : ContDiff ℝ ∞ row
  contDiff_along : ContDiff ℝ ∞ along
  contDiff_across : ContDiff ℝ ∞ across
  deriv_row_pos : ∀ r, 0 < deriv row r
  deriv_along_pos : ∀ t, 0 < deriv along t
  deriv_across_pos : ∀ u, 0 < deriv across u
  row_zero : row 0 = 1 / 6 - width
  row_half : row (1 / 2) = 1 / 2
  row_one : row 1 = 5 / 6 + width
  along_mem : ∀ t, along t ∈ Ioo (0 : ℝ) 1
  along_start : along (1 / 6) = 19 / 512
  along_stop : along (5 / 6) = 493 / 512
  along_quarter : along (1 / 6 + width / 4) = 20 / 512 ∧
    along (1 / 6 + 3 * width / 4) = 22 / 512
  along_quarter' : along (5 / 6 - width / 4) = 492 / 512 ∧
    along (5 / 6 - 3 * width / 4) = 490 / 512
  across_mem : ∀ u, across u ∈ Ioo (-(3 / 4) : ℝ) (3 / 4)
  across_zero : across 0 = 0

namespace BendProfile

variable (B : BendProfile)

/-- A time of the bent box moved in proportion to the place across it. -/
def shearTime (t u : ℝ) : ℝ :=
  t + bendSide t * saturate B.width u

/-- Moving a time is increasing in the time. -/
theorem deriv_shearTime_pos (t u : ℝ) : 0 < deriv (fun t => B.shearTime t u) t := by
  have h : HasDerivAt (fun t => B.shearTime t u) (1 + deriv bendSide t * saturate B.width u) t :=
    (hasDerivAt_id t).add
      ((contDiff_bendSide.differentiable (by simp) t).hasDerivAt.mul_const _)
  rw [h.deriv]
  have h1 : |deriv bendSide t * saturate B.width u| ≤ |deriv bendSide t| * (2 * B.width) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_saturate_le B.width_pos u) (abs_nonneg _)
  linarith [(abs_le.1 (h1.trans (B.width_small t).le)).1, B.width_small t,
    neg_abs_le (deriv bendSide t * saturate B.width u)]

/-- Moving a time is smooth. -/
theorem contDiff_shearTime : ContDiff ℝ ∞ fun q : ℝ × ℝ => B.shearTime q.1 q.2 :=
  contDiff_fst.add ((contDiff_bendSide.comp contDiff_fst).mul (contDiff_saturate.comp contDiff_snd))

/-- The bent plane: time and place across of a place of the row and a height. -/
def bend (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let t := B.shearTime (B.row p.2.1) p.2.2
  (p.1, B.shearTime t (p.2.2 - bendArch t), p.2.2 - bendArch t)

/-- The bent plane is a positive map. -/
theorem isPositiveMap_bend : IsPositiveMap B.bend univ := by
  have h1 : IsPositiveMap (fun p : ℝ × ℝ × ℝ => (p.1, B.shearTime (B.row p.2.1) p.2.2, p.2.2))
      univ := by
    refine isPositiveMap_shearMid (g := fun y h => B.shearTime (B.row y) h)
      (B.contDiff_shearTime.comp ((B.contDiff_row.comp contDiff_fst).prodMk contDiff_snd))
      fun y h => ?_
    have hd : HasDerivAt (fun y => B.shearTime (B.row y) h)
        (deriv (fun t => B.shearTime t h) (B.row y) * deriv B.row y) y :=
      ((B.contDiff_shearTime.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
        (B.row y)).hasDerivAt.comp y (B.contDiff_row.differentiable (by simp) y).hasDerivAt
    rw [hd.deriv]
    exact mul_pos (B.deriv_shearTime_pos _ _) (B.deriv_row_pos y)
  have h2 : IsPositiveMap (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 - bendArch p.2.1)) univ := by
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 - bendArch p.2.1) :=
      contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_snd.comp contDiff_snd).sub
          (contDiff_bendArch.comp (contDiff_fst.comp contDiff_snd))))
    refine ⟨hc.contDiffOn, fun p _ q _ h => ?_, fun p _ => ?_⟩
    · obtain ⟨d, t, z⟩ := p
      obtain ⟨d', t', z'⟩ := q
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, h⟩ := h
      simp [sub_left_inj.1 h]
    · have hA := (contDiff_bendArch.differentiable (by simp) p.2.1).hasDerivAt.comp_hasFDerivAt p
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).fst)
      have hf : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 - bendArch p.2.1)) _ p :=
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).prodMk
          ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).fst.prodMk
            ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).snd.sub hA))
      simp [hf.fderiv, det3]
  exact ((isPositiveMap_shearMid (g := B.shearTime) B.contDiff_shearTime
    B.deriv_shearTime_pos).comp_univ h2).comp_univ h1

/-- The last step: positions along and across the edge and across the sheets. -/
def place (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (B.along p.2.1, B.across p.2.2, bandDepth p.1)

/-- The last step is a positive map. -/
theorem isPositiveMap_place : IsPositiveMap B.place univ where
  contDiffOn := ((B.contDiff_along.comp (contDiff_fst.comp contDiff_snd)).prodMk
    ((B.contDiff_across.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_bandDepth.comp contDiff_fst))).contDiffOn
  injOn := by
    rintro ⟨d, t, u⟩ - ⟨d', t', u'⟩ - h
    simp only [place, Prod.mk.injEq] at h
    rw [(strictMono_of_deriv_pos deriv_bandDepth_pos).injective h.2.2,
      (strictMono_of_deriv_pos B.deriv_along_pos).injective h.1,
      (strictMono_of_deriv_pos B.deriv_across_pos).injective h.2.1]
  det_pos p _ := by
    have hA := (B.contDiff_along.differentiable (by simp) p.2.1).hasDerivAt.comp_hasFDerivAt p
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).fst)
    have hB := (B.contDiff_across.differentiable (by simp) p.2.2).hasDerivAt.comp_hasFDerivAt p
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).snd)
    have hC := (contDiff_bandDepth.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p))
    have hf : HasFDerivAt B.place _ p := hA.prodMk (hB.prodMk hC)
    have := B.deriv_along_pos p.2.1
    have := B.deriv_across_pos p.2.2
    have := deriv_bandDepth_pos p.1
    simp only [det3, hf.fderiv, ContinuousLinearMap.prod_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      smul_eq_mul, mul_zero, mul_one, zero_mul, sub_self, sub_zero, zero_add, gt_iff_lt]
    positivity

/-- The coordinates in the chart of an edge of a point of the cube. -/
def coords : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  B.place ∘ B.bend

/-- The coordinates are a positive map. -/
theorem isPositiveMap_coords : IsPositiveMap B.coords univ :=
  B.isPositiveMap_place.comp_univ B.isPositiveMap_bend

/-- The coordinates are smooth. -/
theorem contDiff_coords : ContDiff ℝ ∞ B.coords :=
  contDiffOn_univ.1 B.isPositiveMap_coords.contDiffOn

/-- The coordinates lie in the core of the chart. -/
theorem coords_mem (p : ℝ × ℝ × ℝ) : B.coords p ∈ bandCoreDom :=
  ⟨B.along_mem _, B.across_mem _, bandDepth_mem _⟩

/-- The row increases. -/
theorem strictMono_row : StrictMono B.row :=
  strictMono_of_deriv_pos B.deriv_row_pos

/-- On the left leg, also a little below the bottom face, the box is a rectangle. -/
theorem coords_left {d y h : ℝ} (hy : B.row y ∈ Icc (1 / 6 - B.width) (1 / 6 + B.width))
    (hh : h ∈ Icc (-B.width) B.width) :
    B.coords (d, y, h) = (B.along (1 / 6 + h), B.across (1 / 6 - B.row y), bandDepth d) := by
  have hw := B.width_le
  have hw' := B.width_pos
  have e1 : B.shearTime (B.row y) h = B.row y + h := by
    rw [shearTime, bendSide_of_le (by linarith [hy.2]), one_mul,
      saturate_of_abs_le hw' (abs_le.2 ⟨hh.1, hh.2⟩)]
  have e2 : h - bendArch (B.row y + h) = 1 / 6 - B.row y := by
    rw [bendArch_of_le (by linarith [hy.2, hh.2])]
    ring
  have e3 : B.shearTime (B.row y + h) (1 / 6 - B.row y) = 1 / 6 + h := by
    rw [shearTime, bendSide_of_le (by linarith [hy.2, hh.2]), one_mul,
      saturate_of_abs_le hw' (abs_le.2 ⟨by linarith [hy.2], by linarith [hy.1]⟩)]
    ring
  simp only [coords, Function.comp_apply, bend, place, e1, e2, e3]

/-- On the right leg, also a little below the bottom face, the box is a rectangle. -/
theorem coords_right {d y h : ℝ} (hy : B.row y ∈ Icc (5 / 6 - B.width) (5 / 6 + B.width))
    (hh : h ∈ Icc (-B.width) B.width) :
    B.coords (d, y, h) = (B.along (5 / 6 - h), B.across (B.row y - 5 / 6), bandDepth d) := by
  have hw := B.width_le
  have hw' := B.width_pos
  have e1 : B.shearTime (B.row y) h = B.row y - h := by
    rw [shearTime, bendSide_of_ge (by linarith [hy.1]), neg_one_mul,
      saturate_of_abs_le hw' (abs_le.2 ⟨hh.1, hh.2⟩), ← sub_eq_add_neg]
  have e2 : h - bendArch (B.row y - h) = B.row y - 5 / 6 := by
    rw [bendArch_of_ge (by linarith [hy.1, hh.2])]
    ring
  have e3 : B.shearTime (B.row y - h) (B.row y - 5 / 6) = 5 / 6 - h := by
    rw [shearTime, bendSide_of_ge (by linarith [hy.1, hh.2]), neg_one_mul,
      saturate_of_abs_le hw' (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
    ring
  simp only [coords, Function.comp_apply, bend, place, e1, e2, e3]

/-- The coordinates change only across the sheets along the first direction. -/
theorem fderiv_coords_depth (p : ℝ × ℝ × ℝ) :
    fderiv ℝ B.coords p (1, 0, 0) = (0, 0, deriv bandDepth p.1) := by
  have h1 := ((B.contDiff_coords.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt p.1
    (((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)))
  have h2 : HasDerivAt (fun d => B.coords (d, p.2)) (0, 0, deriv bandDepth p.1) p.1 :=
    (hasDerivAt_const p.1 (B.along (B.bend p).2.1)).prodMk
      ((hasDerivAt_const p.1 (B.across (B.bend p).2.2)).prodMk
        ((contDiff_bandDepth.differentiable (by simp)) p.1).hasDerivAt)
  exact h1.unique h2

/-- The box keeps to the middle part of the edge. -/
theorem coords_fst_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc 0 1) :
    (B.coords p).1 ∈ Icc (19 / 512 : ℝ) (493 / 512) := by
  obtain ⟨d, y, h⟩ := p
  have hh : 0 ≤ h := hp.1.2.2
  have hw := B.width_le
  have hw' := B.width_pos
  have hr0 : 1 / 6 - B.width ≤ B.row y :=
    B.row_zero.ge.trans' le_rfl |>.trans (B.strictMono_row.monotone hp.1.2.1)
  have hr1 : B.row y ≤ 5 / 6 + B.width :=
    (B.strictMono_row.monotone hp.2.2.1).trans B.row_one.le
  have hm := strictMono_of_deriv_pos B.deriv_along_pos
  rw [← B.along_start, ← B.along_stop]
  simp only [coords, Function.comp_apply, bend, place]
  set t := B.shearTime (B.row y) h with ht
  have hs := abs_le.1 (abs_bendSide_le t)
  suffices 1 / 6 ≤ B.shearTime t (h - bendArch t) ∧ B.shearTime t (h - bendArch t) ≤ 5 / 6 from
    ⟨hm.monotone this.1, hm.monotone this.2⟩
  have hb := abs_le.1 (abs_saturate_le B.width_pos (h - bendArch t))
  have hb' := abs_le.1 (abs_saturate_le B.width_pos h)
  have hside : |bendSide t * saturate B.width (h - bendArch t)| ≤ 2 * B.width := by
    rw [abs_mul]
    calc |bendSide t| * |saturate B.width (h - bendArch t)|
        ≤ 1 * (2 * B.width) :=
          mul_le_mul (abs_bendSide_le t) (abs_saturate_le B.width_pos _) (abs_nonneg _) zero_le_one
      _ = 2 * B.width := one_mul _
  have hside' : |bendSide (B.row y) * saturate B.width h| ≤ 2 * B.width := by
    rw [abs_mul]
    calc |bendSide (B.row y)| * |saturate B.width h|
        ≤ 1 * (2 * B.width) :=
          mul_le_mul (abs_bendSide_le _) (abs_saturate_le B.width_pos _) (abs_nonneg _) zero_le_one
      _ = 2 * B.width := one_mul _
  have hA := abs_le.1 hside
  have hA' := abs_le.1 hside'
  have htd : t = B.row y + bendSide (B.row y) * saturate B.width h := rfl
  constructor
  · rcases le_or_gt t (1 / 4) with htq | htq
    · have hrow : B.row y ≤ 1 / 3 := by linarith
      rw [shearTime, bendSide_of_le (by linarith), one_mul, bendArch_of_le htq]
      have hnn : 0 ≤ saturate B.width h :=
        (saturate_of_abs_le hw' (x := 0) (by simpa using hw'.le)).ge.trans (monotone_saturate hh)
      have htd' : t = B.row y + saturate B.width h := by
        rw [htd, bendSide_of_le hrow, one_mul]
      rcases le_or_gt (h - (t - 1 / 6)) B.width with hu | hu
      · rcases le_or_gt 0 (h - (t - 1 / 6)) with hu0 | hu0
        · rw [saturate_of_abs_le hw' (abs_le.2 ⟨by linarith, hu⟩)]
          linarith
        · linarith [le_saturate_of_nonpos (ε := B.width) hu0.le]
      · have := monotone_saturate (ε := B.width) hu.le
        rw [saturate_of_abs_le hw' (abs_le.2 ⟨by linarith, le_rfl⟩)] at this
        linarith
    · rw [shearTime]
      linarith
  · rcases le_or_gt (3 / 4) t with htq | htq
    · have hrow : 2 / 3 ≤ B.row y := by linarith
      rw [shearTime, bendSide_of_ge (by linarith), bendArch_of_ge htq, neg_one_mul]
      have hnn : 0 ≤ saturate B.width h :=
        (saturate_of_abs_le hw' (x := 0) (by simpa using hw'.le)).ge.trans (monotone_saturate hh)
      have htd' : t = B.row y - saturate B.width h := by
        rw [htd, bendSide_of_ge hrow, neg_one_mul, ← sub_eq_add_neg]
      rcases le_or_gt (h - (5 / 6 - t)) B.width with hu | hu
      · rcases le_or_gt 0 (h - (5 / 6 - t)) with hu0 | hu0
        · rw [saturate_of_abs_le hw' (abs_le.2 ⟨by linarith, hu⟩)]
          linarith
        · linarith [le_saturate_of_nonpos (ε := B.width) hu0.le]
      · have := monotone_saturate (ε := B.width) hu.le
        rw [saturate_of_abs_le hw' (abs_le.2 ⟨by linarith, le_rfl⟩)] at this
        linarith
    · rw [shearTime]
      linarith

/-- The inverse of the coordinates. -/
def back : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  invFunOn B.coords univ

/-- The inverse undoes the coordinates. -/
theorem back_coords (p : ℝ × ℝ × ℝ) : B.back (B.coords p) = p :=
  B.isPositiveMap_coords.injOn.leftInvOn_invFunOn (mem_univ p)

/-- The coordinates have an open range, and their inverse is smooth there. -/
theorem contDiffOn_back : IsOpen (range B.coords) ∧ ContDiffOn ℝ ∞ B.back (range B.coords) := by
  rw [← image_univ]
  exact Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ B.contDiff_coords.contDiffOn
    B.isPositiveMap_coords.injOn fun p hp => by
      have h := injective_of_det3_pos _ (B.isPositiveMap_coords.det_pos p hp)
      exact ⟨h, LinearMap.surjective_of_injective
        (f := (fderiv ℝ B.coords p).toLinearMap) h⟩

/-- **A line along the edge is an arc**: at the time `t` of the arch and the place `c` across it
comes from a point of the open cube at the height `c + bendArch t`, in the middle plane. -/
theorem exists_lanePoint {c : ℝ} (hc : |c| < B.width) {t : ℝ}
    (ht : t ∈ Icc (1 / 6 - c) (5 / 6 + c)) :
    ∃ y ∈ Ioo (0 : ℝ) 1, c + bendArch t ∈ Ico (0 : ℝ) 1 ∧
      B.coords (1 / 2, y, c + bendArch t) = (B.along (B.shearTime t c), B.across c, 0) := by
  have hw := B.width_le
  have hw' := B.width_pos
  obtain ⟨hc1, hc2⟩ := abs_lt.1 hc
  have hH : 0 ≤ c + bendArch t := by
    rcases le_total t (1 / 2) with h | h
    · have hmono : MonotoneOn bendArch (Iic (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Iic _)
        contDiff_bendArch.continuous.continuousOn
        (contDiff_bendArch.differentiable (by simp)).differentiableOn
        fun x hx => (deriv_bendArch_pos (by simpa using hx)).le
      have := hmono (show (1 / 6 - c) ∈ Iic (1 / 2 : ℝ) from by simp; linarith) h ht.1
      rw [bendArch_of_le (by linarith)] at this
      linarith
    · have hanti : AntitoneOn bendArch (Ici (1 / 2)) := antitoneOn_of_deriv_nonpos (convex_Ici _)
        contDiff_bendArch.continuous.continuousOn
        (contDiff_bendArch.differentiable (by simp)).differentiableOn
        fun x hx => (deriv_bendArch_neg (by simpa using hx)).le
      have := hanti h (show (5 / 6 + c) ∈ Ici (1 / 2 : ℝ) from by simp; linarith) ht.2
      rw [bendArch_of_ge (by linarith)] at this
      linarith
  have hH1 : c + bendArch t < 1 := by linarith [bendArch_le t]
  have hsat0 : 0 ≤ saturate B.width (c + bendArch t) :=
    (saturate_of_abs_le hw' (x := 0) (by simpa using hw'.le)).ge.trans (monotone_saturate hH)
  have hsat := (abs_le.1 (abs_saturate_le hw' (c + bendArch t))).2
  have hlow : B.shearTime (B.row 0) (c + bendArch t) < t := by
    rw [B.row_zero, shearTime, bendSide_of_le (by linarith), one_mul]
    rcases le_or_gt t (1 / 4) with h | h
    · have := saturate_le_of_nonneg (ε := B.width) hH
      rw [bendArch_of_le h] at this ⊢
      linarith
    · linarith
  have hhigh : t < B.shearTime (B.row 1) (c + bendArch t) := by
    rw [B.row_one, shearTime, bendSide_of_ge (by linarith), neg_one_mul]
    rcases le_or_gt (3 / 4) t with h | h
    · have := saturate_le_of_nonneg (ε := B.width) hH
      rw [bendArch_of_ge h] at this ⊢
      linarith
    · linarith
  have hcont : ContinuousOn (fun y => B.shearTime (B.row y) (c + bendArch t)) (Icc 0 1) :=
    ((B.contDiff_shearTime.comp (B.contDiff_row.prodMk contDiff_const)).continuous).continuousOn
  obtain ⟨y, hy, hyt⟩ := intermediate_value_Ioo zero_le_one hcont ⟨hlow, hhigh⟩
  refine ⟨y, hy, ⟨hH, hH1⟩, ?_⟩
  simp only at hyt
  simp only [coords, Function.comp_apply, bend, place, hyt, add_sub_cancel_right, bandDepth_half]

variable {D : Type*} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- The bent box of an edge. -/
def bendBox (e : E) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  G.bandMap e ∘ B.coords

/-- The bent box lies in the core. -/
theorem range_bendBox_subset_core (e : E) : range (B.bendBox G e) ⊆ G.core :=
  range_subset_iff.2 fun p => G.trimmedCore_subset_core (G.bandMap_mem_trimmedCore (B.coords_mem p))

/-- The bent box is a positive map. -/
theorem isPositiveMap_bendBox (e : E) : IsPositiveMap (B.bendBox G e) univ where
  contDiffOn := (G.bandMap_positive e).contDiffOn.comp B.contDiff_coords.contDiffOn
    fun p _ => bandCoreDom_subset (B.coords_mem p)
  injOn p _ q _ h := B.isPositiveMap_coords.injOn (mem_univ p) (mem_univ q)
    ((G.bandMap_positive e).injOn (bandCoreDom_subset (B.coords_mem p))
      (bandCoreDom_subset (B.coords_mem q)) h)
  det_pos p _ := by
    rw [bendBox, fderiv_comp p (((G.bandMap_positive e).contDiffOn.contDiffAt
      (isOpen_bandDom.mem_nhds (bandCoreDom_subset (B.coords_mem p)))).differentiableAt (by simp))
      (B.contDiff_coords.differentiable (by simp) p)]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_map]
    exact mul_pos ((G.bandMap_positive e).det_pos _ (bandCoreDom_subset (B.coords_mem p)))
      (B.isPositiveMap_coords.det_pos p (mem_univ p))

/-- The bent box is differentiable. -/
theorem differentiable_bendBox (e : E) : Differentiable ℝ (B.bendBox G e) :=
  (contDiffOn_univ.1 (B.isPositiveMap_bendBox G e).contDiffOn).differentiable (by simp)

/-- The bent box moves the first direction as the chart moves the direction to the top sheet. -/
theorem fderiv_bendBox_depth (e : E) (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (B.bendBox G e) p (1, 0, 0) =
      deriv bandDepth p.1 • fderiv ℝ (G.bandMap e) (B.coords p) (0, 0, 1) := by
  rw [bendBox, fderiv_comp p (((G.bandMap_positive e).contDiffOn.contDiffAt
    (isOpen_bandDom.mem_nhds (bandCoreDom_subset (B.coords_mem p)))).differentiableAt (by simp))
    (B.contDiff_coords.differentiable (by simp) p), ContinuousLinearMap.comp_apply,
    B.fderiv_coords_depth, ← map_smul]
  simp

end BendProfile

/-- **Profiles through given lanes**: the places of a row in the two halves of the bottom face go
to given positions across the edge, from left to right near the tail and back near the head. -/
theorem exists_bendProfile {n : ℕ} {u : Fin n → ℝ} (hu : StrictAnti u)
    (hu' : ∀ i, u i ∈ Ioo (-(3 / 4) : ℝ) (3 / 4)) :
    ∃ B : BendProfile, (∀ i : Fin n,
        B.row (laneY n i / 2) ∈ Ioo (1 / 6 - B.width) (1 / 6 + B.width) ∧
        B.across (1 / 6 - B.row (laneY n i / 2)) = u i ∧
        B.row (1 / 2 + laneY n i / 2) ∈ Ioo (5 / 6 - B.width) (5 / 6 + B.width) ∧
        B.across (B.row (1 / 2 + laneY n i / 2) - 5 / 6) = u i.rev) := by
  obtain ⟨ε, hε, hε', hsmall⟩ := exists_bendWidth
  obtain ⟨X, hX, hX', hXu⟩ : ∃ X : ℝ, 0 < X ∧ X < 3 / 4 ∧ ∀ i, |u i| < X := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1 / 2, by norm_num, by norm_num, fun i => i.elim0⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_max fun i => |u i|
    obtain ⟨X, h1, h2⟩ := exists_between (show |u j| < 3 / 4 from abs_lt.2 (hu' j))
    exact ⟨X, (abs_nonneg _).trans_lt h1, h2, fun i => (hj i).trans_lt h1⟩
  obtain ⟨c, hc, hc', hcm, hcl⟩ := exists_bounded_interpolation
    (lo := -(3 / 4)) (hi := 3 / 4) (by norm_num) [(-ε, -X), (0, 0), (ε, X)]
    (by norm_num [hε, hε.le, hX, hX.le]; try linarith)
    (by simp; constructor <;> constructor <;> linarith)
  have hw : ∀ i, ∃ w ∈ Ioo (-ε) ε, c w = u i := fun i => by
    refine intermediate_value_Ioo (by linarith) hc.continuous.continuousOn ?_
    rw [hcl (-ε, -X) (by simp), hcl (ε, X) (by simp)]
    exact abs_lt.1 (hXu i)
  choose w hwm hwc using hw
  have hwanti : StrictAnti w := fun i j h =>
    (strictMono_of_deriv_pos hc').lt_iff_lt.1 (by rw [hwc, hwc]; exact hu h)
  obtain ⟨a, ha, ha', ham, hal⟩ := exists_bounded_interpolation zero_lt_one
    [(1 / 6, 19 / 512), (1 / 6 + ε / 4, 20 / 512), (1 / 6 + 3 * ε / 4, 22 / 512),
      (5 / 6 - 3 * ε / 4, 490 / 512), (5 / 6 - ε / 4, 492 / 512), (5 / 6, 493 / 512)]
    (by norm_num [hε, hε.le]; repeat' constructor
        all_goals linarith)
    (by simp; norm_num)
  let rows : List (ℝ × ℝ) := (0, 1 / 6 - ε) ::
    ((List.ofFn fun i : Fin n => (laneY n i / 2, 1 / 6 - w i)) ++
      (1 / 2, 1 / 2) ::
      ((List.ofFn fun i : Fin n => (1 / 2 + laneY n i / 2, 5 / 6 + w i.rev)) ++
        [(1, 5 / 6 + ε)]))
  have hrows : rows.Pairwise fun p q => p.1 < q.1 ∧ p.2 < q.2 := by
    simp only [rows, List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons,
      List.mem_ofFn, List.not_mem_nil, or_false, List.pairwise_ofFn, forall_eq_or_imp, forall_eq,
      false_implies, forall_const, List.Pairwise.nil, and_true, true_and]
    have hy := fun i : Fin n => laneY_mem n i
    refine ⟨?_, fun i j h => ⟨by linarith [laneY_lt h j.2], by linarith [hwanti h]⟩,
      ⟨?_, ⟨fun i j h => ⟨by linarith [laneY_lt h j.2],
        by linarith [hwanti (Fin.rev_lt_rev.2 h)]⟩, ?_⟩⟩, ?_⟩
    · rintro p (⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | rfl)
      · exact ⟨by linarith [(hy i).1], by linarith [(hwm i).2]⟩
      · constructor <;> linarith
      · exact ⟨by linarith [(hy i).1], by linarith [(hwm i.rev).1]⟩
      · constructor <;> linarith
    · rintro p (⟨i, rfl⟩ | rfl)
      · exact ⟨by linarith [(hy i).1], by linarith [(hwm i.rev).1]⟩
      · constructor <;> linarith
    · rintro p ⟨i, rfl⟩
      exact ⟨by linarith [(hy i).2], by linarith [(hwm i.rev).2]⟩
    · rintro p ⟨i, rfl⟩
      refine ⟨⟨by linarith [(hy i).2], by linarith [(hwm i).1]⟩, ?_⟩
      rintro q (⟨j, rfl⟩ | rfl)
      · exact ⟨by linarith [(hy i).2, (hy j).1], by linarith [(hwm i).1, (hwm j.rev).1]⟩
      · exact ⟨by linarith [(hy i).2], by linarith [(hwm i).1]⟩
  obtain ⟨r, hr, hr', -, hrl⟩ := exists_bounded_interpolation zero_lt_one rows hrows (by
    simp only [rows, List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false]
    rintro p (rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ | rfl)
    · constructor <;> linarith
    · exact ⟨by linarith [(hwm i).2], by linarith [(hwm i).1]⟩
    · norm_num
    · exact ⟨by linarith [(hwm i.rev).1], by linarith [(hwm i.rev).2]⟩
    · constructor <;> linarith)
  have hl : ∀ i : Fin n, r (laneY n i / 2) = 1 / 6 - w i := fun i =>
    hrl (laneY n i / 2, _) (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_ofFn.2 ⟨i, rfl⟩)))
  have hri : ∀ i : Fin n, r (1 / 2 + laneY n i / 2) = 5 / 6 + w i.rev := fun i =>
    hrl (1 / 2 + laneY n i / 2, _) (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩)))))
  refine ⟨⟨ε, r, a, c, hε, hε', hsmall, hr, ha, hc, hr', ha', hc',
    hrl (0, _) (by simp [rows]), hrl (1 / 2, _) (by simp [rows]), hrl (1, _) (by simp [rows]),
    ham, hal (1 / 6, _) (by simp), hal (5 / 6, _) (by simp), ⟨hal (1 / 6 + ε / 4, _) (by simp),
      hal (1 / 6 + 3 * ε / 4, _) (by simp)⟩, ⟨hal (5 / 6 - ε / 4, _) (by simp),
      hal (5 / 6 - 3 * ε / 4, _) (by simp)⟩, hcm, hcl (0, _) (by simp)⟩,
    fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · change r _ ∈ _
    rw [hl]
    exact ⟨by linarith [(hwm i).2], by linarith [(hwm i).1]⟩
  · change c (1 / 6 - r _) = _
    rw [hl, sub_sub_cancel, hwc]
  · change r _ ∈ _
    rw [hri]
    exact ⟨by linarith [(hwm i.rev).1], by linarith [(hwm i.rev).2]⟩
  · change c (r _ - 5 / 6) = _
    rw [hri, add_sub_cancel_left, hwc]

end LatticeConjectures.Skein
