/-
Rings round the strands of a straight row.
-/
import Canon.Lemmas.Kirby.DiskValue.Juxtapose
import Canon.Lemmas.Kirby.DiskValue.RingedMotion
import Canon.Lemmas.FurtherNotions.KirbyCable.FoldedRow

/-!
# Rings in a straight row

A row of vertical strands passes through a flat disk about the axis of the cube.  With a ring in
place of the disk the row has the value of the ring round the strands, whatever the height of the
disk.

## Main definitions

* `Kirby.DiskValue.flatDisk`: flat disks about the axis of the cube.

## Main results

* `Kirby.DiskValue.exists_ringed_row`: the ring in the middle level, for round and elliptic disks.
* `Kirby.DiskValue.exists_ringed_row_above`: the ring in the middle level or above it.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff

universe w

noncomputable section

namespace Kirby.DiskValue

/-- The flat disk of radius `r` at the height `h` about the axis of the cube. -/
def flatDisk (h r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | (x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 ≤ r ^ 2 ∧ x.2.2 = h}

/-- A map that stretches a flat disk by a factor `s`, and possibly reflects it. -/
theorem image_flatDisk {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {s t h h' r : ℝ} (hs : 0 < s)
    (ht : t ^ 2 = s ^ 2) (hf : ∀ x ∈ flatDisk h r,
      f x = (1 / 2 + s * (x.1 - 1 / 2), 1 / 2 + t * (x.2.1 - 1 / 2), h')) :
    f '' flatDisk h r = flatDisk h' (s * r) := by
  have ht0 : t ≠ 0 := fun h => by
    rw [h] at ht
    have := pow_pos hs 2
    linarith
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [hf x hx]
    refine ⟨?_, rfl⟩
    simp only [add_sub_cancel_left, mul_pow, ht]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hx.1 (sq_nonneg s)
  · have hx : (1 / 2 + (y.1 - 1 / 2) / s, 1 / 2 + (y.2.1 - 1 / 2) / t, h) ∈ flatDisk h r := by
      refine ⟨?_, rfl⟩
      have h1 := hy.1
      simp only [add_sub_cancel_left, div_pow, ht]
      rw [← add_div, div_le_iff₀ (pow_pos hs 2), ← mul_pow, mul_comm r]
      exact h1
    refine ⟨_, hx, ?_⟩
    rw [hf _ hx]
    simp only [add_sub_cancel_left, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ ht0, add_sub_cancel]
    rw [← hy.2]

/-- The disk in a box in the middle of the cube. -/
theorem image_midBox_flatDisk {a : ℝ} (ha : 0 < a) (c h r : ℝ) : midBox a a c '' flatDisk h r =
    flatDisk (1 / 2 + 2 * c * (h - 1 / 2)) (2 * a * r) :=
  image_flatDisk (by positivity) rfl fun x hx => by rw [midBox, hx.2]

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B Y : Boundary E.Obj}

/-- A diagram without disks. -/
theorem isRinged_empty {D : Diagram A B} (h0 : D.graph.coupons = 0) (hD : IsColoured ⟨strand⟩ D) :
    IsRinged D D ∅ :=
  ⟨h0, hD, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, (range_eq_empty _).symm,
    fun i => i.elim0, rfl, fun i => i.elim0⟩

/-- A row of vertical strands consists of strands. -/
theorem isRinged_cylinderDiagram (hc : ∀ p ∈ Y.pts, p.2.2.1 = (⟨strand⟩ : E.Obj)) :
    IsRinged Y.cylinderDiagram Y.cylinderDiagram ∅ := by
  refine isRinged_empty ?_ ?_
  · rw [Diagram.coupons_eq_zero_iff_figure, Boundary.figure_cylinderDiagram]
    rfl
  · rw [IsColoured, Boundary.figure_cylinderDiagram]
    rintro _ ⟨p, hp, t, ht, x, hx, y, hy, w, rfl⟩
    exact hc p hp

/-- **A ring round a row of strands** takes the place of a disk in the middle level. -/
theorem exists_ringed_row (hY : Y.IsCentred) (hc : ∀ p ∈ Y.pts, p.2.2.1 = (⟨strand⟩ : E.Obj))
    {a b r : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hb : b ∈ Ioo (0 : ℝ) (1 / 2))
    (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) (hYr : ∀ p ∈ Y.pts, |p.1.2 - 1 / 2| < 2 * b * r) :
    ∃ R : Diagram Y Y, IsRinged Y.cylinderDiagram R {midBox a b (1 / 4) '' flatDisk (1 / 2) r} ∧
      R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hY hY = E.rings.ring Y.evalObj := by
  have hc4 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  obtain ⟨Z, hZ, hZp, hbox⟩ := exists_row_midBox hY hb.1 fun p hp =>
    (hYr p hp).trans (by nlinarith [hb.1, hr.2])
  obtain ⟨hin, hrow⟩ := hbox a ha.1 (1 / 4) hc4
  have hZr : ∀ p ∈ Z.pts, |p.1.2 - 1 / 2| < r := by
    rw [hZp]
    rintro _ ⟨p, hp, rfl⟩
    have hb0 := hb.1
    rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : 0 < 2 * b),
      div_lt_iff₀ (by positivity), mul_comm]
    exact hYr p hp
  obtain ⟨F, hF, hFup⟩ := exists_upright_coupon (E.isRibbon_twistIso isRibbon_twist) hZ
    (E.rings.ring Z.evalObj)
  have hβd := (contDiff_midBox a b (1 / 4)).differentiable (by simp)
  have hβm := fun x => midBox_mem ha hb hc4 (x := x)
  have h0 := isRinged_cylinderDiagram hc
  have hlev : ∀ x, (midBox a b (1 / 4) x).2.2 = 1 / 4 + 1 / 2 * x.2.2 := fun x => by
    simp only [midBox]
    ring
  obtain ⟨C, hC, hCv⟩ := exists_ring_of_plane hY hZ (contDiff_midBox a b (1 / 4))
    (injective_midBox ha hb hc4).injOn hβm (fun x _ => det3_midBox_pos ha hb hc4 x)
    (.of_forall fun x => by
      rw [hlev]
      constructor <;> intro h <;> linarith)
    (by rw [fderiv_midBox]; norm_num) (T := Y.cylinderDiagram)
    (by rw [Boundary.figure_cylinderDiagram]; rfl)
    ((isCentredEvaluation_presentedVal _).vertical hY (Boundary.isVertical_cylinderDiagram _))
    (by rwa [Boundary.figure_cylinderDiagram]) (by
      rw [Boundary.figure_cylinderDiagram]
      rintro _ ⟨p, hp, t, ht, x, hx, y, hy, w, rfl⟩ h
      obtain rfl : t = 1 / 2 := h
      exact hrow p hp) hF (hFup _ hβd fun x _ => by rw [fderiv_midBox]; norm_num)
  refine ⟨C, isRinged_of_finite (ι := Unit) h0.1 h0.2.1
    (fun _ => midBox a b (1 / 4) '' flatDisk (1 / 2) r) (fun _ => midBox a b (1 / 4)) (fun _ => Z)
    (fun _ => F) range_const.symm (fun i j h => (h rfl).elim) ?_ fun _ =>
      ⟨hC ▸ meetsIn_outside_sup _ _ _, ⟨contDiff_midBox _ _ _, (injective_midBox ha hb hc4).injOn,
        hβm, fun x _ => det3_midBox_pos ha hb hc4 x, ⟨_, _, one_half_pos, hlev⟩, hZ,
        by rwa [Boundary.figure_cylinderDiagram], r, hr, rfl, hZr⟩, hF⟩, hCv⟩
  rw [iUnion_const, hC, outside_outside_sup]

/-- A row of vertical strands consists of two such rows. -/
theorem cylinder_eq_sup (Y : Boundary E.Obj) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    Y.cylinder = Y.cylinder.map (heightMap fun z => m * z) ⊔
      Y.cylinder.map (heightMap fun z => m + (1 - m) * z) := by
  have hh : ∀ b c z, HasDerivAt (fun z : ℝ => b + c * z) c z := fun b c z => by
    simpa using ((hasDerivAt_id z).const_mul c).const_add b
  have h1 : ∀ b {c : ℝ}, 0 < c → Y.cylinder.map (heightMap fun z => b + c * z) =
      verticalFigure (Y.pts ×ˢ Icc b (b + c)) := fun b c hc => by
    have hd : ∀ z, 0 < deriv (fun z => b + c * z) z := fun z => by rwa [(hh b c z).deriv]
    rw [KirbyCable.cylinder_eq, verticalFigure_map _ (fun z => (hh b c z).differentiableAt) hd,
      prodMap_image_prod, image_id, image_Icc_of_deriv_pos (fun z => (hh b c z).differentiableAt) hd
        zero_le_one, mul_zero, add_zero, mul_one]
  have h2 := h1 0 hm.1
  simp only [zero_add] at h2
  rw [h2, h1 m (sub_pos.2 hm.2), ← verticalFigure_union, ← prod_union, add_sub_cancel,
    Icc_union_Icc_eq_Icc hm.1.le hm.2.le, ← KirbyCable.cylinder_eq]

/-- **A ring round a row of strands** takes the place of a disk in the middle level or above it. -/
theorem exists_ringed_row_above (hY : Y.IsCentred)
    (hc : ∀ p ∈ Y.pts, p.2.2.1 = (⟨strand⟩ : E.Obj)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (hYr : ∀ p ∈ Y.pts, |p.1.2 - 1 / 2| < r) {h : ℝ} (hh : h ∈ Ico (1 / 2 : ℝ) 1) :
    ∃ R : Diagram Y Y, IsRinged Y.cylinderDiagram R {flatDisk h r} ∧
      R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hY hY = E.rings.ring Y.evalObj := by
  obtain ⟨a, hra, ha⟩ := exists_between hr.2
  have ha0 : 0 < a := hr.1.trans hra
  have har : 2 * a * (r / (2 * a)) = r := mul_div_cancel₀ _ (by positivity)
  obtain ⟨R, hR, hRv⟩ := exists_ringed_row hY hc ⟨ha0, ha⟩ ⟨ha0, ha⟩ (r := r / (2 * a))
    ⟨div_pos hr.1 (by positivity), by rw [div_lt_iff₀ (by positivity)]; linarith⟩
    (by rwa [har])
  rw [image_midBox_flatDisk ha0, har, sub_self, mul_zero, add_zero] at hR
  obtain rfl | hh1 := hh.1.eq_or_lt
  · exact ⟨R, hR, hRv⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 * h - 1 := ⟨_, rfl⟩
  have hm0 : m ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hh.2]⟩
  obtain ⟨H, hH, hHf⟩ := exists_stackedAt (E.isRibbon_twistIso isRibbon_twist) hY hY hY
    Y.cylinderDiagram R hm0
  have h1 := (isRinged_cylinderDiagram hc).sup hR
    (isPart_of_forall one_pos le_rfl (by norm_num) hm0.1 le_rfl (by linarith [hm0.2])
      (ψ := heightMap fun z => m * z) fun x => by simp [heightMap])
    (isPart_of_forall one_pos le_rfl (by norm_num) (sub_pos.2 hm0.2) hm0.1.le (by linarith)
      (ψ := heightMap fun z => m + (1 - m) * z) fun x => by simp [heightMap, add_comm])
    (D := Y.cylinderDiagram) (R := H) (fun p hp q hq e => by
      have h2 := congrArg (fun x => x.2.2) e
      simp only [heightMap] at h2
      have h3 := mul_pos hm0.1 (sub_pos.2 hp.2.2)
      have h4 := mul_nonneg (sub_pos.2 hm0.2).le hq.1.2.2
      linarith) (fun p hp q hq e => by
      have h2 := congrArg (fun x => x.2.2) e
      simp only [heightMap] at h2
      have h3 := mul_nonneg hm0.1.le (sub_nonneg.2 hp.2.2.2)
      have h4 := mul_pos (sub_pos.2 hm0.2) hq.2.1
      simp only [Prod.snd_one] at h3
      linarith) (by
      rw [Boundary.figure_cylinderDiagram]
      exact cylinder_eq_sup Y hm0) hHf
  rw [image_empty, empty_union, image_singleton, image_flatDisk (h' := h) one_pos rfl fun x hx => by
      simp only [heightMap, one_mul, add_sub_cancel, hx.2]
      rw [hm]
      ring_nf, one_mul] at h1
  refine ⟨H, h1, ?_⟩
  rw [hH, hRv, (isCentredEvaluation_presentedVal _).vertical hY
    (Boundary.isVertical_cylinderDiagram _), Category.id_comp]

end Kirby.DiskValue

end
