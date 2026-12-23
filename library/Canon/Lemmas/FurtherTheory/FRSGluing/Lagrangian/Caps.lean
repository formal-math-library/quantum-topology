/-
Polar caps of the round sphere are contractible and their halves of annuli are path-connected.
-/
import Canon.Lemmas.FurtherTheory.FRSGluing.CutPieces
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Contractible

/-!
# The topology of polar caps

A polar cap of the round sphere is contracted to its pole along great circles, and the part of the
annulus on one side of the equator is path-connected.

## Main results

* `FurtherTheory.FRSGluing.contractibleSpace_polarCap`.
* `FurtherTheory.FRSGluing.isPathConnected_halfAnnulus`.
-/

open BordismB Set Topology
open DefectTQFT.FRS (pole side)
open DefectTQFT.RoundSphere
open DefectTQFT.RoundSheets (spacePoint sqLength_spacePoint ofSpace_spacePoint contMDiff_spacePoint)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FRSGluing

variable {ε : ℝ}

/-- The height of the radial projection of a point. -/
theorem height_ofSpace {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    height (ofSpace p) * Real.sqrt (sqLength p) = p.2.2 := by
  have h1 := DefectTQFT.RoundSheets.toE3_spacePoint (ofSpace p)
  rw [val_ofSpace hp, ← map_smul] at h1
  have h2 : spacePoint (ofSpace p) = _ := toE3_injective h1
  have h3 : Real.sqrt (sqLength p) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  rw [height, h2]
  simp only [Prod.smul_snd, smul_eq_mul]
  field_simp

/-- The point between a point and the pole. -/
def towardPole (b : Bool) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - t) * p.1, (1 - t) * p.2.1, (1 - t) * p.2.2 + t * side b)

theorem side_mul_side (b : Bool) : side b * side b = 1 := by
  cases b <;> simp [side]

/-- The squared length of a point between a point of the sphere and the pole. -/
theorem sqLength_towardPole (b : Bool) (t : ℝ) (u : S2) :
    sqLength (towardPole b t (spacePoint u)) =
      (1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + side b * height u) := by
  have h1 : (spacePoint u).1 ^ 2 + (spacePoint u).2.1 ^ 2 + (spacePoint u).2.2 ^ 2 = 1 :=
    sqLength_spacePoint u
  have h2 := side_mul_side b
  simp only [sqLength, towardPole, height]
  linear_combination (1 - t) ^ 2 * h1 + t ^ 2 * h2

theorem sqLength_towardPole_pos {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : S2}
    (hu : -1 < side b * height u) : 0 < sqLength (towardPole b t (spacePoint u)) := by
  rw [sqLength_towardPole]
  obtain ⟨h0, h1⟩ := ht
  have hs : 0 < 1 + side b * height u := by linarith
  rcases eq_or_ne t (1 / 2) with rfl | hne
  · norm_num
    linarith
  · have h2 : 0 < (1 - 2 * t) ^ 2 := by
      refine pow_two_pos_of_ne_zero fun h => hne ?_
      linarith
    have h3 : 0 ≤ 2 * t * (1 - t) * (1 + side b * height u) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hs.le
    linarith

theorem abs_side_mul_height_le (b : Bool) (u : S2) :
    side b * height u ≤ 1 ∧ -1 ≤ side b * height u := by
  have h1 : (spacePoint u).1 ^ 2 + (spacePoint u).2.1 ^ 2 + height u ^ 2 = 1 :=
    sqLength_spacePoint u
  have h2 := side_mul_side b
  constructor <;> nlinarith [sq_nonneg (spacePoint u).1, sq_nonneg (spacePoint u).2.1,
    sq_nonneg (side b * height u), sq_nonneg (side b * height u - 1),
    sq_nonneg (side b * height u + 1)]

/-- On the way to the pole the height grows. -/
theorem side_mul_height_le_towardPole {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u : S2}
    (hu : -1 < side b * height u) :
    side b * height u ≤ side b * height (ofSpace (towardPole b t (spacePoint u))) := by
  have hL := sqLength_towardPole_pos ht hu
  have h1 := height_ofSpace hL
  have hq := sqLength_towardPole b t u
  set L := sqLength (towardPole b t (spacePoint u)) with hLdef
  set s := side b * height u with hs
  set h := side b * height (ofSpace (towardPole b t (spacePoint u))) with hh
  obtain ⟨h0, h1'⟩ := ht
  obtain ⟨hs1, hs2⟩ := abs_side_mul_height_le b u
  have hr := Real.sqrt_pos.2 hL
  have hr2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
  have e : h * Real.sqrt L = (1 - t) * s + t := by
    have h2 := side_mul_side b
    have h3 : (towardPole b t (spacePoint u)).2.2 = (1 - t) * height u + t * side b := rfl
    rw [h3] at h1
    rw [hh, hs]
    linear_combination side b * h1 + t * h2
  by_contra hlt
  rw [not_le] at hlt
  have h4 : (1 - t) * s + t < s * Real.sqrt L := e ▸ mul_lt_mul_of_pos_right hlt hr
  rcases le_or_gt 0 s with h5 | h5
  · have h6 : L ≤ 1 := by
      rw [hq]
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1')]
    have h7 : Real.sqrt L ≤ 1 := Real.sqrt_le_one.2 h6
    nlinarith [mul_le_mul_of_nonneg_left h7 h5, mul_nonneg h0 (sub_nonneg.2 hs1)]
  · have h6 : (1 - t) * s + t < 0 := h4.trans (mul_neg_of_neg_of_pos h5 hr)
    have h7 : s ^ 2 * L < ((1 - t) * s + t) ^ 2 := by
      nlinarith [mul_neg_of_neg_of_pos h5 hr]
    rw [hq] at h7
    have h8 : 0 ≤ t * (1 - s ^ 2) := mul_nonneg h0 (by nlinarith)
    nlinarith [mul_nonneg h8 (by linarith : 0 ≤ -(t + 2 * ((1 - t) * s)))]

/-- **A polar cap is contractible.** -/
theorem contractibleSpace_polarCap (h0 : 0 < ε) (hε : ε < 1) (b : Bool) :
    ContractibleSpace (polarCap ε b) := by
  have hu : ∀ u : polarCap ε b, -1 < side b * height u.1 := fun u =>
    (neg_lt_neg hε).trans u.2
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨ofSpace (pole b), ?_⟩, ⟨
    { toFun := fun q => ⟨ofSpace (towardPole b q.1 (spacePoint q.2.1)), ?_⟩
      continuous_toFun := ?_
      map_zero_left := fun u => Subtype.ext ?_
      map_one_left := fun u => Subtype.ext ?_ }⟩⟩
  · show -ε < side b * height (ofSpace (pole b))
    have hp : sqLength (pole b) = 1 := by cases b <;> simp [sqLength, pole]
    rw [height, spacePoint_ofSpace_of_sqLength hp]
    have : side b * (pole b).2.2 = 1 := by cases b <;> simp [side, pole]
    linarith
  · exact q.2.2.trans_le (side_mul_height_le_towardPole ⟨q.1.2.1, q.1.2.2⟩ (hu q.2))
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q => ?_) _
    refine (contMDiffAt_ofSpace
      (sqLength_towardPole_pos ⟨q.1.2.1, q.1.2.2⟩ (hu q.2))).continuousAt.comp
      (f := fun q : unitInterval × polarCap ε b => towardPole b q.1 (spacePoint q.2.1)) ?_
    have hc : Continuous fun q : unitInterval × polarCap ε b => spacePoint q.2.1 :=
      contMDiff_spacePoint.continuous.comp (continuous_subtype_val.comp continuous_snd)
    refine Continuous.continuousAt ?_
    unfold towardPole
    fun_prop
  · have e : towardPole b ((0 : unitInterval) : ℝ) (spacePoint u.1) = spacePoint u.1 := by
      simp [towardPole]
    show ofSpace (towardPole b ((0 : unitInterval) : ℝ) (spacePoint u.1)) = u.1
    rw [e, ofSpace_spacePoint]
  · have e : towardPole b ((1 : unitInterval) : ℝ) (spacePoint u.1) = pole b := by
      cases b <;> simp [towardPole, pole, side]
    show ofSpace (towardPole b ((1 : unitInterval) : ℝ) (spacePoint u.1)) = ofSpace (pole b)
    rw [e]

/-- The part of the annulus on the outer side of the equator, for the cap of the side `b`. -/
def halfAnnulus (ε : ℝ) (b : Bool) : Set S2 :=
  {u | -ε < side b * height u ∧ side b * height u < 0}

/-- **One half of the annulus is path-connected.** -/
theorem isPathConnected_halfAnnulus (h0 : 0 < ε) (h1 : ε < 1) (b : Bool) :
    IsPathConnected (halfAnnulus ε b) := by
  let g : ℝ × ℝ → ℝ × ℝ × ℝ := fun q =>
    (Real.sqrt (1 - q.2 ^ 2) * Real.cos q.1, Real.sqrt (1 - q.2 ^ 2) * Real.sin q.1, side b * q.2)
  have hg : ∀ q : ℝ × ℝ, q.2 ∈ Ioo (-ε) 0 → sqLength (g q) = 1 := fun q hq => by
    have h2 : 0 ≤ 1 - q.2 ^ 2 := by nlinarith [hq.1, hq.2]
    have h3 := Real.sq_sqrt h2
    have h4 := side_mul_side b
    simp only [sqLength, g]
    linear_combination h3 + Real.sqrt (1 - q.2 ^ 2) ^ 2 * Real.sin_sq_add_cos_sq q.1 + q.2 ^ 2 * h4
  have hpre : IsPathConnected ((univ : Set ℝ) ×ˢ Ioo (-ε) 0) :=
    (convex_univ.prod (convex_Ioo _ _)).isPathConnected
      ⟨(0, -ε / 2), mem_univ _, by constructor <;> simp <;> linarith⟩
  have himg : halfAnnulus ε b = (ofSpace ∘ g) '' ((univ : Set ℝ) ×ˢ Ioo (-ε) 0) := by
    ext u
    constructor
    · intro hu
      have h2 : (spacePoint u).1 ^ 2 + (spacePoint u).2.1 ^ 2 + height u ^ 2 = 1 :=
        sqLength_spacePoint u
      have h3 := side_mul_side b
      have h4 : (side b * height u) ^ 2 = height u ^ 2 := by linear_combination height u ^ 2 * h3
      let z : ℂ := ⟨(spacePoint u).1, (spacePoint u).2.1⟩
      have hz : ‖z‖ = Real.sqrt (1 - (side b * height u) ^ 2) := by
        rw [h4, Complex.norm_def, Complex.normSq_apply]
        congr 1
        simp only [z]
        linarith
      refine ⟨(z.arg, side b * height u), ⟨mem_univ _, hu⟩, ?_⟩
      have e : g (z.arg, side b * height u) = spacePoint u := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · show Real.sqrt (1 - (side b * height u) ^ 2) * Real.cos z.arg = _
          rw [← hz, Complex.norm_mul_cos_arg]
        · show Real.sqrt (1 - (side b * height u) ^ 2) * Real.sin z.arg = _
          rw [← hz, Complex.norm_mul_sin_arg]
        · show side b * (side b * height u) = height u
          rw [← mul_assoc, h3, one_mul]
      exact (congrArg ofSpace e).trans (ofSpace_spacePoint u)
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      have e : height ((ofSpace ∘ g) q) = side b * q.2 := by
        rw [height, Function.comp_apply, spacePoint_ofSpace_of_sqLength (hg q hq)]
      show -ε < side b * height ((ofSpace ∘ g) q) ∧ side b * height ((ofSpace ∘ g) q) < 0
      rw [e, ← mul_assoc, side_mul_side, one_mul]
      exact hq
  rw [himg]
  refine hpre.image' fun q hq => ContinuousAt.continuousWithinAt ?_
  refine (contMDiffAt_ofSpace (by rw [hg q hq.2]; exact one_pos)).continuousAt.comp (f := g) ?_
  refine Continuous.continuousAt ?_
  simp only [g]
  fun_prop

end FurtherTheory.FRSGluing
