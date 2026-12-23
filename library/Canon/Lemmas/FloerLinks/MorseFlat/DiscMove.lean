/-
The diamonds of a disc moved onto its round circles.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.RadialMove
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc

/-!
# Diamonds moved onto circles in a disc

The radial move from diamonds to round circles about any centre keeps the disc and everything
outside it, and is the end of an isotopy of the plane.

## Main definitions

* `FloerLinks.MorseFlat.moveAt`: the radial move about a centre.

## Main results

* `FloerLinks.MorseFlat.taxi_moveAt_symm_iff`: the diamond goes onto the circle.
* `FloerLinks.MorseFlat.exists_planeIsotopy_moveAt`: the isotopy.
-/

open Set FoamCat
open FoamCat.RoundCircle FoamCat.DrawnCurves

noncomputable section

namespace FloerLinks.MorseFlat

variable {r a b : ℝ} {c : ℝ × ℝ}

/-- A point is in the disc if and only if its Euclidean distance from the centre is small. -/
theorem mem_roundDisc_iff_eucl (hr : 0 ≤ r) {p : ℝ × ℝ} :
    p ∈ roundDisc c r ↔ eucl (p - c) ≤ r :=
  (Real.sqrt_le_left hr).symm

/-- The Euclidean distance from the centre is a given square root. -/
theorem eucl_sub_eq_sqrt_iff {p : ℝ × ℝ} {y : ℝ} (hy : 0 ≤ y) :
    eucl (p - c) = √y ↔ (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 = y :=
  Real.sqrt_inj (by positivity) hy

variable (c) in
/-- The move of the disc about `c` that carries the diamond of radius `a` onto the circle of
radius `b`. -/
def moveAt (h : RadiiOK r a b) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.addRight c).symm.trans
    ((radialMove RayScale.diamond RayScale.round h).trans (Homeomorph.addRight c))

/-- The move in the coordinates about the centre. -/
theorem moveAt_apply (h : RadiiOK r a b) (p : ℝ × ℝ) :
    moveAt c h p = radialMap RayScale.diamond RayScale.round r a b (p - c) + c := by
  simp [moveAt, radialMove, sub_eq_add_neg, Homeomorph.addRight_symm]

/-- Nothing moves outside the interior of the disc. -/
theorem moveAt_of_notMem (h : RadiiOK r a b) {p : ℝ × ℝ} (hp : p ∉ interior (roundDisc c r)) :
    moveAt c h p = p := by
  have hr : 0 ≤ r := h.nonneg_left.trans h.lt_left.le
  rw [moveAt_apply, radialMap_of_le _ _ h, sub_add_cancel]
  by_contra hn
  refine hp (lt_mem_interior ?_)
  have := pow_lt_pow_left₀ (not_le.1 hn) (eucl_nonneg _) two_ne_zero
  rwa [eucl_sq] at this

/-- The move keeps the disc. -/
theorem moveAt_mem_iff (h : RadiiOK r a b) {p : ℝ × ℝ} :
    moveAt c h p ∈ roundDisc c r ↔ p ∈ roundDisc c r := by
  by_cases hp : p ∈ interior (roundDisc c r)
  · refine iff_of_true (by_contra fun hn => ?_) (interior_subset hp)
    have := (moveAt c h).injective (moveAt_of_notMem h fun hi => hn (interior_subset hi))
    exact hn (this.symm ▸ interior_subset hp)
  · rw [moveAt_of_notMem h hp]

/-- The inverse move keeps the disc. -/
theorem moveAt_symm_mem_iff (h : RadiiOK r a b) {p : ℝ × ℝ} :
    (moveAt c h).symm p ∈ roundDisc c r ↔ p ∈ roundDisc c r := by
  rw [← moveAt_mem_iff h, Homeomorph.apply_symm_apply]

/-- The diamond of radius `a` goes onto the circle of radius `b`. -/
theorem taxi_moveAt_symm_iff (h : RadiiOK r a b) (p : ℝ × ℝ) :
    taxi ((moveAt c h).symm p - c) = a ↔ eucl (p - c) = b := by
  have e : (moveAt c h).symm p - c =
      (radialMove RayScale.diamond RayScale.round h).symm (p - c) := by
    simp [moveAt, sub_eq_add_neg, Homeomorph.addRight_symm]
  have hiff := radialMove_symm_mem_iff RayScale.diamond RayScale.round h (p - c)
  rw [e]
  generalize (radialMove RayScale.diamond RayScale.round h).symm (p - c) = q at hiff
  simp only [RayScale.round, mul_one] at hiff
  rw [← hiff]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [RayScale.diamond, taxi, eucl_zero]
  · have hT : taxi q ≠ 0 := fun h0 => hq (taxi_eq_zero h0)
    have he := (eucl_pos hq).ne'
    simp only [RayScale.diamond, if_neg hq]
    rw [← mul_div_assoc, eq_div_iff hT, mul_comm a, mul_right_inj' he]

/-- On the diamond the move is the radial chart. -/
theorem moveAt_add_smul (h : RadiiOK r a b) (ha : 0 < a) {v : ℝ × ℝ} (hv : taxi v = 1) :
    moveAt c h (c + a • v) = c + b • roundChart v := by
  have hv0 : v ≠ 0 := fun e => by simp [e, taxi] at hv
  have hav : a • v ≠ 0 := smul_ne_zero ha.ne' hv0
  have hκ : a * RayScale.diamond.toFun (a • v) = eucl (a • v) := by
    simp only [RayScale.diamond, if_neg hav]
    rw [taxi_smul ha.le, hv, mul_one, mul_div_cancel₀ _ ha.ne']
  have hμ : b * RayScale.round.toFun (a • v) = b := mul_one b
  have hs := h.scaled RayScale.diamond RayScale.round (a • v)
  have hm := moveRadius_self hs.nonneg_left hs.lt_left hs.zero_iff.1
  rw [hκ, hμ] at hm
  rw [moveAt_apply, add_sub_cancel_left, radialMap, hκ, hμ, hm, eucl_smul ha.le, smul_smul,
    roundChart_apply, hv, smul_smul, add_comm]
  congr 2
  field_simp

/-- With both radii zero nothing moves. -/
theorem moveAt_zero (h : RadiiOK r 0 0) (p : ℝ × ℝ) : moveAt c h p = p := by
  rw [moveAt_apply, radialMap]
  rcases eq_or_ne (p - c) 0 with e | e
  · rw [e, smul_zero, zero_add, ← sub_eq_zero.1 e]
  · rw [zero_mul, zero_mul, moveRadius_zero_zero, div_self (eucl_pos e).ne', one_smul,
      sub_add_cancel]

variable {ι : Type*} [TopologicalSpace ι] {A B : ι → ℝ}

/-- The move is continuous in the radii and the point. -/
theorem continuous_moveAt (hA : Continuous A) (hB : Continuous B)
    (h : ∀ i, RadiiOK r (A i) (B i)) :
    Continuous fun p : ι × (ℝ × ℝ) => moveAt c (h p.1) p.2 := by
  simp only [moveAt_apply]
  exact ((continuous_radialMap _ _ hA hB h).comp
    (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add continuous_const

/-- The move is the end of an isotopy of the plane. -/
theorem exists_planeIsotopy_moveAt (h : RadiiOK r a b) :
    ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = moveAt c h x := by
  have hu : ∀ t, RadiiOK r (clampUnit t * a) (clampUnit t * b) := fun t => by
    obtain ⟨h0, h1⟩ := clampUnit_mem t
    exact ⟨mul_nonneg h0 h.nonneg_left, mul_nonneg h0 h.nonneg_right,
      (mul_le_of_le_one_left h.nonneg_left h1).trans_lt h.lt_left,
      (mul_le_of_le_one_left h.nonneg_right h1).trans_lt h.lt_right,
      by simp [h.zero_iff]⟩
  refine ⟨⟨fun t => moveAt c (hu t), continuous_moveAt (continuous_clampUnit.mul continuous_const)
    (continuous_clampUnit.mul continuous_const) hu, fun x => ?_⟩, fun x => ?_⟩
  · simp only [moveAt_apply, clampUnit_zero, zero_mul]
    rw [← moveAt_apply (⟨le_rfl, le_rfl, h.nonneg_left.trans_lt h.lt_left,
      h.nonneg_left.trans_lt h.lt_left, Iff.rfl⟩ : RadiiOK r 0 0), moveAt_zero]
  · show moveAt c (hu 1) x = _
    simp only [moveAt_apply, clampUnit_one, one_mul]

end FloerLinks.MorseFlat

end
