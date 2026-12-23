/-
A half strip as a corner without its vertex.
-/
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The corner of a square

The unit square without its corner at the origin is a half strip: the sides that meet in this corner
are the sides of the strip, and the corner is its end at infinity.

## Main definitions and results

* `FurtherNotions.toStrip`, `FurtherNotions.ofStrip`: the two maps.
* `FurtherNotions.toStrip_ofStrip`, `FurtherNotions.ofStrip_toStrip`: they are inverse to each other.
-/

open scoped Topology NNReal
open Set Topology

noncomputable section

namespace FurtherNotions

/-- The greater coordinate of a point of the unit square. -/
def maxCoord (q : unitInterval × unitInterval) : ℝ := max q.1 q.2

/-- The greater coordinate vanishes at the origin only. -/
theorem maxCoord_pos {q : unitInterval × unitInterval} (hq : q ≠ 0) : 0 < maxCoord q := by
  refine lt_of_not_ge fun h => hq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · exact le_antisymm ((le_max_left _ _).trans h) q.1.2.1
  · exact le_antisymm ((le_max_right _ _).trans h) q.2.2.1

/-- The point of the half strip over a point of the unit square other than the origin. -/
def toStrip (q : unitInterval × unitInterval) : unitInterval × ℝ≥0 :=
  (⟨(1 + (q.1 - q.2) / maxCoord q) / 2, by
    have h : |((q.1 : ℝ) - q.2) / maxCoord q| ≤ 1 := by
      have h₁ := q.1.2.1
      have h₂ := q.2.2.1
      have h₃ : (q.1 : ℝ) ≤ maxCoord q := le_max_left _ _
      have h₄ : (q.2 : ℝ) ≤ maxCoord q := le_max_right _ _
      rw [abs_div, abs_of_nonneg (h₁.trans h₃)]
      exact div_le_one_of_le₀ (abs_le.2 ⟨by linarith, by linarith⟩) (h₁.trans h₃)
    exact ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩⟩,
    ((maxCoord q)⁻¹ - 1).toNNReal)

/-- A number between `0` and `1`, divided by one not less than `1`. -/
theorem min_div_mem {a : ℝ} (ha : 0 ≤ a) (t : ℝ≥0) : min 1 a / (1 + t) ∈ unitInterval :=
  ⟨div_nonneg (le_min zero_le_one ha) (by positivity), div_le_one_of_le₀
    ((min_le_left _ _).trans (le_add_of_nonneg_right t.2)) (by positivity)⟩

/-- The point of the unit square over a point of the half strip. -/
def ofStrip (p : unitInterval × ℝ≥0) : unitInterval × unitInterval :=
  (⟨_, min_div_mem (a := 2 * p.1) (by linarith [p.1.2.1]) p.2⟩,
    ⟨_, min_div_mem (a := 2 * (1 - p.1)) (by linarith [p.1.2.2]) p.2⟩)

/-- The greater coordinate is the reciprocal of the height. -/
theorem maxCoord_ofStrip (p : unitInterval × ℝ≥0) : maxCoord (ofStrip p) = (1 + (p.2 : ℝ))⁻¹ := by
  have h : max (min 1 (2 * (p.1 : ℝ))) (min 1 (2 * (1 - p.1))) = 1 := by
    rcases le_total (1 : ℝ) (2 * p.1) with h | h
    · rw [min_eq_left h, max_eq_left (min_le_left _ _)]
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (1 - p.1)), max_eq_right (min_le_left _ _)]
  show max (_ / (1 + (p.2 : ℝ))) (_ / (1 + (p.2 : ℝ))) = _
  rw [max_div_div_right (by positivity), h, one_div]

/-- A point over the half strip is not the origin. -/
theorem ofStrip_ne_zero (p : unitInterval × ℝ≥0) : ofStrip p ≠ 0 := fun h => by
  have := maxCoord_ofStrip p
  rw [h, maxCoord] at this
  have h' : (0 : ℝ) < (1 + (p.2 : ℝ))⁻¹ := by positivity
  simp [← this] at h'

/-- From the half strip to the square and back. -/
theorem toStrip_ofStrip (p : unitInterval × ℝ≥0) : toStrip (ofStrip p) = p := by
  have h : min 1 (2 * (p.1 : ℝ)) - min 1 (2 * (1 - (p.1 : ℝ))) = 2 * (p.1 : ℝ) - 1 := by
    rcases le_total (1 : ℝ) (2 * p.1) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_left (by linarith)]
  refine Prod.ext (Subtype.ext ?_) (NNReal.eq ?_)
  · show (1 + (_ / (1 + (p.2 : ℝ)) - _ / (1 + (p.2 : ℝ))) / maxCoord (ofStrip p)) / 2 = _
    rw [maxCoord_ofStrip, ← sub_div, h]
    field_simp
    ring
  · show (((maxCoord (ofStrip p))⁻¹ - 1).toNNReal : ℝ) = _
    rw [maxCoord_ofStrip, inv_inv, add_sub_cancel_left, Real.toNNReal_coe]

/-- The first coordinate of a point of the square, from the greater one and the difference. -/
theorem min_div_max {a b : ℝ} (h : 0 < max a b) :
    min 1 (2 * ((1 + (a - b) / max a b) / 2)) / (max a b)⁻¹ = a := by
  rw [mul_div_cancel₀ _ two_ne_zero, div_inv_eq_mul]
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab] at h ⊢
    rw [min_eq_right (add_le_iff_nonpos_right _ |>.2 (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 hab) h.le))]
    field_simp
    ring
  · rw [max_eq_left hab] at h ⊢
    rw [min_eq_left (le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hab) h.le)), one_mul]

/-- From the square to the half strip and back. -/
theorem ofStrip_toStrip {q : unitInterval × unitInterval} (hq : q ≠ 0) :
    ofStrip (toStrip q) = q := by
  have hm := maxCoord_pos hq
  have h1 : maxCoord q ≤ 1 := max_le q.1.2.2 q.2.2.2
  have ht : 1 + ((toStrip q).2 : ℝ) = (maxCoord q)⁻¹ := by
    show 1 + (((maxCoord q)⁻¹ - 1).toNNReal : ℝ) = _
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (one_le_inv₀ hm |>.2 h1)), add_sub_cancel]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show min 1 (2 * ((1 + ((q.1 : ℝ) - q.2) / maxCoord q) / 2)) / (1 + ((toStrip q).2 : ℝ)) = _
    rw [ht]
    exact min_div_max hm
  · show min 1 (2 * (1 - (1 + ((q.1 : ℝ) - q.2) / maxCoord q) / 2)) / (1 + ((toStrip q).2 : ℝ)) = _
    rw [ht, maxCoord, max_comm] at *
    refine Eq.trans (congrArg (fun x => min 1 (2 * x) / _) ?_) (min_div_max hm)
    ring

/-- **The corner.**  The unit square without the origin is homeomorphic to the half strip. -/
def cornerStrip : {q : unitInterval × unitInterval // q ≠ 0} ≃ₜ unitInterval × ℝ≥0 where
  toFun q := toStrip q
  invFun p := ⟨ofStrip p, ofStrip_ne_zero p⟩
  left_inv q := Subtype.ext (ofStrip_toStrip q.2)
  right_inv := toStrip_ofStrip
  continuous_toFun := by
    have hm : Continuous fun q : {q : unitInterval × unitInterval // q ≠ 0} => maxCoord q := by
      unfold maxCoord
      fun_prop
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_real_toNNReal.comp
      ((hm.inv₀ fun q => (maxCoord_pos q.2).ne').sub continuous_const))
    exact (continuous_const.add (Continuous.div (by fun_prop) hm
      fun q => (maxCoord_pos q.2).ne')).div_const 2
  continuous_invFun := by
    have h (p : unitInterval × ℝ≥0) : 1 + (p.2 : ℝ) ≠ 0 := by positivity
    refine Continuous.subtype_mk
      (Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)) _
    · exact Continuous.div (by fun_prop) (by fun_prop) h
    · exact Continuous.div (by fun_prop) (by fun_prop) h

/-- The coordinates vanish on one side. -/
theorem min_div_eq_zero_iff {a : ℝ} (ha : 0 ≤ a) (t : ℝ≥0) :
    min 1 (2 * a) / (1 + (t : ℝ)) = 0 ↔ a = 0 := by
  rw [div_eq_zero_iff, or_iff_left (by positivity)]
  constructor
  · intro h
    rcases min_choice 1 (2 * a) with h' | h'
    · exact absurd (h'.symm.trans h) one_ne_zero
    · linarith [h'.symm.trans h]
  · rintro rfl
    simp

/-- The first side of the half strip is the first side of the corner. -/
theorem cornerStrip_fst_eq_zero_iff (q : {q : unitInterval × unitInterval // q ≠ 0}) :
    (cornerStrip q).1 = 0 ↔ q.1.1 = 0 := by
  obtain ⟨p, rfl⟩ := cornerStrip.symm.surjective q
  rw [Homeomorph.apply_symm_apply, Subtype.ext_iff, Subtype.ext_iff]
  exact (min_div_eq_zero_iff p.1.2.1 p.2).symm

/-- The second side of the half strip is the second side of the corner. -/
theorem cornerStrip_fst_eq_one_iff (q : {q : unitInterval × unitInterval // q ≠ 0}) :
    (cornerStrip q).1 = 1 ↔ q.1.2 = 0 := by
  obtain ⟨p, rfl⟩ := cornerStrip.symm.surjective q
  rw [Homeomorph.apply_symm_apply, Subtype.ext_iff, Subtype.ext_iff]
  exact (eq_comm.trans sub_eq_zero.symm).trans
    (min_div_eq_zero_iff (sub_nonneg.2 p.1.2.2) p.2).symm

end FurtherNotions
