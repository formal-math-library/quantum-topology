/-
Dilations of space, extended to the 3-sphere, are isotopic to the identity.
-/
import Canon.Lemmas.Knot.StereoIsotopy
import Canon.Lemmas.Topology.Isotopy
import Canon.Lemmas.TwoBridgeCover.LensCover

/-!
# Dilations of the 3-sphere

A dilation of `ℝ³` extends to the 3-sphere, where it moves the points along the great circles
through the two poles.  Changing the factor gives an isotopy to the identity.

## Main results

* `Knot.exists_isotopicB_refl_dilation`
-/

open Metric Set Function
open Knot.TwoBridgeCover (sum_sq_eq_one mem_sphere_four)

noncomputable section

namespace Knot

/-- The denominator of a dilation is positive. -/
theorem dilation_den_pos {c : ℝ} (hc : 0 < c) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 < c ^ 2 + 1 + (c ^ 2 - 1) * x.1 3 := by
  have h := sum_sq_eq_one x
  have h1 : x.1 3 ≤ 1 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
  have h2 : -1 ≤ x.1 3 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 2)]
  have h3 : 0 < c ^ 2 := by positivity
  rcases eq_or_lt_of_le h1 with e | e
  · rw [e]; linarith
  · nlinarith

/-- The dilation of space by the factor `c`, extended to the 3-sphere. -/
def dilation (c : {c : ℝ // 0 < c}) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[2 * c * x.1 0 / (c ^ 2 + 1 + (c ^ 2 - 1) * x.1 3),
    2 * c * x.1 1 / (c ^ 2 + 1 + (c ^ 2 - 1) * x.1 3),
    2 * c * x.1 2 / (c ^ 2 + 1 + (c ^ 2 - 1) * x.1 3),
    (c ^ 2 - 1 + (c ^ 2 + 1) * x.1 3) / (c ^ 2 + 1 + (c ^ 2 - 1) * x.1 3)], mem_sphere_four (by
      have h := (dilation_den_pos c.2 x).ne'
      field_simp
      linear_combination (2 * (c : ℝ)) ^ 2 * sum_sq_eq_one x)⟩

/-- The coordinates of a dilated point. -/
theorem coe_dilation (c : {c : ℝ // 0 < c}) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (dilation c x).1 = !₂[2 * c * x.1 0 / (c ^ 2 + 1 + (c ^ 2 - 1) * x.1 3),
      2 * c * x.1 1 / (c ^ 2 + 1 + (c ^ 2 - 1) * x.1 3),
      2 * c * x.1 2 / (c ^ 2 + 1 + (c ^ 2 - 1) * x.1 3),
      (c ^ 2 - 1 + (c ^ 2 + 1) * x.1 3) / (c ^ 2 + 1 + (c ^ 2 - 1) * x.1 3)] := rfl

/-- The dilation of a point of space. -/
theorem dilation_stereoInv (c : {c : ℝ // 0 < c}) (q : EuclideanSpace ℝ (Fin 3)) :
    dilation c (stereoInv q) = stereoInv ((c : ℝ) • q) := by
  have hn : ‖(c : ℝ) • q‖ ^ 2 = (c : ℝ) ^ 2 * ‖q‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg c.2.le, mul_pow]
  have h1 : ‖q‖ ^ 2 + 1 ≠ 0 := by positivity
  have h2 : (c : ℝ) ^ 2 * ‖q‖ ^ 2 + 1 ≠ 0 := by positivity
  have h3 : (c : ℝ) ^ 2 + 1 + ((c : ℝ) ^ 2 - 1) * ((‖q‖ ^ 2 - 1) / (‖q‖ ^ 2 + 1)) =
      2 * ((c : ℝ) ^ 2 * ‖q‖ ^ 2 + 1) / (‖q‖ ^ 2 + 1) := by
    field_simp
    ring
  refine Subtype.ext ?_
  rw [stereoInv_apply, hn, coe_dilation, stereoInv_apply]
  ext i
  fin_cases i <;> (simp [h3]; field_simp; try ring)

/-- A dilation fixes the pole. -/
theorem dilation_spherePole (c : {c : ℝ // 0 < c}) : dilation c spherePole = spherePole := by
  have h : (c : ℝ) ^ 2 ≠ 0 := by have := c.2; positivity
  refine Subtype.ext ?_
  rw [coe_dilation]
  ext i
  fin_cases i
  · simp [spherePole]
  · simp [spherePole]
  · simp [spherePole]
  · have h3 : spherePole.1 3 = 1 := by simp [spherePole]
    simp only [Fin.isValue, Matrix.cons_val, Fin.reduceFinMk, h3]
    rw [div_eq_one_iff_eq (by intro h'; apply h; linarith)]
    ring

/-- Dilations compose. -/
theorem dilation_dilation (c d : {c : ℝ // 0 < c}) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    dilation c (dilation d x) = dilation ⟨c * d, mul_pos c.2 d.2⟩ x := by
  rcases eq_spherePole_or_exists_stereoInv x with rfl | ⟨q, rfl⟩
  · simp only [dilation_spherePole]
  · simp only [dilation_stereoInv, smul_smul]

/-- Dilations depend continuously on the factor and the point. -/
theorem continuous_dilation : Continuous (uncurry dilation) := by
  have h : ∀ i : Fin 4,
      Continuous fun p : {c : ℝ // 0 < c} × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.2.1 i :=
    fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
      (continuous_subtype_val.comp continuous_snd)
  have hc : Continuous fun p : {c : ℝ // 0 < c} × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hd : ∀ p : {c : ℝ // 0 < c} × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (p.1 : ℝ) ^ 2 + 1 + ((p.1 : ℝ) ^ 2 - 1) * p.2.1 3 ≠ 0 := fun p =>
    (dilation_den_pos p.1.2 p.2).ne'
  have hden : Continuous fun p : {c : ℝ // 0 < c} × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (p.1 : ℝ) ^ 2 + 1 + ((p.1 : ℝ) ^ 2 - 1) * p.2.1 3 :=
    ((hc.pow 2).add continuous_const).add (((hc.pow 2).sub continuous_const).mul (h 3))
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact ((continuous_const.mul hc).mul (h 0)).div hden hd
  · exact ((continuous_const.mul hc).mul (h 1)).div hden hd
  · exact ((continuous_const.mul hc).mul (h 2)).div hden hd
  · exact (((hc.pow 2).sub continuous_const).add
      (((hc.pow 2).add continuous_const).mul (h 3))).div hden hd

/-- A dilation of space extends to a homeomorphism of the 3-sphere that is isotopic to the
identity. -/
theorem exists_isotopicB_refl_dilation {c : ℝ} (hc : 0 < c) :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      D.IsotopicB (Homeomorph.refl _) ∧ D spherePole = spherePole ∧
        ∀ q, D (stereoInv q) = stereoInv (c • q) := by
  have hone : ∀ x, dilation ⟨1, one_pos⟩ x = x := fun x => by
    rcases eq_spherePole_or_exists_stereoInv x with rfl | ⟨q, rfl⟩
    · exact dilation_spherePole _
    · rw [dilation_stereoInv, one_smul]
  have hh : ∀ d : {c : ℝ // 0 < c}, IsHomeomorph (dilation d) := fun d => by
    refine isHomeomorph_iff_continuous_bijective.2
      ⟨continuous_dilation.comp (Continuous.prodMk_right d), bijective_iff_has_inverse.2
        ⟨dilation ⟨(d : ℝ)⁻¹, inv_pos.2 d.2⟩, fun x => ?_, fun x => ?_⟩⟩
    · rw [dilation_dilation]
      simpa only [inv_mul_cancel₀ d.2.ne'] using hone x
    · rw [dilation_dilation]
      simpa only [mul_inv_cancel₀ d.2.ne'] using hone x
  have hpos : ∀ t : unitInterval, 0 < 1 - (t : ℝ) + t * c := fun t => by
    rcases eq_or_lt_of_le t.2.2 with h | h
    · rw [h]; linarith
    · have := mul_nonneg t.2.1 hc.le
      linarith
  refine ⟨(hh ⟨c, hc⟩).homeomorph _, Homeomorph.IsotopicB.symm (Homeomorph.isotopic_iff.2
    ⟨⟨fun p => dilation ⟨1 - (p.1 : ℝ) + p.1 * c, hpos p.1⟩ p.2, continuous_dilation.comp
      (Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) continuous_snd)⟩,
      fun x => ?_, fun x => ?_, fun t => hh ⟨1 - (t : ℝ) + t * c, hpos t⟩⟩), dilation_spherePole _,
    fun q => dilation_stereoInv _ q⟩
  · exact (congrArg (fun d => dilation d x) (Subtype.ext (by simp))).trans (hone x)
  · exact congrArg (fun d => dilation d x) (Subtype.ext (by simp))

end Knot
