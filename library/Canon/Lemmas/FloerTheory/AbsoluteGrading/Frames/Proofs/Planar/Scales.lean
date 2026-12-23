/-
The factors by which the radii round the circles of the standard surface are opened.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Planar.Opening
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# The factors of the opened radii

The opened radii divided by the old ones, as functions of the factor of the circle and the height,
their differentials, and the inequality between these and the slope of the surface that makes the
opened map an immersion.

## Main definitions

* `FloerTheory.AbsoluteGrading.Planar.holeScale`, `rimScale`: the factors.

## Main results

* `FloerTheory.AbsoluteGrading.Planar.eq_zero_of_radial`: a vector along the surface that a radial
  map kills.
* `FloerTheory.AbsoluteGrading.Planar.exists_hasDerivAt_holeScale`,
  `exists_hasDerivAt_rimScale`: the partial derivatives of the factors.
-/

open Set Real Canon.HandlebodyProfile
open scoped ContDiff Topology

noncomputable section

namespace FloerTheory.AbsoluteGrading.Planar

/-- The factor at a hole. -/
def holeScale (f h : ℝ) : ℝ := holeRadius f h / √(1 + f)

/-- The factor at the outer circle of radius `R`. -/
def rimScale (R f h : ℝ) : ℝ := rimRadius R f h / √(R ^ 2 - f)

variable {f h R : ℝ}

/-- Away from the collar of a hole the factor is one. -/
theorem holeScale_of_half_le (hf : 1 / 2 ≤ f) (h : ℝ) : holeScale f h = 1 := by
  rw [holeScale, holeRadius_of_half_le hf, div_self (sqrt_pos.2 (by linarith)).ne']

/-- Away from the outer collar the factor is one. -/
theorem rimScale_of_half_le (hf : 1 / 2 ≤ f) (hf' : f < R ^ 2) (h : ℝ) : rimScale R f h = 1 := by
  rw [rimScale, rimRadius_of_half_le hf, div_self (sqrt_pos.2 (by linarith)).ne']

/-- The factor at a hole is smooth. -/
theorem contDiffAt_holeScale (hf : 0 ≤ f) (hh : 0 ≤ h) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => holeScale p.1 p.2) (f, h) :=
  (contDiffAt_holeRadius hf hh).div ((contDiffAt_const.add contDiffAt_fst).sqrt
    (show 1 + f ≠ 0 by linarith)) (sqrt_pos.2 (show 0 < 1 + f by linarith)).ne'

/-- The factor at the outer circle is smooth. -/
theorem contDiffAt_rimScale (hh : -√edge < h) (hf' : f < R ^ 2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rimScale R p.1 p.2) (f, h) :=
  (contDiffAt_rimRadius hh hf').div ((contDiffAt_const.sub contDiffAt_fst).sqrt
    (show R ^ 2 - f ≠ 0 by linarith)) (sqrt_pos.2 (show 0 < R ^ 2 - f by linarith)).ne'

/-- The partial derivatives of a differentiable function of two variables give its
differential. -/
theorem fderiv_apply_eq {s : ℝ → ℝ → ℝ}
    (hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => s p.1 p.2) (f, h)) {u v : ℝ}
    (hu : HasDerivAt (s · h) u f) (hv : HasDerivAt (s f ·) v h) (x y : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (f, h) (x, y) = x * u + y * v := by
  set L := fderiv ℝ (fun p : ℝ × ℝ => s p.1 p.2) (f, h)
  have e1 : u = L (1, 0) :=
    hu.unique (HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, h)) f hd.hasFDerivAt
      ((hasDerivAt_id' f).prodMk (hasDerivAt_const f h)))
  have e2 : v = L (0, 1) :=
    hv.unique (HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (f, y)) h hd.hasFDerivAt
      ((hasDerivAt_const h f).prodMk (hasDerivAt_id' h)))
  have e : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by simp
  rw [e, map_add, map_smul, map_smul, e1, e2, smul_eq_mul, smul_eq_mul]

/-- **A radial map along the surface**: with `s` its factor, `ρ` the radius, so `ρ² = t s²` for
the squared old radius `t`, a vector of factor change `df` and height change `dh` along the
surface that is killed (`a s + ds = 0`, `df = k a t`) vanishes, if twice the height times the
slope of the radius and the slope of the profile times that across the surface do not cancel. -/
theorem eq_zero_of_radial {s su sv t k ρu ρv slope df dh a : ℝ} (ht : 0 < t) (hk : k ≠ 0)
    (hkill : a * s + (df * su + dh * sv) = 0) (hdf : df = k * a * t)
    (hu : ρu = √t * (s / (k * t) + su)) (hv : ρv = √t * sv) (hsurf : slope * df = 2 * h * dh)
    (hne : 2 * h * ρu + slope * ρv ≠ 0) (hv0 : ρv ≠ 0) : df = 0 ∧ dh = 0 ∧ a = 0 := by
  have h1 : df * ρu + dh * ρv = 0 := by
    rw [hu, hv]
    have : df * (s / (k * t)) = a * s := by rw [hdf]; field_simp
    linear_combination √t * hkill + √t * this
  have h2 : df * (2 * h * ρu + slope * ρv) = 0 := by
    linear_combination (2 * h) * h1 + ρv * hsurf
  have hdf0 : df = 0 := (mul_eq_zero.1 h2).resolve_right hne
  refine ⟨hdf0, ?_, ?_⟩
  · rw [hdf0, zero_mul, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_right hv0
  · rw [hdf0] at hdf
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 hdf.symm).resolve_right ht.ne')).resolve_left hk)

/-- The partial derivatives of the factor at a hole, in terms of those of the radius. -/
theorem exists_hasDerivAt_holeScale (hf : 0 ≤ f) (hh : 0 ≤ h) : ∃ su sv ρu ρv : ℝ,
    HasDerivAt (holeScale · h) su f ∧ HasDerivAt (holeScale f ·) sv h ∧ 0 < ρu ∧ 0 ≤ ρv ∧
      (f < 1 / 2 → 0 < ρv) ∧ ρu = √(1 + f) * (holeScale f h / (2 * (1 + f)) + su) ∧
      ρv = √(1 + f) * sv := by
  obtain ⟨ρu, ρv, hu, hv, h1, h2, h3⟩ := exists_hasDerivAt_holeRadius hf hh
  have hs : 0 < √(1 + f) := sqrt_pos.2 (by linarith)
  have hsq := ((hasDerivAt_id' f).const_add 1).sqrt (show 1 + f ≠ 0 by linarith)
  refine ⟨_, _, ρu, ρv, hu.div hsq hs.ne', hv.div_const _, h1, h2, h3, ?_, ?_⟩
  · have ht : √(1 + f) ^ 2 = 1 + f := sq_sqrt (by linarith)
    simp only [holeScale]
    field_simp
    rw [ht]
    ring
  · field_simp

/-- The partial derivatives of the factor at the outer circle, in terms of those of the radius. -/
theorem exists_hasDerivAt_rimScale (hR : 1 ≤ R) (hf : 0 ≤ f) (hf' : f < R ^ 2)
    (hh : -√edge < h) : ∃ su sv ρu ρv : ℝ,
    HasDerivAt (rimScale R · h) su f ∧ HasDerivAt (rimScale R f ·) sv h ∧ ρu < 0 ∧ ρv ≤ 0 ∧
      (f < 1 / 2 → ρv < 0) ∧
      ρu = √(R ^ 2 - f) * (rimScale R f h / (-2 * (R ^ 2 - f)) + su) ∧
      ρv = √(R ^ 2 - f) * sv := by
  obtain ⟨ρu, ρv, hu, hv, h1, h2, h3⟩ := exists_hasDerivAt_rimRadius hR hf hf' hh
  have hs : 0 < √(R ^ 2 - f) := sqrt_pos.2 (by linarith)
  have hsq := ((hasDerivAt_id' f).const_sub (R ^ 2)).sqrt (show R ^ 2 - f ≠ 0 by linarith)
  refine ⟨_, _, ρu, ρv, hu.div hsq hs.ne', hv.div_const _, h1, h2, h3, ?_, ?_⟩
  · have ht : √(R ^ 2 - f) ^ 2 = R ^ 2 - f := sq_sqrt (by linarith)
    have hne : R ^ 2 - f ≠ 0 := by linarith
    simp only [rimScale]
    field_simp
    rw [ht]
    field_simp
    ring
  · field_simp

end FloerTheory.AbsoluteGrading.Planar
