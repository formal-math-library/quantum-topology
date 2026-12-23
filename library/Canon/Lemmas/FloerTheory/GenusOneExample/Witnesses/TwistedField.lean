/-
A gradient-like field of the three-sphere compatible with the two waves on the Clifford torus.
-/
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotData
import Canon.Models.FloerAnalysis.CliffordGradientCurves
import Mathlib.Analysis.ODE.ExistUnique

/-!
# A compatible field for the two waves

The Clifford gradient-like field is radial in a band about the torus.  Carried by a turn of the
plane `(x₂, x₃)` below the band and by a turn of the plane `(x₀, x₁)` above it, each turn by
`4/3` of the sine of the other angle, it stays radial in the band, so it is one smooth field.  The
points of the torus that flow from its lower saddle form the lower wave, those that flow to its
upper saddle the upper wave.

## Main definitions

* `FloerTheory.GenusOneExample.twistedVector`: the field in `ℝ⁴`.

## Main results

* `FloerTheory.GenusOneExample.isCompatibleField`: it is compatible with the waves.
-/

open scoped Manifold ContDiff Topology
open Set Metric Real Filter Manifold
open FloerAnalysis FloerAnalysis.CliffordGradient

noncomputable section

namespace FloerTheory.GenusOneExample

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-! ### The angles of the turns -/

/-- The inverse square root, cut off near zero. -/
def radiusInv (p : ℝ) : ℝ := smoothTransition ((p - 1 / 8) * 8) / √p

/-- The cut-off inverse square root is zero up to `1/8`. -/
theorem radiusInv_eq_zero {p : ℝ} (h : p ≤ 1 / 8) : radiusInv p = 0 := by
  rw [radiusInv, smoothTransition.zero_of_nonpos (by linarith), zero_div]

/-- From `1/4` on it is the inverse square root. -/
theorem radiusInv_eq_inv_sqrt {p : ℝ} (h : 1 / 4 ≤ p) : radiusInv p = (√p)⁻¹ := by
  rw [radiusInv, smoothTransition.one_of_one_le (by linarith), one_div]

/-- The cut-off inverse square root is smooth. -/
theorem contDiff_radiusInv : ContDiff ℝ ∞ radiusInv := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge p (1 / 8) with h | h
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds h) fun q hq => radiusInv_eq_zero (le_of_lt hq))
  · exact (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul
      contDiff_const)).contDiffAt.div (contDiffAt_id.sqrt (by simp; linarith))
      (sqrt_ne_zero'.2 (by linarith))

/-- The change of the angle of a turn along a radial trajectory. -/
def drift (p : ℝ) : ℝ := 2 * p * deriv radiusInv p + radiusInv p

/-- The change is smooth. -/
theorem contDiff_drift : ContDiff ℝ ∞ drift := by
  have := (contDiff_infty_iff_deriv.1 contDiff_radiusInv).2
  have := contDiff_radiusInv
  unfold drift
  fun_prop

/-- The angle does not change near zero. -/
theorem drift_eq_zero_of_lt {p : ℝ} (h : p < 1 / 8) : drift p = 0 := by
  have he : radiusInv =ᶠ[𝓝 p] fun _ => 0 :=
    Filter.mem_of_superset (Iio_mem_nhds h) fun q hq => radiusInv_eq_zero (le_of_lt hq)
  rw [drift, he.deriv_eq, deriv_const, radiusInv_eq_zero h.le, mul_zero, add_zero]

/-- The angle does not change beyond `1/4`. -/
theorem drift_eq_zero {p : ℝ} (h : 1 / 4 < p) : drift p = 0 := by
  have he : radiusInv =ᶠ[𝓝 p] fun q => (√q)⁻¹ :=
    Filter.mem_of_superset (Ioi_mem_nhds h) fun q hq => radiusInv_eq_inv_sqrt (le_of_lt hq)
  have hp : (0 : ℝ) < p := by linarith
  have hd := ((hasDerivAt_id p).sqrt hp.ne').inv (sqrt_pos.2 hp).ne'
  rw [drift, he.deriv_eq, show deriv (fun q => (√q)⁻¹) p = _ from hd.deriv,
    radiusInv_eq_inv_sqrt h.le]
  simp only [id_eq, sq_sqrt hp.le]
  field_simp
  ring

/-- The angle of the turn of `(x₂, x₃)`. -/
def lowerAngle (x : E4) : ℝ := 4 / 3 * (radiusInv (normFst x) * x 1)

/-- The angle of the turn of `(x₀, x₁)`. -/
def upperAngle (x : E4) : ℝ := 4 / 3 * (radiusInv (normSnd x) * x 3)

/-- The turn of `(x₂, x₃)`. -/
def lowerTwist (x : E4) : E4 :=
  !₂[x 0, x 1, x 2 * cos (lowerAngle x) - x 3 * sin (lowerAngle x),
    x 2 * sin (lowerAngle x) + x 3 * cos (lowerAngle x)]

/-- The turn of `(x₀, x₁)`. -/
def upperTwist (x : E4) : E4 :=
  !₂[x 0 * cos (upperAngle x) - x 1 * sin (upperAngle x),
    x 0 * sin (upperAngle x) + x 1 * cos (upperAngle x), x 2, x 3]

/-- The inverse of the turn of `(x₂, x₃)`. -/
def lowerUntwist (x : E4) : E4 :=
  !₂[x 0, x 1, x 2 * cos (lowerAngle x) + x 3 * sin (lowerAngle x),
    x 3 * cos (lowerAngle x) - x 2 * sin (lowerAngle x)]

/-- The inverse of the turn of `(x₀, x₁)`. -/
def upperUntwist (x : E4) : E4 :=
  !₂[x 0 * cos (upperAngle x) + x 1 * sin (upperAngle x),
    x 1 * cos (upperAngle x) - x 0 * sin (upperAngle x), x 2, x 3]

/-- The turn of `(x₂, x₃)` keeps both squared lengths and the angle. -/
theorem lowerTwist_invariants (x : E4) : normFst (lowerTwist x) = normFst x ∧
    normSnd (lowerTwist x) = normSnd x ∧ lowerAngle (lowerTwist x) = lowerAngle x := by
  refine ⟨rfl, ?_, rfl⟩
  have h := sin_sq_add_cos_sq (lowerAngle x)
  simp [normSnd, lowerTwist]
  linear_combination (x 2 ^ 2 + x 3 ^ 2) * h

/-- The inverse turn of `(x₂, x₃)` keeps both squared lengths and the angle. -/
theorem lowerUntwist_invariants (x : E4) : normFst (lowerUntwist x) = normFst x ∧
    normSnd (lowerUntwist x) = normSnd x ∧ lowerAngle (lowerUntwist x) = lowerAngle x := by
  refine ⟨rfl, ?_, rfl⟩
  have h := sin_sq_add_cos_sq (lowerAngle x)
  simp [normSnd, lowerUntwist]
  linear_combination (x 2 ^ 2 + x 3 ^ 2) * h

/-- The turn of `(x₀, x₁)` keeps both squared lengths and the angle. -/
theorem upperTwist_invariants (x : E4) : normFst (upperTwist x) = normFst x ∧
    normSnd (upperTwist x) = normSnd x ∧ upperAngle (upperTwist x) = upperAngle x := by
  refine ⟨?_, rfl, rfl⟩
  have h := sin_sq_add_cos_sq (upperAngle x)
  simp [normFst, upperTwist]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

/-- The inverse turn of `(x₀, x₁)` keeps both squared lengths and the angle. -/
theorem upperUntwist_invariants (x : E4) : normFst (upperUntwist x) = normFst x ∧
    normSnd (upperUntwist x) = normSnd x ∧ upperAngle (upperUntwist x) = upperAngle x := by
  refine ⟨?_, rfl, rfl⟩
  have h := sin_sq_add_cos_sq (upperAngle x)
  simp [normFst, upperUntwist]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

/-- The turns of `(x₂, x₃)` undo each other. -/
theorem lowerTwist_lowerUntwist (x : E4) :
    lowerTwist (lowerUntwist x) = x ∧ lowerUntwist (lowerTwist x) = x := by
  have h := sin_sq_add_cos_sq (lowerAngle x)
  constructor
  · rw [lowerTwist, (lowerUntwist_invariants x).2.2]
    ext i
    fin_cases i <;> simp [lowerUntwist]
    · linear_combination x 2 * h
    · linear_combination x 3 * h
  · rw [lowerUntwist, (lowerTwist_invariants x).2.2]
    ext i
    fin_cases i <;> simp [lowerTwist]
    · linear_combination x 2 * h
    · linear_combination x 3 * h

/-- The turns of `(x₀, x₁)` undo each other. -/
theorem upperTwist_upperUntwist (x : E4) :
    upperTwist (upperUntwist x) = x ∧ upperUntwist (upperTwist x) = x := by
  have h := sin_sq_add_cos_sq (upperAngle x)
  constructor
  · rw [upperTwist, (upperUntwist_invariants x).2.2]
    ext i
    fin_cases i <;> simp [upperUntwist]
    · linear_combination x 0 * h
    · linear_combination x 1 * h
  · rw [upperUntwist, (upperTwist_invariants x).2.2]
    ext i
    fin_cases i <;> simp [upperTwist]
    · linear_combination x 0 * h
    · linear_combination x 1 * h

/-- The inverse turn of `(x₂, x₃)` keeps the sphere. -/
def lowerUntwistPoint (q : S3) : S3 :=
  ⟨lowerUntwist q, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_four]
    obtain ⟨h1, h2, -⟩ := lowerUntwist_invariants (q : E4)
    have := normFst_add_normSnd q
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [normFst, normSnd] at h1 h2 this
    linarith⟩

/-- The inverse turn of `(x₀, x₁)` keeps the sphere. -/
def upperUntwistPoint (q : S3) : S3 :=
  ⟨upperUntwist q, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_four]
    obtain ⟨h1, h2, -⟩ := upperUntwist_invariants (q : E4)
    have := normFst_add_normSnd q
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [normFst, normSnd] at h1 h2 this
    linarith⟩

/-! ### The field -/

/-- The speed of turning of `(x₂, x₃)`. -/
def lowerRate (x : E4) : ℝ :=
  4 / 3 * (normSnd x * x 1 * drift (normFst x)) +
    speed (normSnd x) * (x 3 * cos (lowerAngle x) - x 2 * sin (lowerAngle x))

/-- The speed of turning of `(x₀, x₁)`. -/
def upperRate (x : E4) : ℝ :=
  -(4 / 3 * (normFst x * x 3 * drift (normSnd x))) -
    speed (normFst x) * (x 1 * cos (upperAngle x) - x 0 * sin (upperAngle x))

/-- The twisted field in `ℝ⁴`. -/
def twistedVector (x : E4) : E4 :=
  !₂[normSnd x * x 0 - upperRate x * x 1, normSnd x * x 1 + upperRate x * x 0,
    -normFst x * x 2 - lowerRate x * x 3, -normFst x * x 3 + lowerRate x * x 2]

/-- The twisted height. -/
def twistedHeight (x : E4) : ℝ :=
  weight * (normFst x - normSnd x) +
      speed (normFst x) * (x 0 * cos (upperAngle x) + x 1 * sin (upperAngle x)) -
    speed (normSnd x) * (x 2 * cos (lowerAngle x) + x 3 * sin (lowerAngle x))

/-- The angles are smooth. -/
theorem contDiff_angles : ContDiff ℝ ∞ lowerAngle ∧ ContDiff ℝ ∞ upperAngle := by
  have := contDiff_radiusInv
  have := contDiff_normFst
  have := contDiff_normSnd
  constructor <;> [unfold lowerAngle; unfold upperAngle] <;> fun_prop

/-- The turns and their inverses are continuous. -/
theorem continuous_twists : Continuous lowerTwist ∧ Continuous lowerUntwist ∧
    Continuous upperTwist ∧ Continuous upperUntwist := by
  have := contDiff_angles.1.continuous
  have := contDiff_angles.2.continuous
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [unfold lowerTwist; unfold lowerUntwist; unfold upperTwist;
    unfold upperUntwist] <;> fun_prop

/-- The field is smooth. -/
theorem contDiff_twistedVector : ContDiff ℝ ∞ twistedVector := by
  have := contDiff_speed
  have := contDiff_drift
  have := contDiff_normFst
  have := contDiff_normSnd
  have := contDiff_angles.1
  have := contDiff_angles.2
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;>
    simp only [twistedVector, lowerRate, upperRate, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop

/-- The height is smooth. -/
theorem contDiff_twistedHeight : ContDiff ℝ ∞ twistedHeight := by
  have := contDiff_speed
  have := contDiff_normFst
  have := contDiff_normSnd
  have := contDiff_angles.1
  have := contDiff_angles.2
  unfold twistedHeight
  fun_prop

/-- The field is tangent to the sphere. -/
theorem inner_twistedVector (q : S3) :
    (q : E4) 0 * twistedVector q 0 + (q : E4) 1 * twistedVector q 1 +
      (q : E4) 2 * twistedVector q 2 + (q : E4) 3 * twistedVector q 3 = 0 := by
  simp [twistedVector, normFst, normSnd]
  ring

/-- Below `P = 1/8` the field is the Clifford field. -/
theorem twistedVector_eq_of_normFst_lt {q : S3} (h : normFst (q : E4) < 1 / 8) :
    twistedVector q = V q := by
  have hs := normFst_add_normSnd q
  ext i
  fin_cases i <;>
    simp [twistedVector, lowerRate, upperRate, V, lowerAngle, radiusInv_eq_zero h.le,
      drift_eq_zero_of_lt h, drift_eq_zero (show 1 / 4 < normSnd (q : E4) by linarith),
      speed_eq_zero (show normFst (q : E4) ≤ 11 / 20 by linarith)] <;> ring

/-- Below `Q = 1/8` the field is the Clifford field. -/
theorem twistedVector_eq_of_normSnd_lt {q : S3} (h : normSnd (q : E4) < 1 / 8) :
    twistedVector q = V q := by
  have hs := normFst_add_normSnd q
  ext i
  fin_cases i <;>
    simp [twistedVector, lowerRate, upperRate, V, upperAngle, radiusInv_eq_zero h.le,
      drift_eq_zero_of_lt h, drift_eq_zero (show 1 / 4 < normFst (q : E4) by linarith),
      speed_eq_zero (show normSnd (q : E4) ≤ 11 / 20 by linarith)] <;> ring

variable {c : ℝ → E4} {t : ℝ}

/-- The velocity of a coordinate of a curve. -/
theorem hasDerivAt_apply {v : E4} (hc : HasDerivAt c v t) (i : Fin 4) :
    HasDerivAt (fun t => c t i) (v i) t :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hc

/-- A curve in `ℝ⁴` has the velocity whose coordinates are the velocities of its coordinates. -/
theorem hasDerivAt_of_apply {v : E4} (h : ∀ i, HasDerivAt (fun t => c t i) (v i) t) :
    HasDerivAt c v t :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    ).comp_hasDerivAt t (hasDerivAt_pi.2 h)

/-- Below the band the turn of `(x₂, x₃)` carries the Clifford field to the twisted one. -/
theorem hasDerivAt_lowerTwist (hc : HasDerivAt c (V (c t)) t) (hP : normFst (c t) < 11 / 20)
    (hsum : normFst (c t) + normSnd (c t) = 1) :
    HasDerivAt (fun t => lowerTwist (c t)) (twistedVector (lowerTwist (c t))) t := by
  have h0 := hasDerivAt_apply hc 0
  have h1 := hasDerivAt_apply hc 1
  have h2 := hasDerivAt_apply hc 2
  have h3 := hasDerivAt_apply hc 3
  have hN : HasDerivAt (fun t => normFst (c t))
      (2 * (normSnd (c t) * normFst (c t))) t :=
    ((h0.pow 2).add (h1.pow 2)).congr_deriv (by
      have := sum_fst (c t)
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linear_combination 2 * this)
  have hspeed : speed (normFst (c t)) = 0 := speed_eq_zero hP.le
  have hrate : upperRate (lowerTwist (c t)) = 0 := by
    rw [upperRate, (lowerTwist_invariants _).1, (lowerTwist_invariants _).2.1, hspeed,
      drift_eq_zero (by linarith)]
    ring
  have hang : HasDerivAt (fun t => lowerAngle (c t))
      (4 / 3 * (normSnd (c t) * c t 1 * drift (normFst (c t)))) t := by
    have hg : HasDerivAt radiusInv (deriv radiusInv (normFst (c t))) (normFst (c t)) :=
      (contDiff_radiusInv.differentiable (by simp) _).hasDerivAt
    refine (((hg.comp t hN).mul h1).const_mul (4 / 3)).congr_deriv ?_
    rw [V_apply_one, hspeed, drift, Function.comp_apply]
    ring
  have hc' := hang.cos
  have hs' := hang.sin
  refine hasDerivAt_of_apply fun i => ?_
  fin_cases i
  · refine h0.congr_deriv ?_
    simp [twistedVector, hrate, V, hspeed, (lowerTwist_invariants _).2.1]
    simp [lowerTwist]
  · refine h1.congr_deriv ?_
    simp [twistedVector, hrate, V, hspeed, (lowerTwist_invariants _).2.1]
    simp [lowerTwist]
  · refine ((h2.mul hc').sub (h3.mul hs')).congr_deriv ?_
    have h := sin_sq_add_cos_sq (lowerAngle (c t))
    simp [twistedVector, lowerRate, (lowerTwist_invariants _).1, (lowerTwist_invariants _).2.1,
      (lowerTwist_invariants _).2.2, V, hspeed]
    simp [lowerTwist]
    linear_combination (speed (normSnd (c t)) * c t 3 *
      (c t 2 * sin (lowerAngle (c t)) + c t 3 * cos (lowerAngle (c t)))) * h
  · refine ((h2.mul hs').add (h3.mul hc')).congr_deriv ?_
    have h := sin_sq_add_cos_sq (lowerAngle (c t))
    simp [twistedVector, lowerRate, (lowerTwist_invariants _).1, (lowerTwist_invariants _).2.1,
      (lowerTwist_invariants _).2.2, V, hspeed]
    simp [lowerTwist]
    linear_combination -(speed (normSnd (c t)) * c t 3 *
      (c t 2 * cos (lowerAngle (c t)) - c t 3 * sin (lowerAngle (c t)))) * h

/-- Above the band the turn of `(x₀, x₁)` carries the Clifford field to the twisted one. -/
theorem hasDerivAt_upperTwist (hc : HasDerivAt c (V (c t)) t) (hQ : normSnd (c t) < 11 / 20)
    (hsum : normFst (c t) + normSnd (c t) = 1) :
    HasDerivAt (fun t => upperTwist (c t)) (twistedVector (upperTwist (c t))) t := by
  have h0 := hasDerivAt_apply hc 0
  have h1 := hasDerivAt_apply hc 1
  have h2 := hasDerivAt_apply hc 2
  have h3 := hasDerivAt_apply hc 3
  have hN : HasDerivAt (fun t => normSnd (c t))
      (-(2 * (normSnd (c t) * normFst (c t)))) t :=
    ((h2.pow 2).add (h3.pow 2)).congr_deriv (by
      have := sum_snd (c t)
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      linear_combination 2 * this)
  have hspeed : speed (normSnd (c t)) = 0 := speed_eq_zero hQ.le
  have hrate : lowerRate (upperTwist (c t)) = 0 := by
    rw [lowerRate, (upperTwist_invariants _).1, (upperTwist_invariants _).2.1, hspeed,
      drift_eq_zero (by linarith)]
    ring
  have hang : HasDerivAt (fun t => upperAngle (c t))
      (-(4 / 3 * (normFst (c t) * c t 3 * drift (normSnd (c t))))) t := by
    have hg : HasDerivAt radiusInv (deriv radiusInv (normSnd (c t))) (normSnd (c t)) :=
      (contDiff_radiusInv.differentiable (by simp) _).hasDerivAt
    refine (((hg.comp t hN).mul h3).const_mul (4 / 3)).congr_deriv ?_
    rw [V_apply_three, hspeed, drift, Function.comp_apply]
    ring
  have hc' := hang.cos
  have hs' := hang.sin
  refine hasDerivAt_of_apply fun i => ?_
  fin_cases i
  · refine ((h0.mul hc').sub (h1.mul hs')).congr_deriv ?_
    have h := sin_sq_add_cos_sq (upperAngle (c t))
    simp [twistedVector, upperRate, (upperTwist_invariants _).1, (upperTwist_invariants _).2.1,
      (upperTwist_invariants _).2.2, V, hspeed]
    simp [upperTwist]
    linear_combination -(speed (normFst (c t)) * c t 1 *
      (c t 0 * sin (upperAngle (c t)) + c t 1 * cos (upperAngle (c t)))) * h
  · refine ((h0.mul hs').add (h1.mul hc')).congr_deriv ?_
    have h := sin_sq_add_cos_sq (upperAngle (c t))
    simp [twistedVector, upperRate, (upperTwist_invariants _).1, (upperTwist_invariants _).2.1,
      (upperTwist_invariants _).2.2, V, hspeed]
    simp [upperTwist]
    linear_combination (speed (normFst (c t)) * c t 1 *
      (c t 0 * cos (upperAngle (c t)) - c t 1 * sin (upperAngle (c t)))) * h
  · refine h2.congr_deriv ?_
    simp [twistedVector, hrate, V, hspeed, (upperTwist_invariants _).1]
    simp [upperTwist]
  · refine h3.congr_deriv ?_
    simp [twistedVector, hrate, V, hspeed, (upperTwist_invariants _).1]
    simp [upperTwist]

/-- The derivative of the twisted height along the twisted field is that of the height along the
Clifford field. -/
theorem fderiv_twistedHeight {T : E4 → E4} {x : E4}
    (hT : HasDerivAt (fun s : ℝ => T (x + s • V x)) (twistedVector (T x)) 0)
    (he : ∀ᶠ y in 𝓝 x, twistedHeight (T y) = height y) :
    fderiv ℝ twistedHeight (T x) (twistedVector (T x)) = fderiv ℝ height x (V x) := by
  have hline : HasDerivAt (fun s : ℝ => x + s • V x) (V x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V x)).const_add x
  have h1 := (contDiff_height.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hline (by simp)
  have h2 := (contDiff_twistedHeight.differentiable (by simp) (T x)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 hT (by simp)
  refine h2.unique (h1.congr_of_eventuallyEq ?_)
  exact (hline.continuousAt.tendsto.eventually (by simpa using he))

/-- At a point turned from one below the band the field vanishes only with the Clifford field,
and otherwise the height increases along it. -/
theorem field_lowerTwist {x : S3} (hP : normFst (x : E4) < 11 / 20) :
    (V x = 0 → twistedVector (lowerTwist x) = 0) ∧
      (twistedVector (lowerTwist x) ≠ 0 →
        0 < fderiv ℝ twistedHeight (lowerTwist (x : E4)) (twistedVector (lowerTwist x))) ∧
      (twistedVector (lowerTwist x) = 0 → V x = 0) := by
  have hline : HasDerivAt (fun s : ℝ => (x : E4) + s • V x)
      (V ((fun s : ℝ => (x : E4) + s • V x) 0)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V (x : E4))).const_add (x : E4)
  have hT : HasDerivAt (fun s : ℝ => lowerTwist ((x : E4) + s • V x))
      (twistedVector (lowerTwist x)) 0 := by
    simpa using hasDerivAt_lowerTwist hline (by simpa using hP)
      (by simpa using normFst_add_normSnd x)
  have he : ∀ᶠ y in 𝓝 (x : E4), twistedHeight (lowerTwist y) = height y := by
    filter_upwards [(isOpen_lt contDiff_normFst.continuous continuous_const).mem_nhds hP] with y hy
    rw [twistedHeight, height, (lowerTwist_invariants y).1, (lowerTwist_invariants y).2.1,
      (lowerTwist_invariants y).2.2, speed_eq_zero (le_of_lt hy)]
    have h := sin_sq_add_cos_sq (lowerAngle y)
    simp [lowerTwist]
    exact Or.inl (by linear_combination y 2 * h)
  have key := fderiv_twistedHeight hT he
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact hT.unique (by simpa [h] using hasDerivAt_const (0 : ℝ) (lowerTwist (x : E4)))
  · rw [key]
    refine height_increases fun hV => h ?_
    exact hT.unique (by simpa [hV] using hasDerivAt_const (0 : ℝ) (lowerTwist (x : E4)))
  · by_contra hV
    exact (height_increases hV).ne' (by rw [← key, h, map_zero])

/-- At a point turned from one above the band the field vanishes only with the Clifford field,
and otherwise the height increases along it. -/
theorem field_upperTwist {x : S3} (hQ : normSnd (x : E4) < 11 / 20) :
    (V x = 0 → twistedVector (upperTwist x) = 0) ∧
      (twistedVector (upperTwist x) ≠ 0 →
        0 < fderiv ℝ twistedHeight (upperTwist (x : E4)) (twistedVector (upperTwist x))) ∧
      (twistedVector (upperTwist x) = 0 → V x = 0) := by
  have hline : HasDerivAt (fun s : ℝ => (x : E4) + s • V x)
      (V ((fun s : ℝ => (x : E4) + s • V x) 0)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (V (x : E4))).const_add (x : E4)
  have hT : HasDerivAt (fun s : ℝ => upperTwist ((x : E4) + s • V x))
      (twistedVector (upperTwist x)) 0 := by
    simpa using hasDerivAt_upperTwist hline (by simpa using hQ)
      (by simpa using normFst_add_normSnd x)
  have he : ∀ᶠ y in 𝓝 (x : E4), twistedHeight (upperTwist y) = height y := by
    filter_upwards [(isOpen_lt contDiff_normSnd.continuous continuous_const).mem_nhds hQ] with y hy
    rw [twistedHeight, height, (upperTwist_invariants y).1, (upperTwist_invariants y).2.1,
      (upperTwist_invariants y).2.2, speed_eq_zero (le_of_lt hy)]
    have h := sin_sq_add_cos_sq (upperAngle y)
    simp [upperTwist]
    exact Or.inl (by linear_combination y 0 * h)
  have key := fderiv_twistedHeight hT he
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact hT.unique (by simpa [h] using hasDerivAt_const (0 : ℝ) (upperTwist (x : E4)))
  · rw [key]
    refine height_increases fun hV => h ?_
    exact hT.unique (by simpa [hV] using hasDerivAt_const (0 : ℝ) (upperTwist (x : E4)))
  · by_contra hV
    exact (height_increases hV).ne' (by rw [← key, h, map_zero])

/-- The zeros of the twisted field are those of the Clifford field. -/
theorem twistedVector_eq_zero_iff (q : S3) : twistedVector q = 0 ↔ V q = 0 := by
  have hs := normFst_add_normSnd q
  constructor
  · intro h
    rcases le_or_gt (normFst (q : E4)) (1 / 2) with hP | hQ
    · obtain ⟨-, -, h3⟩ := field_lowerTwist (x := lowerUntwistPoint q)
        (show normFst (lowerUntwist q) < _ by rw [(lowerUntwist_invariants _).1]; linarith)
      have hV : V (lowerUntwist q) = 0 := h3 (by
        show twistedVector (lowerTwist (lowerUntwist q)) = 0
        rw [(lowerTwist_lowerUntwist _).1, h])
      rcases (V_eq_zero_iff (lowerUntwistPoint q)).1 hV with ⟨h1, h2, h3⟩ | ⟨h0, h1, h3⟩
      · have : normSnd (lowerUntwist q) = 0 := by
          rw [normSnd]
          simp [show lowerUntwist q 2 = 0 from h2, show lowerUntwist q 3 = 0 from h3]
        rw [(lowerUntwist_invariants _).2.1] at this
        linarith
      · have : normFst (q : E4) = 0 := by
          rw [← (lowerUntwist_invariants _).1, normFst]
          simp [show lowerUntwist q 0 = 0 from h0, show lowerUntwist q 1 = 0 from h1]
        rwa [twistedVector_eq_of_normFst_lt (by rw [this]; norm_num)] at h
    · obtain ⟨-, -, h3⟩ := field_upperTwist (x := upperUntwistPoint q)
        (show normSnd (upperUntwist q) < _ by rw [(upperUntwist_invariants _).2.1]; linarith)
      have hV : V (upperUntwist q) = 0 := h3 (by
        show twistedVector (upperTwist (upperUntwist q)) = 0
        rw [(upperTwist_upperUntwist _).1, h])
      rcases (V_eq_zero_iff (upperUntwistPoint q)).1 hV with ⟨h1, h2, h3⟩ | ⟨h0, h1, h3⟩
      · have : normSnd (q : E4) = 0 := by
          rw [← (upperUntwist_invariants _).2.1, normSnd]
          simp [show upperUntwist q 2 = 0 from h2, show upperUntwist q 3 = 0 from h3]
        rwa [twistedVector_eq_of_normSnd_lt (by rw [this]; norm_num)] at h
      · have : normFst (upperUntwist q) = 0 := by
          rw [normFst]
          simp [show upperUntwist q 0 = 0 from h0, show upperUntwist q 1 = 0 from h1]
        rw [(upperUntwist_invariants _).1] at this
        linarith
  · intro h
    rcases (V_eq_zero_iff q).1 h with ⟨-, h2, h3⟩ | ⟨h0, h1, -⟩
    · rw [twistedVector_eq_of_normSnd_lt (by simp [normSnd, h2, h3]), h]
    · rw [twistedVector_eq_of_normFst_lt (by simp [normFst, h0, h1]), h]

/-- The twisted height increases along the twisted field off its zeros. -/
theorem twistedHeight_increases {q : S3} (h : twistedVector q ≠ 0) :
    0 < fderiv ℝ twistedHeight (q : E4) (twistedVector q) := by
  have hs := normFst_add_normSnd q
  rcases le_or_gt (normFst (q : E4)) (1 / 2) with hP | hQ
  · have hk := (field_lowerTwist (x := lowerUntwistPoint q)
      (show normFst (lowerUntwist q) < _ by
        rw [(lowerUntwist_invariants _).1]; linarith)).2.1
    simp only [lowerUntwistPoint, (lowerTwist_lowerUntwist _).1] at hk
    exact hk h
  · have hk := (field_upperTwist (x := upperUntwistPoint q)
      (show normSnd (upperUntwist q) < _ by
        rw [(upperUntwist_invariants _).2.1]; linarith)).2.1
    simp only [upperUntwistPoint, (upperTwist_upperUntwist _).1] at hk
    exact hk h

/-- The sign of the twisted height. -/
theorem twistedHeight_sign (q : S3) :
    (normFst (q : E4) = normSnd (q : E4) → twistedHeight q = 0) ∧
      (normFst (q : E4) < normSnd (q : E4) → twistedHeight q < 0) ∧
      (normSnd (q : E4) < normFst (q : E4) → 0 < twistedHeight q) := by
  have hs := normFst_add_normSnd q
  have hl : normFst (q : E4) ≤ 1 / 2 → twistedHeight q = height (lowerUntwistPoint q : E4) :=
    fun hP => by
      rw [twistedHeight, height, speed_eq_zero (p := normFst (q : E4)) (by linarith)]
      show _ = weight * (normFst (lowerUntwist q) - normSnd (lowerUntwist q)) +
        speed (normFst (lowerUntwist q)) * lowerUntwist q 0 -
          speed (normSnd (lowerUntwist q)) * lowerUntwist q 2
      rw [(lowerUntwist_invariants _).1, (lowerUntwist_invariants _).2.1,
        speed_eq_zero (p := normFst (q : E4)) (by linarith)]
      simp [lowerUntwist]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hl (by linarith)]
    refine height_eq_zero ?_
    show normFst (lowerUntwist q) = normSnd (lowerUntwist q)
    rw [(lowerUntwist_invariants _).1, (lowerUntwist_invariants _).2.1, h]
  · rw [hl (by linarith)]
    refine height_neg ?_
    show normFst (lowerUntwist q) < normSnd (lowerUntwist q)
    rwa [(lowerUntwist_invariants _).1, (lowerUntwist_invariants _).2.1]
  · have hp := height_pos (q := upperUntwistPoint q) (by
      show normSnd (upperUntwist q) < normFst (upperUntwist q)
      rwa [(upperUntwist_invariants _).1, (upperUntwist_invariants _).2.1])
    refine hp.trans_eq ?_
    show height (upperUntwist q) = _
    rw [height, twistedHeight, (upperUntwist_invariants _).1, (upperUntwist_invariants _).2.1,
      speed_eq_zero (p := normSnd (q : E4)) (by linarith)]
    simp [upperUntwist]

/-! ### The trajectories -/

variable {γ η : ℝ → S3} {a b : ℝ} {T : E4 → E4}

/-- Two curves of the field in the sphere that agree once agree on the interval. -/
theorem eqOn_twist (hγ : IsMIntegralCurve γ (SphereVectorField.field twistedVector))
    (hT : ∀ t ∈ Ioo a b, HasDerivAt (fun t => T (η t)) (twistedVector (T (η t))) t ∧
      T (η t) ∈ sphere (0 : E4) 1) (h0 : (0 : ℝ) ∈ Ioo a b) (he : (γ 0 : E4) = T (η 0)) :
    EqOn (fun t => (γ t : E4)) (fun t => T (η t)) (Ioo a b) := by
  have hl : LocallyLipschitzOn (sphere (0 : E4) 1) twistedVector :=
    ((contDiff_twistedVector.of_le (by simp)).locallyLipschitz).locallyLipschitzOn
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_sphere 0 1)
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => twistedVector) (K := K)
    (s := fun _ => sphere (0 : E4) 1) (fun _ _ => hK) h0
    (fun t _ => ⟨SphereVectorField.hasDerivAt_coe inner_twistedVector hγ t, (γ t).2⟩) hT he

/-- A trajectory from a turned point of the torus is backwards the turned Clifford trajectory. -/
theorem eq_lowerTwist (hγ : IsMIntegralCurve γ (SphereVectorField.field twistedVector))
    (hη : IsMIntegralCurve η (SphereVectorField.field V))
    (h0 : normFst (η 0 : E4) = normSnd (η 0 : E4))
    (he : (γ 0 : E4) = lowerTwist (η 0)) {t : ℝ} (ht : t ≤ 0) :
    (γ t : E4) = lowerTwist (η t) := by
  refine eqOn_twist hγ (a := t - 1) (b := 1 / 20) (fun s hs => ⟨?_, ?_⟩)
    ⟨by linarith, by norm_num⟩ he ⟨by linarith, by linarith⟩
  · refine hasDerivAt_lowerTwist (SphereVectorField.hasDerivAt_coe inner_V hη s) ?_
      (normFst_add_normSnd _)
    rw [normFst_eq hη h0]
    have h1 : exp (2 * s) ≤ exp (1 / 10) := exp_le_exp.2 (by linarith [hs.2])
    have h2 := exp_bound_div_one_sub_of_interval (x := (1 / 10 : ℝ)) (by norm_num) (by norm_num)
    have := exp_pos (2 * s)
    rw [profile_eq, div_lt_iff₀ (by positivity)]
    norm_num at h2 ⊢
    linarith
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_four]
    obtain ⟨h1, h2, -⟩ := lowerTwist_invariants (η s : E4)
    have := normFst_add_normSnd (η s)
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [normFst, normSnd] at h1 h2 this
    linarith

/-- A trajectory from a turned point of the torus is forwards the turned Clifford trajectory. -/
theorem eq_upperTwist (hγ : IsMIntegralCurve γ (SphereVectorField.field twistedVector))
    (hη : IsMIntegralCurve η (SphereVectorField.field V))
    (h0 : normFst (η 0 : E4) = normSnd (η 0 : E4))
    (he : (γ 0 : E4) = upperTwist (η 0)) {t : ℝ} (ht : 0 ≤ t) :
    (γ t : E4) = upperTwist (η t) := by
  refine eqOn_twist hγ (a := -(1 / 20)) (b := t + 1) (fun s hs => ⟨?_, ?_⟩)
    ⟨by norm_num, by linarith⟩ he ⟨by linarith, by linarith⟩
  · refine hasDerivAt_upperTwist (SphereVectorField.hasDerivAt_coe inner_V hη s) ?_
      (normFst_add_normSnd _)
    rw [normSnd_eq hη h0]
    have h1 : exp (-(1 / 10)) ≤ exp (2 * s) := exp_le_exp.2 (by linarith [hs.1])
    have h2 := add_one_le_exp (-(1 / 10) : ℝ)
    have := exp_pos (2 * s)
    rw [profile_eq, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]
    norm_num at h2 ⊢
    linarith
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_four]
    obtain ⟨h1, h2, -⟩ := upperTwist_invariants (η s : E4)
    have := normFst_add_normSnd (η s)
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [normFst, normSnd] at h1 h2 this
    linarith

/-- A limit carried by a continuous map that fixes it. -/
theorem tendsto_of_eventually_eq {l : Filter ℝ} {p : S3} (hT : Continuous T)
    (hp : T (p : E4) = p) (hη : Tendsto η l (𝓝 p))
    (he : ∀ᶠ t in l, (γ t : E4) = T (η t)) : Tendsto γ l (𝓝 p) := by
  have hlim := (hT.tendsto _).comp ((continuous_subtype_val.tendsto p).comp hη)
  rw [hp] at hlim
  exact tendsto_subtype_rng.2 (Filter.Tendsto.congr' (he.mono fun t ht => ht.symm) hlim)

/-- The points of the torus that flow from the lower saddle of the twisted field. -/
theorem lower_flow_iff {q : S3} (hq : normFst (q : E4) = normSnd (q : E4)) :
    (∃ γ : ℝ → S3, IsMIntegralCurve γ (SphereVectorField.field twistedVector) ∧ γ 0 = q ∧
      Tendsto γ atBot (𝓝 (point 0 0 (-1) 0 (by norm_num)))) ↔
      lowerUntwistPoint q ∈ lowerPoints := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : CompactSpace S3 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hx : normFst (lowerUntwist q) = normSnd (lowerUntwist q) := by
    rw [(lowerUntwist_invariants _).1, (lowerUntwist_invariants _).2.1, hq]
  have hfix : lowerTwist (point 0 0 (-1) 0 (by norm_num) : E4) =
      point 0 0 (-1) 0 (by norm_num) ∧ lowerUntwist (point 0 0 (-1) 0 (by norm_num) : E4) =
      point 0 0 (-1) 0 (by norm_num) := by
    constructor <;> ext i <;> fin_cases i <;>
      simp [lowerTwist, lowerUntwist, lowerAngle, coe_point]
  rw [mem_lowerPoints_iff hx]
  constructor
  · rintro ⟨γ, hγ, rfl, hlim⟩
    obtain ⟨η, hη0, hη⟩ := exists_isMIntegralCurve_of_compactSpace
      ((SphereVectorField.contMDiff_field inner_V contDiff_V).of_le (by simp))
      (lowerUntwistPoint (γ 0))
    refine ⟨η, hη, hη0, tendsto_of_eventually_eq continuous_twists.2.1 hfix.2 hlim ?_⟩
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [eq_lowerTwist hγ hη (by rw [hη0]; exact hx) (by rw [hη0]; exact
      (lowerTwist_lowerUntwist _).1.symm) ht, (lowerTwist_lowerUntwist _).2]
  · rintro ⟨η, hη, hη0, hlim⟩
    obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurve_of_compactSpace
      ((SphereVectorField.contMDiff_field inner_twistedVector contDiff_twistedVector).of_le
        (by simp)) q
    refine ⟨γ, hγ, hγ0, tendsto_of_eventually_eq continuous_twists.1 hfix.1 hlim ?_⟩
    filter_upwards [eventually_le_atBot 0] with t ht
    exact eq_lowerTwist hγ hη (by rw [hη0]; exact hx)
      (by rw [hγ0, hη0]; exact (lowerTwist_lowerUntwist _).1.symm) ht

/-- The points of the torus that flow to the upper saddle of the twisted field. -/
theorem upper_flow_iff {q : S3} (hq : normFst (q : E4) = normSnd (q : E4)) :
    (∃ γ : ℝ → S3, IsMIntegralCurve γ (SphereVectorField.field twistedVector) ∧ γ 0 = q ∧
      Tendsto γ atTop (𝓝 (point (-1) 0 0 0 (by norm_num)))) ↔
      upperUntwistPoint q ∈ upperPoints := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : CompactSpace S3 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hx : normFst (upperUntwist q) = normSnd (upperUntwist q) := by
    rw [(upperUntwist_invariants _).1, (upperUntwist_invariants _).2.1, hq]
  have hfix : upperTwist (point (-1) 0 0 0 (by norm_num) : E4) =
      point (-1) 0 0 0 (by norm_num) ∧ upperUntwist (point (-1) 0 0 0 (by norm_num) : E4) =
      point (-1) 0 0 0 (by norm_num) := by
    constructor <;> ext i <;> fin_cases i <;>
      simp [upperTwist, upperUntwist, upperAngle, coe_point]
  rw [mem_upperPoints_iff hx]
  constructor
  · rintro ⟨γ, hγ, rfl, hlim⟩
    obtain ⟨η, hη0, hη⟩ := exists_isMIntegralCurve_of_compactSpace
      ((SphereVectorField.contMDiff_field inner_V contDiff_V).of_le (by simp))
      (upperUntwistPoint (γ 0))
    refine ⟨η, hη, hη0, tendsto_of_eventually_eq continuous_twists.2.2.2 hfix.2 hlim ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [eq_upperTwist hγ hη (by rw [hη0]; exact hx) (by rw [hη0]; exact
      (upperTwist_upperUntwist _).1.symm) ht, (upperTwist_upperUntwist _).2]
  · rintro ⟨η, hη, hη0, hlim⟩
    obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurve_of_compactSpace
      ((SphereVectorField.contMDiff_field inner_twistedVector contDiff_twistedVector).of_le
        (by simp)) q
    refine ⟨γ, hγ, hγ0, tendsto_of_eventually_eq continuous_twists.2.2.1 hfix.1 hlim ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact eq_upperTwist hγ hη (by rw [hη0]; exact hx)
      (by rw [hγ0, hη0]; exact (upperTwist_upperUntwist _).1.symm) ht

/-! ### The waves -/

open FurtherTheory FurtherTheory.TrefoilDiagram in
/-- A point of the lower wave is one of the torus whose turned back point is on the lower
circle of the Clifford field. -/
theorem mem_range_lowerCircle_iff (q : S3) : q ∈ range (TrefoilDiagram.lowerCircle 0) ↔
    normFst (q : E4) = normSnd (q : E4) ∧ lowerUntwistPoint q ∈ lowerPoints := by
  have hs := normFst_add_normSnd q
  have h2 : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have hsq : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  have hr : radiusInv (1 / 2) = √2 := by
    rw [radiusInv_eq_inv_sqrt (by norm_num), one_div, sqrt_inv, inv_inv]
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have := Complex.normSq_apply (u : ℂ)
      rw [Circle.normSq_coe] at this
      linarith
    set v : E4 := (TrefoilDiagram.lowerCircle 0 u : E4) with hv
    have e : v = !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -cos (4 / 3 * (u : ℂ).im) / √2,
        -sin (4 / 3 * (u : ℂ).im) / √2] := by
      rw [hv, TrefoilDiagram.lowerCircle, TrefoilDiagram.lowerCurve, isCliffordEmbedding,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm π,
        cos_add_pi, sin_add_pi]
    have hF : normFst v = 1 / 2 := by
      rw [e, normFst]
      simp [div_pow, hsq]
      linarith
    have hS : normSnd v = 1 / 2 := by linarith
    have ha : lowerAngle v = 4 / 3 * (u : ℂ).im := by
      rw [lowerAngle, hF, hr, e]
      simp
      field_simp
    refine ⟨by rw [hF, hS], ?_, ?_, ?_⟩
    · show normFst (lowerUntwist v) = normSnd (lowerUntwist v)
      rw [(lowerUntwist_invariants _).1, (lowerUntwist_invariants _).2.1, hF, hS]
    · show lowerUntwist v 3 = 0
      simp only [lowerUntwist, ha]
      simp [e]
      ring
    · show lowerUntwist v 2 < 0
      simp only [lowerUntwist, ha]
      simp [e]
      have he2 : -cos (4 / 3 * (u : ℂ).im) / √2 * cos (4 / 3 * (u : ℂ).im) +
          -sin (4 / 3 * (u : ℂ).im) / √2 * sin (4 / 3 * (u : ℂ).im) = -(1 / √2) := by
        generalize 4 / 3 * (u : ℂ).im = r
        field_simp
        linarith [sin_sq_add_cos_sq r]
      rw [he2]
      exact neg_neg_of_pos (by positivity)
  · rintro ⟨hq, -, h3, h2'⟩
    have hP : normFst (q : E4) = 1 / 2 := by linarith
    have hu : ‖(⟨√2 * (q : E4) 0, √2 * (q : E4) 1⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]
      rw [normFst] at hP
      linear_combination 2 * hP + ((q : E4) 0 ^ 2 + (q : E4) 1 ^ 2) * hsq
    obtain ⟨u, hu'⟩ : ∃ u : Circle, (u : ℂ) = ⟨√2 * (q : E4) 0, √2 * (q : E4) 1⟩ :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
    refine ⟨u, Subtype.ext ?_⟩
    rw [TrefoilDiagram.lowerCircle, TrefoilDiagram.lowerCurve, isCliffordEmbedding, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm π, cos_add_pi, sin_add_pi,
      hu']
    change lowerUntwist q 3 = 0 at h3
    change lowerUntwist q 2 < 0 at h2'
    have hQ : lowerUntwist q 2 = -(1 / √2) := by
      have h := (lowerUntwist_invariants (q : E4)).2.1
      rw [normSnd, h3] at h
      have hsqv : lowerUntwist q 2 ^ 2 = (1 / √2) ^ 2 := by
        rw [div_pow, one_pow, hsq]; linarith [h, hq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsqv with h' | h'
      · have : (0 : ℝ) < 1 / √2 := by positivity
        linarith
      · exact h'
    have hx := congrArg (fun w : E4 => w 2) (lowerTwist_lowerUntwist (q : E4)).1
    have hy := congrArg (fun w : E4 => w 3) (lowerTwist_lowerUntwist (q : E4)).1
    simp [lowerTwist, (lowerUntwist_invariants (q : E4)).2.2, h3, hQ] at hx hy
    have ha : lowerAngle (q : E4) = 4 / 3 * (√2 * (q : E4) 1) := by rw [lowerAngle, hP, hr]
    rw [ha] at hx hy
    ext i
    fin_cases i <;> simp
    · rw [← hx]; ring
    · rw [← hy]; ring

open FurtherTheory FurtherTheory.TrefoilDiagram in
/-- A point of the upper wave is one of the torus whose turned back point is on the upper
circle of the Clifford field. -/
theorem mem_range_upperCircle_iff (q : S3) : q ∈ range (TrefoilDiagram.upperCircle 0) ↔
    normFst (q : E4) = normSnd (q : E4) ∧ upperUntwistPoint q ∈ upperPoints := by
  have hs := normFst_add_normSnd q
  have hsq : (√2 : ℝ) ^ 2 = 2 := sq_sqrt zero_le_two
  have hr : radiusInv (1 / 2) = √2 := by
    rw [radiusInv_eq_inv_sqrt (by norm_num), one_div, sqrt_inv, inv_inv]
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have := Complex.normSq_apply (u : ℂ)
      rw [Circle.normSq_coe] at this
      linarith
    set v : E4 := (TrefoilDiagram.upperCircle 0 u : E4) with hv
    have e : v = !₂[-cos (4 / 3 * (u : ℂ).im) / √2, -sin (4 / 3 * (u : ℂ).im) / √2,
        (u : ℂ).re / √2, (u : ℂ).im / √2] := by
      rw [hv, TrefoilDiagram.upperCircle, TrefoilDiagram.upperCurve, isCliffordEmbedding,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm π,
        cos_add_pi, sin_add_pi]
    have hS : normSnd v = 1 / 2 := by
      rw [e, normSnd]
      simp [div_pow, hsq]
      linarith
    have hF : normFst v = 1 / 2 := by linarith
    have ha : upperAngle v = 4 / 3 * (u : ℂ).im := by
      rw [upperAngle, hS, hr, e]
      simp
      field_simp
    refine ⟨by rw [hF, hS], ?_, ?_, ?_⟩
    · show normFst (upperUntwist v) = normSnd (upperUntwist v)
      rw [(upperUntwist_invariants _).1, (upperUntwist_invariants _).2.1, hF, hS]
    · show upperUntwist v 1 = 0
      simp only [upperUntwist, ha]
      simp [e]
      ring
    · show upperUntwist v 0 < 0
      simp only [upperUntwist, ha]
      simp [e]
      have he2 : -cos (4 / 3 * (u : ℂ).im) / √2 * cos (4 / 3 * (u : ℂ).im) +
          -sin (4 / 3 * (u : ℂ).im) / √2 * sin (4 / 3 * (u : ℂ).im) = -(1 / √2) := by
        generalize 4 / 3 * (u : ℂ).im = r
        field_simp
        linarith [sin_sq_add_cos_sq r]
      rw [he2]
      exact neg_neg_of_pos (by positivity)
  · rintro ⟨hq, -, h1, h0'⟩
    have hS : normSnd (q : E4) = 1 / 2 := by linarith
    have hu : ‖(⟨√2 * (q : E4) 2, √2 * (q : E4) 3⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]
      rw [normSnd] at hS
      linear_combination 2 * hS + ((q : E4) 2 ^ 2 + (q : E4) 3 ^ 2) * hsq
    obtain ⟨u, hu'⟩ : ∃ u : Circle, (u : ℂ) = ⟨√2 * (q : E4) 2, √2 * (q : E4) 3⟩ :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩
    refine ⟨u, Subtype.ext ?_⟩
    rw [TrefoilDiagram.upperCircle, TrefoilDiagram.upperCurve, isCliffordEmbedding, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, add_comm π, cos_add_pi, sin_add_pi,
      hu']
    change upperUntwist q 1 = 0 at h1
    change upperUntwist q 0 < 0 at h0'
    have hQ : upperUntwist q 0 = -(1 / √2) := by
      have h := (upperUntwist_invariants (q : E4)).1
      rw [normFst, h1] at h
      have hsqv : upperUntwist q 0 ^ 2 = (1 / √2) ^ 2 := by
        rw [div_pow, one_pow, hsq]; linarith [h, hq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsqv with h' | h'
      · have : (0 : ℝ) < 1 / √2 := by positivity
        linarith
      · exact h'
    have hx := congrArg (fun w : E4 => w 0) (upperTwist_upperUntwist (q : E4)).1
    have hy := congrArg (fun w : E4 => w 1) (upperTwist_upperUntwist (q : E4)).1
    simp [upperTwist, (upperUntwist_invariants (q : E4)).2.2, h1, hQ] at hx hy
    have ha : upperAngle (q : E4) = 4 / 3 * (√2 * (q : E4) 3) := by rw [upperAngle, hS, hr]
    rw [ha] at hx hy
    ext i
    fin_cases i <;> simp
    · rw [← hx]; ring
    · rw [← hy]; ring

/-! ### Compatibility -/

open HeegaardFloer.IsGeneratorSpinClass in
/-- A standard zero depends on the field near the point alone. -/
theorem hasStandardZero_congr {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {w w' : ∀ q : M, TangentSpace (𝓡 3) q} {p : M} {k : ℕ} {s : Set M} (hs : IsOpen s)
    (hp : p ∈ s) (h : ∀ q ∈ s, w' q = w q) (hw : HasStandardZero w p k) :
    HasStandardZero w' p k := by
  obtain ⟨e, he, hpe, he0, hlin⟩ := hw
  refine ⟨e.restr s, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) he hs, ?_, he0,
    fun q hq => ?_⟩
  · rw [e.restr_source' s hs]
    exact ⟨hpe, hp⟩
  · rw [e.restr_source' s hs] at hq
    rw [h q hq.2]
    exact hlin q hq.1

open HeegaardFloer FurtherTheory in
/-- **The twisted field is compatible with the waves.** -/
theorem isCompatibleField :
    IsGeneratorSpinClass.IsCompatibleField solidTorusLe solidTorusGe TrefoilDiagram.lowerCircle
      TrefoilDiagram.upperCircle (SphereVectorField.field twistedVector) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hfield : ∀ q : S3, twistedVector q = V q →
      SphereVectorField.field twistedVector q = SphereVectorField.field V q := fun q h => by
    rw [SphereVectorField.field, SphereVectorField.field, h]
  have hzero : ∀ q : S3, SphereVectorField.field twistedVector q = 0 ↔
      SphereVectorField.field V q = 0 := fun q => by
    rw [SphereVectorField.field_eq_zero_iff (inner_twistedVector q),
      SphereVectorField.field_eq_zero_iff (inner_V q), twistedVector_eq_zero_iff]
  have hsnd : IsOpen {q : S3 | normSnd (q : E4) < 1 / 8} :=
    isOpen_lt (contDiff_normSnd.continuous.comp continuous_subtype_val) continuous_const
  have hfst : IsOpen {q : S3 | normFst (q : E4) < 1 / 8} :=
    isOpen_lt (contDiff_normFst.continuous.comp continuous_subtype_val) continuous_const
  refine ⟨SphereVectorField.contMDiff_field inner_twistedVector contDiff_twistedVector,
    point 0 0 1 0 (by norm_num), point 1 0 0 0 (by norm_num),
    fun _ => point 0 0 (-1) 0 (by norm_num), fun _ => point (-1) 0 0 0 (by norm_num),
    fun q => twistedHeight q, 0, ?_, ?_, fun i j _ => Subsingleton.elim i j,
    fun i j _ => Subsingleton.elim i j, ?_, ?_, fun q => ?_,
    ⟨?_, fun _ => ?_, fun _ => ?_, ?_⟩, ?_, fun q hq => ?_,
    ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun i => ?_, fun i => ?_⟩
  · rintro q (rfl | ⟨i, rfl⟩) <;> simp [coe_point, solidTorusLe, solidTorusGe]
  · rintro q (rfl | ⟨i, rfl⟩) <;> simp [coe_point, solidTorusLe, solidTorusGe]
  · rintro ⟨i, h⟩
    have := congrArg (fun q : S3 => (q : E4) 2) h
    simp [coe_point] at this
    norm_num at this
  · rintro ⟨i, h⟩
    have := congrArg (fun q : S3 => (q : E4) 0) h
    simp [coe_point] at this
    norm_num at this
  · rw [hzero, field_eq_zero_iff]
    simp only [range_const, mem_union, mem_insert_iff, mem_singleton_iff]
  · exact hasStandardZero_congr hfst (by simp [coe_point, normFst])
      (fun q hq => hfield q (twistedVector_eq_of_normFst_lt hq))
      (hasStandardZero_snd (Or.inl rfl) (coe_point ..) (Or.inl ⟨rfl, rfl⟩))
  · exact hasStandardZero_congr hfst (by simp [coe_point, normFst])
      (fun q hq => hfield q (twistedVector_eq_of_normFst_lt hq))
      (hasStandardZero_snd (Or.inr rfl) (coe_point ..) (Or.inr ⟨rfl, rfl⟩))
  · exact hasStandardZero_congr hsnd (by simp [coe_point, normSnd])
      (fun q hq => hfield q (twistedVector_eq_of_normSnd_lt hq))
      (hasStandardZero_fst (Or.inr rfl) (coe_point ..) (Or.inr ⟨rfl, rfl⟩))
  · exact hasStandardZero_congr hsnd (by simp [coe_point, normSnd])
      (fun q hq => hfield q (twistedVector_eq_of_normSnd_lt hq))
      (hasStandardZero_fst (Or.inl rfl) (coe_point ..) (Or.inl ⟨rfl, rfl⟩))
  · exact contDiff_twistedHeight.contMDiff.comp contMDiff_coe_sphere
  · have h := twistedHeight_increases (q := q) fun h => hq
      ((SphereVectorField.field_eq_zero_iff (inner_twistedVector q)).2 h)
    rwa [← SphereVectorField.mfderiv_comp_field inner_twistedVector q
      (contDiff_twistedHeight.differentiable (by simp) _)] at h
  · exact (twistedHeight_sign q).1 (le_antisymm hq.1 hq.2)
  · exact (twistedHeight_sign q).2.1 (not_le.1 hq.2)
  · exact (twistedHeight_sign q).2.2 (not_le.1 hq.2)
  · obtain rfl := Subsingleton.elim i 0
    ext q
    rw [mem_range_lowerCircle_iff]
    exact ⟨fun h => ⟨⟨h.1.le, h.1.ge⟩, (lower_flow_iff h.1).2 h.2⟩,
      fun ⟨⟨h, h'⟩, e⟩ => ⟨le_antisymm h h', (lower_flow_iff (le_antisymm h h')).1 e⟩⟩
  · obtain rfl := Subsingleton.elim i 0
    ext q
    rw [mem_range_upperCircle_iff]
    exact ⟨fun h => ⟨⟨h.1.le, h.1.ge⟩, (upper_flow_iff h.1).2 h.2⟩,
      fun ⟨⟨h, h'⟩, e⟩ => ⟨le_antisymm h h', (upper_flow_iff (le_antisymm h h')).1 e⟩⟩

end FloerTheory.GenusOneExample
