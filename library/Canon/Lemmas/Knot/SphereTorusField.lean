/-
Vector fields of the 3-sphere invariant under the rotations of the two complex coordinates.
-/
import Canon.Lemmas.EulerStructure.SphereTwist
import Canon.Lemmas.Knot.PolarChart
import Canon.Lemmas.Knot.SphereTubeOrientation
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Kirby.FennRourkeWitness

/-!
# Torus-invariant fields of the 3-sphere

For a point `(z₁, z₂)` of the 3-sphere write `Q = |z₂|²`.  Three functions `A`, `B`, `C` of `Q`
give the field `A T₁ + B R + C T₂`, where `T₁ = (i z₁, 0)` and `T₂ = (0, i z₂)` rotate the two
coordinates and `R = (-Q z₁, (1 - Q) z₂)` is the radial field of the tubes of the great circle.
This file writes these fields in the quaternion frame, in the coordinates of the twisted tubes of
the great circle and of their polar charts, says where they vanish, and follows them under the
exchange of the two coordinates.

## Main definitions and results

* `Knot.SphereTube.torusField A B C`: the field.
* `Knot.SphereTube.torusField_tube`, `Knot.SphereTube.torusField_polar`: the field in the
  coordinates of a twisted tube and of a polar chart of it.
* `Knot.SphereTube.torusCoeff_ne_zero`: where the field has no zeros.
* `Knot.SphereTube.mfderiv_swap_torusField`: its image under the exchange of the coordinates.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Knot.SphereTube

/-- The sum `x₂² + x₃²`, the square of the modulus of the second complex coordinate. -/
def sndSq (y : EuclideanSpace ℝ (Fin 4)) : ℝ := y 2 ^ 2 + y 3 ^ 2

/-- The quaternion coefficients of `(i z₁, 0)` at the point `(z₁, z₂)` of the sphere. -/
def fstRotCoeff (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[y 0 ^ 2 + y 1 ^ 2, y 2 * y 1 - y 3 * y 0, y 2 * y 0 + y 3 * y 1]

/-- The quaternion coefficients of `(0, i z₂)` at the point `(z₁, z₂)` of the sphere. -/
def sndRotCoeff (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(y 2 ^ 2 + y 3 ^ 2), y 2 * y 1 - y 3 * y 0, y 2 * y 0 + y 3 * y 1]

/-- The quaternion coefficients of the field `A T₁ + B R + C T₂`. -/
def torusCoeff (A B C : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  A (sndSq y) • fstRotCoeff y + B (sndSq y) • radialCoeff y + C (sndSq y) • sndRotCoeff y

/-- The vector field `A T₁ + B R + C T₂` of the 3-sphere. -/
def torusField (A B C : ℝ → ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TangentSpace (𝓡 3) x :=
  Manifold.quatFrame x (torusCoeff A B C x)

/-- The squared modulus of the second coordinate is continuous. -/
theorem continuous_sndSq : Continuous sndSq := by
  unfold sndSq
  fun_prop

/-- The coefficients of a field with continuous profiles are continuous. -/
theorem continuous_torusCoeff {A B C : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (hC : Continuous C) : Continuous (torusCoeff A B C) := by
  unfold torusCoeff fstRotCoeff sndRotCoeff
  exact (((hA.comp continuous_sndSq).smul (by fun_prop)).add
    ((hB.comp continuous_sndSq).smul continuous_radialCoeff)).add
    ((hC.comp continuous_sndSq).smul (by fun_prop))

/-- On the sphere `Q` lies between `0` and `1`. -/
theorem sndSq_mem_Icc (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sndSq x ∈ Icc (0 : ℝ) 1 := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four x
  unfold sndSq
  exact ⟨by positivity, by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]⟩

/-- The field is not zero at a point where the profiles do not vanish together, the first not
vanishing on the circle `z₂ = 0` and the third not on the circle `z₁ = 0`. -/
theorem torusCoeff_ne_zero {A B C : ℝ → ℝ} (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : A (sndSq x) ≠ 0 ∨ B (sndSq x) ≠ 0 ∨ C (sndSq x) ≠ 0)
    (h0 : sndSq x = 0 → A (sndSq x) ≠ 0) (h1 : sndSq x = 1 → C (sndSq x) ≠ 0) :
    torusCoeff A B C x ≠ 0 := by
  intro hz
  set y : EuclideanSpace ℝ (Fin 4) := (x : EuclideanSpace ℝ (Fin 4)) with hy
  have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 1 :=
    Manifold.sum_sq_of_mem_sphere_fin_four x
  set a := A (sndSq y) with ha
  set b := B (sndSq y) with hb
  set c := C (sndSq y) with hc
  have e0 : a * (y 0 ^ 2 + y 1 ^ 2) - c * (y 2 ^ 2 + y 3 ^ 2) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hz
    simp [torusCoeff, fstRotCoeff, sndRotCoeff, radialCoeff] at this
    linarith
  have e1 : (a + c) * (y 2 * y 1 - y 3 * y 0) + b * (y 2 * y 0 + y 3 * y 1) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hz
    simp [torusCoeff, fstRotCoeff, sndRotCoeff, radialCoeff] at this
    linarith
  have e2 : (a + c) * (y 2 * y 0 + y 3 * y 1) - b * (y 2 * y 1 - y 3 * y 0) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hz
    simp [torusCoeff, fstRotCoeff, sndRotCoeff, radialCoeff] at this
    linarith
  by_cases hQ0 : sndSq y = 0
  · refine h0 hQ0 ?_
    have hq : y 2 ^ 2 + y 3 ^ 2 = 0 := hQ0
    have hp : y 0 ^ 2 + y 1 ^ 2 = 1 := by linarith
    rw [hp, hq] at e0
    simpa using e0
  by_cases hQ1 : sndSq y = 1
  · refine h1 hQ1 ?_
    have hq : y 2 ^ 2 + y 3 ^ 2 = 1 := hQ1
    have hp : y 0 ^ 2 + y 1 ^ 2 = 0 := by linarith
    rw [hp, hq] at e0
    simpa using e0
  have hq : y 2 ^ 2 + y 3 ^ 2 ≠ 0 := hQ0
  have hp : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := fun hp => hQ1 (by unfold sndSq; linarith)
  have hN : (y 0 ^ 2 + y 1 ^ 2) * (y 2 ^ 2 + y 3 ^ 2) ≠ 0 := mul_ne_zero hp hq
  have hb0 : b = 0 := by
    refine (mul_eq_zero.1 (?_ : b * ((y 0 ^ 2 + y 1 ^ 2) * (y 2 ^ 2 + y 3 ^ 2)) = 0)).resolve_right
      hN
    linear_combination (y 2 * y 0 + y 3 * y 1) * e1 - (y 2 * y 1 - y 3 * y 0) * e2
  have hac : a + c = 0 := by
    refine (mul_eq_zero.1
      (?_ : (a + c) * ((y 0 ^ 2 + y 1 ^ 2) * (y 2 ^ 2 + y 3 ^ 2)) = 0)).resolve_right hN
    linear_combination (y 2 * y 1 - y 3 * y 0) * e1 + (y 2 * y 0 + y 3 * y 1) * e2
  have ha0 : a = 0 := by linear_combination e0 + (y 2 ^ 2 + y 3 ^ 2) * hac - a * hsum
  rcases h with h | h | h
  · exact h ha0
  · exact h hb0
  · exact h (show c = 0 by linarith)

/-- The derivative of a twisted tube in the direction of the circle coordinate, as a quaternion
product. -/
theorem fderiv_tubeFun_fst (k : ℤ) (p : ℝ × ℂ) :
    fderiv ℝ (tubeFun k) p (1, 0) =
      Manifold.quatMul (tubeFun k p)
        (fstRotCoeff (tubeFun k p) + (k : ℝ) • sndRotCoeff (tubeFun k p)) := by
  obtain ⟨h0, h1, h2, h3⟩ := fderiv_tubeFun_circle k p
  have hsum : tubeFun k p 0 ^ 2 + tubeFun k p 1 ^ 2 + tubeFun k p 2 ^ 2 + tubeFun k p 3 ^ 2 =
      1 := by
    have h := EuclideanSpace.norm_sq_eq (tubeFun k p)
    rw [norm_tubeFun] at h
    simp [Fin.sum_univ_four] at h
    linarith
  have g0 : fderiv ℝ (tubeFun k) p (1, 0) 0 = -tubeFun k p 1 := by
    rw [h0, tubeFun_apply_one]; ring
  have g1 : fderiv ℝ (tubeFun k) p (1, 0) 1 = tubeFun k p 0 := by
    rw [h1, tubeFun_apply_zero]
  have g2 : fderiv ℝ (tubeFun k) p (1, 0) 2 = -((k : ℝ) * tubeFun k p 3) := by
    rw [h2, tubeFun_apply_three]; ring
  have g3 : fderiv ℝ (tubeFun k) p (1, 0) 3 = (k : ℝ) * tubeFun k p 2 := by
    rw [h3, tubeFun_apply_two]; ring
  ext i
  fin_cases i
  · change fderiv ℝ (tubeFun k) p (1, 0) 0 = _
    rw [g0]
    simp [Manifold.quatMul_apply_zero, fstRotCoeff, sndRotCoeff]
    linear_combination (tubeFun k p 1) * hsum
  · change fderiv ℝ (tubeFun k) p (1, 0) 1 = _
    rw [g1]
    simp [Manifold.quatMul_apply_one, fstRotCoeff, sndRotCoeff]
    linear_combination -(tubeFun k p 0) * hsum
  · change fderiv ℝ (tubeFun k) p (1, 0) 2 = _
    rw [g2]
    simp [Manifold.quatMul_apply_two, fstRotCoeff, sndRotCoeff]
    linear_combination ((k : ℝ) * tubeFun k p 3) * hsum
  · change fderiv ℝ (tubeFun k) p (1, 0) 3 = _
    rw [g3]
    simp [Manifold.quatMul_apply_three, fstRotCoeff, sndRotCoeff]
    linear_combination -((k : ℝ) * tubeFun k p 2) * hsum

/-- The derivative of a twisted tube in the angular direction of the discs, as a quaternion
product. -/
theorem fderiv_tubeFun_angular (k : ℤ) (p : ℝ × ℂ) :
    fderiv ℝ (tubeFun k) p (0, Complex.I * p.2) =
      Manifold.quatMul (tubeFun k p) (sndRotCoeff (tubeFun k p)) := by
  obtain ⟨t, w⟩ := p
  have hd : DifferentiableAt ℝ (tubeFun k) (t, w) :=
    ((contDiff_tubeFun k).differentiable (by simp)) _
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have hcurve : HasDerivAt (fun s : ℝ => ((t, Complex.exp ((s : ℂ) * Complex.I) * w) : ℝ × ℂ))
      (0, Complex.I * w) 0 := (hasDerivAt_const (0 : ℝ) t).prodMk (hexp.mul_const w)
  have hF : HasFDerivAt (tubeFun k) (fderiv ℝ (tubeFun k) (t, w))
      ((fun s : ℝ => ((t, Complex.exp ((s : ℂ) * Complex.I) * w) : ℝ × ℂ)) 0) := by
    simpa using hd.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt (0 : ℝ) hcurve
  have hρ : ∀ s : ℝ, rho (t, Complex.exp ((s : ℂ) * Complex.I) * w) = rho (t, w) := fun s => by
    unfold rho
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have htw : HasDerivAt (fun s : ℝ => twist k (t, Complex.exp ((s : ℂ) * Complex.I) * w))
      (Complex.I * twist k (t, w)) 0 := by
    have h := (hexp.mul_const w).const_mul (Complex.exp ((k : ℂ) * t * Complex.I))
    refine h.congr_deriv ?_
    unfold twist
    ring
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) htw
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) htw
  have hcoord : ∀ i : Fin 4, HasDerivAt
      (fun s : ℝ => tubeFun k (t, Complex.exp ((s : ℂ) * Complex.I) * w) i)
      (fderiv ℝ (tubeFun k) (t, w) (0, Complex.I * w) i) 0 := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hcomp
  have hsum : tubeFun k (t, w) 0 ^ 2 + tubeFun k (t, w) 1 ^ 2 + tubeFun k (t, w) 2 ^ 2 +
      tubeFun k (t, w) 3 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (tubeFun k (t, w))
    rw [norm_tubeFun] at h
    simp [Fin.sum_univ_four] at h
    linarith
  have g0 : fderiv ℝ (tubeFun k) (t, w) (0, Complex.I * w) 0 = 0 := by
    refine (hcoord 0).unique ?_
    simp only [tubeFun_apply_zero, hρ]
    exact hasDerivAt_const _ _
  have g1 : fderiv ℝ (tubeFun k) (t, w) (0, Complex.I * w) 1 = 0 := by
    refine (hcoord 1).unique ?_
    simp only [tubeFun_apply_one, hρ]
    exact hasDerivAt_const _ _
  have g2 : fderiv ℝ (tubeFun k) (t, w) (0, Complex.I * w) 2 = -tubeFun k (t, w) 3 := by
    refine (hcoord 2).unique ?_
    simp only [tubeFun_apply_two, tubeFun_apply_three, hρ]
    exact (hre.const_mul (rho (t, w))⁻¹).congr_deriv (by simp)
  have g3 : fderiv ℝ (tubeFun k) (t, w) (0, Complex.I * w) 3 = tubeFun k (t, w) 2 := by
    refine (hcoord 3).unique ?_
    simp only [tubeFun_apply_two, tubeFun_apply_three, hρ]
    exact (him.const_mul (rho (t, w))⁻¹).congr_deriv (by simp)
  ext i
  fin_cases i
  · change fderiv ℝ (tubeFun k) (t, w) (0, Complex.I * w) 0 = _
    rw [g0]
    simp [Manifold.quatMul_apply_zero, sndRotCoeff]
    ring
  · change fderiv ℝ (tubeFun k) (t, w) (0, Complex.I * w) 1 = _
    rw [g1]
    simp [Manifold.quatMul_apply_one, sndRotCoeff]
    ring
  · change fderiv ℝ (tubeFun k) (t, w) (0, Complex.I * w) 2 = _
    rw [g2]
    simp [Manifold.quatMul_apply_two, sndRotCoeff]
    linear_combination (tubeFun k (t, w) 3) * hsum
  · change fderiv ℝ (tubeFun k) (t, w) (0, Complex.I * w) 3 = _
    rw [g3]
    simp [Manifold.quatMul_apply_three, sndRotCoeff]
    linear_combination -(tubeFun k (t, w) 2) * hsum

/-- On a tube point the value of `Q` is `r² / (1 + r²)`, `r` the modulus of the disc
coordinate. -/
theorem sndSq_tubeFun (k : ℤ) (p : ℝ × ℂ) :
    sndSq (tubeFun k p) = ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2) :=
  tubeFun_two_sq_add_three_sq k p

/-- The value of `Q` at a point of a twisted tube, as a point of the sphere. -/
theorem sndSq_tube (k : ℤ) (p : ℝ × ℂ) :
    sndSq (tube k 0 p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2) :=
  sndSq_tubeFun k p

/-- In the coordinates of the `k` times twisted tube the field `A T₁ + B R + C T₂` is the image
of `(A, (B + (C - k A) i) w)`. -/
theorem torusField_tube (A B C : ℝ → ℝ) (k : ℤ) (p : ℝ × ℂ) :
    torusField A B C (tube k 0 p) =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube k 0) p
        (A (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)),
          ((B (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) : ℂ) +
            ((C (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) - k * A (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) : ℝ) : ℂ) *
              Complex.I) * p.2) := by
  have h1 := mfderiv_tubeMap_eq_quatFrame k p (1, 0) _ (fderiv_tubeFun_fst k p)
  have h2 := mfderiv_tubeMap_eq_quatFrame k p (0, p.2) _ (fderiv_tubeFun_radial k p)
  have h3 := mfderiv_tubeMap_eq_quatFrame k p (0, Complex.I * p.2) _
    (fderiv_tubeFun_angular k p)
  change torusField A B C (tubeMap k p) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap k) p _
  unfold torusField torusCoeff
  rw [show sndSq ((tubeMap k p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4)) = ‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2) from sndSq_tubeFun k p]
  set a := A (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) with ha
  set b := B (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) with hb
  set c := C (‖p.2‖ ^ 2 / (1 + ‖p.2‖ ^ 2)) with hc
  have hv : ((a, ((b : ℂ) + ((c - k * a : ℝ) : ℂ) * Complex.I) * p.2) : ℝ × ℂ) =
      a • ((1, 0) : ℝ × ℂ) + b • ((0, p.2) : ℝ × ℂ) +
        (c - k * a) • ((0, Complex.I * p.2) : ℝ × ℂ) := by
    refine Prod.ext (by simp) ?_
    simp [Complex.real_smul]
    ring
  set d := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap k) p with hd
  have hd3 : d (a • ((1, 0) : ℝ × ℂ) + b • ((0, p.2) : ℝ × ℂ) +
      (c - k * a) • ((0, Complex.I * p.2) : ℝ × ℂ)) =
      a • d ((1, 0) : ℝ × ℂ) + b • d ((0, p.2) : ℝ × ℂ) +
        (c - k * a) • d ((0, Complex.I * p.2) : ℝ × ℂ) :=
    (d.map_add _ _).trans (congrArg₂ (· + ·) ((d.map_add _ _).trans
      (congrArg₂ (· + ·) (d.map_smul _ _) (d.map_smul _ _))) (d.map_smul _ _))
  rw [hv, hd3, h1, h2, h3, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  congr 1
  change a • fstRotCoeff (tubeFun k p) + b • radialCoeff (tubeFun k p) +
    c • sndRotCoeff (tubeFun k p) = _
  module

/-- In a polar chart `(x, y, s) ↦ (x, (a + b s) e^{iy})` of a twisted tube the field is the image
of `(A, C - k A, (a + b s) B / b)`. -/
theorem torusField_polar (A B C : ℝ → ℝ) (k : ℤ) {a b : ℝ} (hb : b ≠ 0) (p : ℝ × ℝ × ℝ) :
    torusField A B C (tube k 0 (Tube.polarMap a b p)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => tube k 0 (Tube.polarMap a b q)) p
        (A ((a + b * p.2.2) ^ 2 / (1 + (a + b * p.2.2) ^ 2)),
          C ((a + b * p.2.2) ^ 2 / (1 + (a + b * p.2.2) ^ 2)) -
            k * A ((a + b * p.2.2) ^ 2 / (1 + (a + b * p.2.2) ^ 2)),
          (a + b * p.2.2) / b * B ((a + b * p.2.2) ^ 2 / (1 + (a + b * p.2.2) ^ 2))) := by
  rw [torusField_tube, Tube.mfderiv_comp_polarMap, Tube.fderiv_polarMap]
  have hn : ‖(Tube.polarMap a b p).2‖ ^ 2 = (a + b * p.2.2) ^ 2 := by
    unfold Tube.polarMap
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [hn]
  congr 2
  unfold Tube.polarMap
  have hbB : b * ((a + b * p.2.2) / b * B ((a + b * p.2.2) ^ 2 / (1 + (a + b * p.2.2) ^ 2))) =
      (a + b * p.2.2) * B ((a + b * p.2.2) ^ 2 / (1 + (a + b * p.2.2) ^ 2)) := by
    field_simp
  simp only [hbB]
  push_cast
  ring

/-- The reflection of a tube composes its differential with the half turn. -/
theorem mfderiv_rev {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) (i : Fin n) (p v : ℝ × ℂ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T.rev i) p v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (-p.1, starRingEnd ℂ p.2)
        (-v.1, starRingEnd ℂ v.2) := by
  have hfd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (Tube.halfTurn p) :=
    ((T.contMDiff i).mdifferentiable (by simp)) _
  have hed : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Tube.halfTurn p :=
    ((Tube.contMDiff_cle Tube.halfTurn).mdifferentiable (by simp)) _
  have h : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ Tube.halfTurn) p v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (Tube.halfTurn p)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Tube.halfTurn p v) :=
    congrArg (fun φ => φ v) (mfderiv_comp p hfd hed)
  rw [Tube.mfderiv_cle] at h
  exact h

/-- The exchange of the two coordinates turns `Q` into `1 - Q`. -/
theorem sndSq_swap (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sndSq (Kirby.swapDiffeomorph x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 1 - sndSq x := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four x
  change sndSq (Manifold.swapPairs (x : EuclideanSpace ℝ (Fin 4))) = _
  rw [Manifold.swapPairs_apply]
  simp [sndSq]
  linarith

/-- The exchange of the two coordinates exchanges the two rotations and reverses the radial
field. -/
theorem mfderiv_swap_torusField (A B C : ℝ → ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    mfderiv (𝓡 3) (𝓡 3) Kirby.swapDiffeomorph x (torusField A B C x) =
      torusField (fun q => C (1 - q)) (fun q => -B (1 - q)) (fun q => A (1 - q))
        (Kirby.swapDiffeomorph x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  apply Manifold.injective_mvfderiv_coe_sphere_three (Kirby.swapDiffeomorph x)
  change mvfderiv (𝓡 3) _ _ _ = mvfderiv (𝓡 3) _ _ _
  unfold torusField
  rw [Manifold.mvfderiv_coe_quatFrame]
  have h1 := Manifold.mfderiv_comp_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))
    (fun y => Manifold.swapPairs y) x Manifold.swapPairs.toContinuousLinearEquiv.differentiableAt
  have h2 : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
        Kirby.swapDiffeomorph) x =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (Kirby.swapDiffeomorph x)).comp (mfderiv (𝓡 3) (𝓡 3) Kirby.swapDiffeomorph x) :=
    mfderiv_comp x (Manifold.mdifferentiableAt_coe_sphere (n := 3) _)
      (Kirby.swapDiffeomorph.mdifferentiable (by simp) x)
  have h3 : fderiv ℝ (fun y => Manifold.swapPairs y) (x : EuclideanSpace ℝ (Fin 4)) =
      (Manifold.swapPairs : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    (Manifold.swapPairs : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).fderiv
  have h4 : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      EuclideanSpace ℝ (Fin 4)) (Kirby.swapDiffeomorph x)
      (mfderiv (𝓡 3) (𝓡 3) Kirby.swapDiffeomorph x
        (Manifold.quatFrame x (torusCoeff A B C x))) =
      Manifold.swapPairs (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) x (Manifold.quatFrame x (torusCoeff A B C x))) := by
    have e := congrArg (fun φ => φ (Manifold.quatFrame x (torusCoeff A B C x))) (h2.symm.trans h1)
    rw [h3] at e
    exact e
  rw [h4, Manifold.mvfderiv_coe_quatFrame]
  unfold torusCoeff
  simp only [sndSq_swap, sub_sub_cancel]
  have hs : ((Kirby.swapDiffeomorph x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = Manifold.swapPairs (x : EuclideanSpace ℝ (Fin 4)) := rfl
  rw [hs, Manifold.swapPairs_apply, Manifold.swapPairs_apply]
  ext i
  fin_cases i <;>
    simp [Manifold.quatMul_apply_zero, Manifold.quatMul_apply_one, Manifold.quatMul_apply_two,
      Manifold.quatMul_apply_three, fstRotCoeff, sndRotCoeff, radialCoeff] <;>
    ring

end Knot.SphereTube
