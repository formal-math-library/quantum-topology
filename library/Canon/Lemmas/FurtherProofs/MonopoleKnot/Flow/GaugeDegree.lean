/-
The degree of the unit quaternions by which a gauge transformation multiplies spinors.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.GaugeEnergy
import Canon.Lemmas.SeibergWitten.GaugeOrthogonality

/-!
# The degree of a gauge transformation on spinors

A map `g` from a closed three-manifold to the unit circle multiplies the spinors of the spin-c
structure of a field `u` from the right by the unit quaternions `Re g - (Im g) n`, with `n` the
direction of `u`.  Their degree is minus `1 / (4 π²)` times the integral of `g⁻¹ dg ∧ F`, with `F`
the curvature of the base connection on the determinant line.  So the Chern-Simons-Dirac functional
changes by `- 2 π²` times the degree.

## Main definitions

* `FurtherProofs.MonopoleKnot.gaugeQuaternion he u g`: the unit quaternions.

## Main results

* `FurtherProofs.MonopoleKnot.gaugeDegree_gaugeQuaternion`: their degree.
* `FurtherProofs.MonopoleKnot.chernSimonsDirac_gaugeField_sub`: the change of the functional.
-/

open Set MeasureTheory Manifold Matrix
open scoped Manifold ContDiff RealInnerProductSpace Quaternion ComplexConjugate

noncomputable section

namespace FurtherProofs.MonopoleKnot

open SeibergWitten

/-- The scalar triple product of imaginary quaternions. -/
theorem inner_imQ_mul (a b c : Fin 3 → ℝ) : ⟪imQ a, imQ b * imQ c⟫ = a ⬝ᵥ (b ⨯₃ c) := by
  rw [Quaternion.inner_def]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The logarithmic derivative of `c - s n` for a unit vector `n`. -/
theorem star_mul_deriv {n d : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (hd : n ⬝ᵥ d = 0) {c s t : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    star ((c : ℍ[ℝ]) - s • imQ n) * (((-(s * t) : ℝ) : ℍ[ℝ]) - ((c * t) • imQ n + s • imQ d)) =
      imQ (-(t • n) - s • (c • d + s • n ⨯₃ d)) := by
  have h0 : n 0 * d 0 + n 1 * d 1 + n 2 * d 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hd
  ext
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply, vecHead, vecTail]
    linear_combination (c * s * t) * hn + s ^ 2 * h0
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply, vecHead, vecTail]
    linear_combination (-n 0 * t) * hcs
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply, vecHead, vecTail]
    linear_combination (-n 1 * t) * hcs
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, cross_apply, vecHead, vecTail]
    linear_combination (-n 2 * t) * hcs

/-- The triple product of vectors of length one and of rotated vectors orthogonal to it. -/
theorem dot_cross_rotate {n : Fin 3 → ℝ} {d : Fin 3 → Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hd : ∀ k, n ⬝ᵥ d k = 0) {c s : ℝ} (t : Fin 3 → ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    let X : Fin 3 → Fin 3 → ℝ := fun k => -(t k • n) - s • (c • d k + s • n ⨯₃ d k)
    X 0 ⬝ᵥ (X 1 ⨯₃ X 2) = -s ^ 2 * ∑ k, t k * (n ⬝ᵥ (d (k + 1) ⨯₃ d (k + 2))) := by
  intro X
  set A : Fin 3 → Fin 3 → ℝ := fun k => c • d k + s • n ⨯₃ d k with hA
  have h1 : X 0 ⬝ᵥ (X 1 ⨯₃ X 2) = -s ^ 2 * (t 0 * (n ⬝ᵥ (A 1 ⨯₃ A 2)) +
      t 1 * (n ⬝ᵥ (A 2 ⨯₃ A 0)) + t 2 * (n ⬝ᵥ (A 0 ⨯₃ A 1))) - s ^ 3 * (A 0 ⬝ᵥ (A 1 ⨯₃ A 2)) := by
    have hX : ∀ k i, X k i = -(t k * n i) - s * A k i := fun k i => rfl
    simp only [dotProduct, cross_apply, Fin.sum_univ_three, hX]
    simp
    ring
  have hA' : ∀ k, n 0 * A k 0 + n 1 * A k 1 + n 2 * A k 2 = 0 := fun k => by
    have h := hd k
    simp only [dotProduct, Fin.sum_univ_three] at h
    simp [hA, cross_apply, vecHead, vecTail]
    linear_combination c * h
  have h2 : ∀ i j, n ⬝ᵥ (A i ⨯₃ A j) = n ⬝ᵥ (d i ⨯₃ d j) := fun i j => by
    simp only [hA, dotProduct, cross_apply, Fin.sum_univ_three]
    simp
    linear_combination (n 0 * (d i 1 * d j 2 - d i 2 * d j 1) +
      n 1 * (d i 2 * d j 0 - d i 0 * d j 2) + n 2 * (d i 0 * d j 1 - d i 1 * d j 0)) *
        (hcs + s ^ 2 * hn)
  have h3 : A 0 ⬝ᵥ (A 1 ⨯₃ A 2) = 0 := by
    have e0 := hA' 0
    have e1 := hA' 1
    have e2 := hA' 2
    simp only [dotProduct, cross_apply, Fin.sum_univ_three]
    simp only [cons_val_zero, cons_val_one, cons_val]
    generalize A 0 = a at *
    generalize A 1 = b at *
    generalize A 2 = f at *
    linear_combination (-(a 0 * (b 1 * f 2 - b 2 * f 1) + a 1 * (b 2 * f 0 - b 0 * f 2) +
      a 2 * (b 0 * f 1 - b 1 * f 0))) * hn + (n 0 * (b 1 * f 2 - b 2 * f 1) +
      n 1 * (b 2 * f 0 - b 0 * f 2) + n 2 * (b 0 * f 1 - b 1 * f 0)) * e0 +
      (n 0 * (f 1 * a 2 - f 2 * a 1) + n 1 * (f 2 * a 0 - f 0 * a 2) +
        n 2 * (f 0 * a 1 - f 1 * a 0)) * e1 + (n 0 * (a 1 * b 2 - a 2 * b 1) +
      n 1 * (a 2 * b 0 - a 0 * b 2) + n 2 * (a 0 * b 1 - a 1 * b 0)) * e2
  rw [h1, h2, h2, h2, h3, Fin.sum_univ_three]
  simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

section Field

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The unit quaternions by which a gauge transformation multiplies the spinors. -/
def gaugeQuaternion (g : Y → ℂ) (y : Y) : ℍ[ℝ] := spinorSMul (direction he u y) (g y) 1

/-- Gauge transformations act on spinors by right multiplication. -/
theorem spinorSMul_eq_mul_gaugeQuaternion (g : Y → ℂ) (y : Y) (ψ : ℍ[ℝ]) :
    spinorSMul (direction he u y) (g y) ψ = ψ * gaugeQuaternion he u g y := by
  rw [gaugeQuaternion, spinorSMul, spinorSMul, one_mul]

variable {he u} {g : Y → ℂ}

/-- The unit quaternions of a gauge transformation are smooth. -/
theorem gaugeQuaternion_mem (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : g ∈ MonopoleFloer.gaugeGroup Y) :
    gaugeQuaternion he u g ∈ InstantonFloer.Closed.gaugeGroup Y :=
  ⟨contMDiff_spinorSMul hn hg.1 contMDiff_const, fun y => by
    rw [gaugeQuaternion, norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu y)) (hg.2 y),
      norm_one]⟩

/-- The density of the degree of the unit quaternions of a gauge transformation. -/
theorem inner_gaugeQuaternion (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hg : g ∈ MonopoleFloer.gaugeGroup Y) (y : Y) :
    let q := gaugeQuaternion he u g
    ⟪(q y)⁻¹ * frameDeriv e 0 q y,
        ((q y)⁻¹ * frameDeriv e 1 q y) * ((q y)⁻¹ * frameDeriv e 2 q y)⟫ =
      (g y).im ^ 2 * ∑ k, (conj (g y) * frameDeriv e k g y).im *
        curvature he u y 0 0 (k + 1) (k + 2) := by
  intro q
  set n := direction he u with hndef
  have hn1 : n y 0 ^ 2 + n y 1 ^ 2 + n y 2 ^ 2 = 1 := direction_sq_add_sq_add_sq he u (hu y)
  have hd : ∀ k, n y ⬝ᵥ frameDeriv e k n y = 0 := fun k =>
    direction_dotProduct_frameDeriv_of_unit hn (fun x => by
      simpa [dotProduct, Fin.sum_univ_three, sq] using direction_sq_add_sq_add_sq he u (hu x)) k y
  have hcs : (g y).re ^ 2 + (g y).im ^ 2 = 1 := by
    have h := Complex.sq_norm (g y)
    rw [hg.2 y, Complex.normSq_apply] at h
    linear_combination -h
  have hq : q = fun x => ((g x).re : ℍ[ℝ]) - (g x).im • imQ (n x) := funext fun x => one_mul _
  have hinv : (q y)⁻¹ = star (((g y).re : ℍ[ℝ]) - (g y).im • imQ (n y)) := by
    have h1 := Quaternion.self_mul_star (q y)
    rw [Quaternion.normSq_eq_norm_mul_self, (gaugeQuaternion_mem hu hn hg).2 y, one_mul,
      Quaternion.coe_one] at h1
    rw [eq_comm, ← congrFun hq y]
    exact eq_inv_of_mul_eq_one_right h1
  have hk : ∀ k, (q y)⁻¹ * frameDeriv e k q y =
      imQ (-((conj (g y) * frameDeriv e k g y).im • n y) -
        (g y).im • ((g y).re • frameDeriv e k n y + (g y).im • n y ⨯₃ frameDeriv e k n y)) := by
    intro k
    have h1 := frameDeriv_re_sub_im_smul (e := e) (N := fun x => imQ (n x))
      (hg.1.mdifferentiableAt (x := y) (by simp))
      ((imQCLM.contMDiff.comp hn).mdifferentiableAt (by simp)) k
    have h2 : frameDeriv e k (fun x => imQ (n x)) y = imQ (frameDeriv e k n y) :=
      frameDeriv_clm_apply e k imQCLM (hn.mdifferentiableAt (by simp))
    have h3 := frameDeriv_eq_I_mul_im_mul (e := e) hg.1 hg.2 k y
    set t := (conj (g y) * frameDeriv e k g y).im
    have h4 : (frameDeriv e k g y).re = -((g y).im * t) := by
      rw [h3]
      simp
      ring
    have h5 : (frameDeriv e k g y).im = (g y).re * t := by
      rw [h3]
      simp
      ring
    rw [hinv, hq, h1, h2, h4, h5, ← star_mul_deriv hn1 (hd k) hcs, sub_sub]
  rw [hk, hk, hk, inner_imQ_mul]
  refine (dot_cross_rotate hn1 hd (fun k => (conj (g y) * frameDeriv e k g y).im) hcs).trans ?_
  simp only [curvature, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_sub, mul_neg,
    Finset.sum_neg_distrib, neg_mul, hndef]

end Field

/-- **The degree of the unit quaternions of a gauge transformation** pairs its class with the
curvature of the base connection. -/
theorem gaugeDegree_gaugeQuaternion [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} (e : InstantonFloer.Closed.OrientedFrame o)
    {u : (x : Y) → TangentSpace (𝓡 3) x} {g : Y → ℂ} (hu : ∀ y, u y ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (hg : g ∈ MonopoleFloer.gaugeGroup Y) :
    InstantonFloer.Closed.gaugeDegree e (gaugeQuaternion e.isFrame u g) =
      1 / (4 * Real.pi ^ 2) * ∫ y, ∑ k, (conj (g y) * frameDeriv e.toFun k g y).im *
        curvature e.isFrame u y 0 0 (k + 1) (k + 2) ∂frameVolume e.toFun := by
  set F : Y → ℝ := fun y => ∑ k, (conj (g y) * frameDeriv e.toFun k g y).im *
    curvature e.isFrame u y 0 0 (k + 1) (k + 2) with hF
  set w : Y → ℝ := fun y => (g y).re * (g y).im with hw
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (g y).re := Complex.reCLM.contMDiff.comp hg.1
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (g y).im := Complex.imCLM.contMDiff.comp hg.1
  obtain ⟨hi, h0⟩ := integral_sum_frameDeriv_mul_curvature_zero e.isFrame hn
    (fun x => direction_sq_add_sq_add_sq e.isFrame u (hu x))
    (fun i x => direction_dotProduct_frameDeriv_of_unit hn (fun x => by
      simpa [dotProduct, Fin.sum_univ_three, sq] using
        direction_sq_add_sq_add_sq e.isFrame u (hu x)) i x)
    (w := w) (hre.mul him) (HasCompactSupport.of_compactSpace _)
  have hFc : Continuous F := by
    have hc : ∀ k : Fin 3, Continuous fun y => curvature e.isFrame u y 0 0 (k + 1) (k + 2) :=
      fun k => by
        have hD : ∀ j, Continuous fun y => imQ (frameDeriv e.toFun j (direction e.isFrame u) y) :=
          fun j => continuous_imQ.comp (contMDiff_frameDeriv
            (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame j) hn).continuous
        simp only [curvature_zero_eq_re]
        exact Quaternion.continuous_re.comp
          (((continuous_imQ.comp hn.continuous).mul (hD (k + 1))).mul (hD (k + 2)))
    refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ (hc k)
    exact Complex.continuous_im.comp ((Complex.continuous_conj.comp hg.1.continuous).mul
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn e.isFrame k) hg.1).continuous)
  have hFi : Integrable F (frameVolume e.toFun) :=
    MonopoleFloer.integrable_frameVolume e.isFrame hFc
  have hd : ∀ y, (g y).im ^ 2 * F y = 1 / 2 * F y - 1 / 2 * ∑ k, frameDeriv e.toFun k w y *
      curvature e.isFrame u y 0 0 (k + 1) (k + 2) := by
    intro y
    have hcs : (g y).re ^ 2 + (g y).im ^ 2 = 1 := by
      have h := Complex.sq_norm (g y)
      rw [hg.2 y, Complex.normSq_apply] at h
      linear_combination -h
    have hw' : ∀ k, frameDeriv e.toFun k w y = ((g y).re ^ 2 - (g y).im ^ 2) *
        (conj (g y) * frameDeriv e.toFun k g y).im := fun k => by
      have h1 := frameDeriv_fun_smul e.toFun k (hre.mdifferentiableAt (x := y) (by simp))
        (him.mdifferentiableAt (x := y) (by simp))
      have h2 : frameDeriv e.toFun k (fun y => (g y).re) y = (frameDeriv e.toFun k g y).re :=
        frameDeriv_clm_apply e.toFun k Complex.reCLM (hg.1.mdifferentiableAt (by simp))
      have h3 : frameDeriv e.toFun k (fun y => (g y).im) y = (frameDeriv e.toFun k g y).im :=
        frameDeriv_clm_apply e.toFun k Complex.imCLM (hg.1.mdifferentiableAt (by simp))
      have h4 := frameDeriv_eq_I_mul_im_mul (e := e.toFun) hg.1 hg.2 k y
      set t := (conj (g y) * frameDeriv e.toFun k g y).im
      refine h1.trans ?_
      rw [h2, h3, h4]
      simp
      ring
    simp only [hF, hw', Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    linear_combination (1 / 2 * ((conj (g y) * frameDeriv e.toFun k g y).im *
      curvature e.isFrame u y 0 0 (k + 1) (k + 2))) * hcs
  have h1 : InstantonFloer.Closed.gaugeDegree e (gaugeQuaternion e.isFrame u g) =
      1 / (2 * Real.pi ^ 2) * ∫ y, (g y).im ^ 2 * F y ∂frameVolume e.toFun :=
    congrArg _ (integral_congr_ae (ae_of_all _ fun y => inner_gaugeQuaternion hu hn hg y))
  simp only [hd] at h1
  rw [h1, integral_sub (hFi.const_mul _) (hi.const_mul _), integral_const_mul, integral_const_mul,
    h0]
  ring

/-- **The change of the functional** under a gauge transformation. -/
theorem chernSimonsDirac_gaugeField_sub [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y} (e : InstantonFloer.Closed.OrientedFrame o)
    {u : (x : Y) → TangentSpace (𝓡 3) x} {g : Y → ℂ}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hg : g ∈ MonopoleFloer.gaugeGroup Y) {x : MonopoleFloer.Field Y}
    (hx : MonopoleFloer.IsSmoothField x) :
    chernSimonsDirac e.isFrame u (MonopoleFloer.gaugeField e.isFrame u g x) -
        chernSimonsDirac e.isFrame u x =
      -(2 * Real.pi ^ 2) *
        InstantonFloer.Closed.gaugeDegree e (gaugeQuaternion e.isFrame u g) := by
  have hd : ∀ y k, MonopoleFloer.starCurvature e.isFrame u 0 y k =
      curvature e.isFrame u y 0 0 (k + 1) (k + 2) := fun y k => by
    have h0 : (fun i j : Fin 3 => frameDeriv e.toFun i (fun z : Y => (0 : Y → Fin 3 → ℝ) z j) y) =
        0 := funext fun i => funext fun j => frameDeriv_fun_const e.toFun i (0 : ℝ) y
    rw [MonopoleFloer.starCurvature, h0]
    rfl
  rw [chernSimonsDirac_gaugeField e.isFrame u hu hu0 hg hx,
    gaugeDegree_gaugeQuaternion e hu0 (contMDiff_direction e.isFrame u hu hu0) hg]
  simp only [hd]
  field_simp
  ring

end FurtherProofs.MonopoleKnot
