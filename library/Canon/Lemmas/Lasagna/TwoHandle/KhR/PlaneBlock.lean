/-
Linear automorphisms of four-space which keep a plane.
-/
import Canon.Lemmas.Lasagna.TwoHandle.KhR.SphereChart
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Linear maps which keep the plane

In the complex coordinates `z = (y₀, y₁)` and `w = (y₂, y₃)` a linear map which keeps the plane
`w = 0` is `(z, w) ↦ (α z + β z̄ + B w, γ w + δ w̄)`.  If it preserves orientation then after the
reflection `σ (z, w) = (-z̄, w̄)` if necessary, `‖β‖ < ‖α‖` and `‖δ‖ < ‖γ‖`, and then it is
joined to the identity through such maps.

## Main results

* `Lasagna.CapChart.exists_path`: the path.
* `Lasagna.CapChart.exists_coefficients`: the coefficients of a linear map which keeps the plane.
-/

open Complex Set Function
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Lasagna.CapChart

/-- The coordinates along the plane, as a complex number. -/
def tangential : E4 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 4)).smulRight I

/-- The coordinates across the plane, as a complex number. -/
def transverse : E4 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (2 : Fin 4)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight I

/-- The point with given complex coordinates. -/
def ofPair (z w : ℂ) : E4 := !₂[z.re, z.im, w.re, w.im]

theorem tangential_apply (y : E4) : tangential y = ⟨y 0, y 1⟩ := by
  apply Complex.ext <;> simp [tangential]

theorem transverse_apply (y : E4) : transverse y = ⟨y 2, y 3⟩ := by
  apply Complex.ext <;> simp [transverse]

@[simp] theorem tangential_ofPair (z w : ℂ) : tangential (ofPair z w) = z := by
  simp [tangential_apply, ofPair]

@[simp] theorem transverse_ofPair (z w : ℂ) : transverse (ofPair z w) = w := by
  simp [transverse_apply, ofPair]

@[simp] theorem ofPair_tangential_transverse (y : E4) :
    ofPair (tangential y) (transverse y) = y := by
  ext i
  fin_cases i <;> simp [ofPair, tangential_apply, transverse_apply]

theorem eq_of_coordinates {y y' : E4} (h : tangential y = tangential y')
    (h' : transverse y = transverse y') : y = y' := by
  rw [← ofPair_tangential_transverse y, h, h', ofPair_tangential_transverse]

theorem mem_planeSubmodule_iff {y : E4} : y ∈ planeSubmodule ↔ transverse y = 0 := by
  simp [mem_planeSubmodule, transverse_apply, Complex.ext_iff]

theorem norm_sub_ofPair_zero (y : E4) : ‖y - ofPair (tangential y) 0‖ = ‖transverse y‖ := by
  rw [transverse_apply, Complex.norm_def, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_four, ofPair, tangential_apply, Complex.normSq_apply, sq]

theorem norm_transverse_le (y : E4) : ‖transverse y‖ ≤ ‖y‖ := by
  rw [transverse_apply, Complex.norm_def, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp [Fin.sum_univ_four, Complex.normSq_apply, ← sq]
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

theorem contDiff_ofPair : ContDiff ℝ ∞ fun p : ℂ × ℂ => ofPair p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [ofPair]
  · exact reCLM.contDiff.comp contDiff_fst
  · exact imCLM.contDiff.comp contDiff_fst
  · exact reCLM.contDiff.comp contDiff_snd
  · exact imCLM.contDiff.comp contDiff_snd

/-- A real linear map of the complex plane in complex coordinates. -/
theorem exists_conformal_coefficients (f : ℂ →ₗ[ℝ] ℂ) :
    ∃ α β : ℂ, ∀ z, f z = α * z + β * conj z := by
  refine ⟨(f 1 - I * f I) / 2, (f 1 + I * f I) / 2, fun z => ?_⟩
  have h : f z = z.re * f 1 + z.im * f I := by
    have e : z = z.re • (1 : ℂ) + z.im • I := by simp
    conv_lhs => rw [e]
    rw [map_add, f.map_smul, f.map_smul, real_smul, real_smul]
  have hc : conj z = (z.re : ℂ) - z.im * I := by
    apply Complex.ext <;> simp
  rw [h, hc]
  have hI : I * I = -1 := I_mul_I
  linear_combination (z.im : ℂ) * f I * hI + (f 1 - I * f I) / 2 * re_add_im z

theorem eq_zero_of_conformal {α β z : ℂ} (h : ‖β‖ < ‖α‖) (hz : α * z + β * conj z = 0) :
    z = 0 := by
  have e : ‖α‖ * ‖z‖ = ‖β‖ * ‖z‖ := by
    rw [← norm_mul, eq_neg_of_add_eq_zero_left hz, norm_neg, norm_mul, Complex.norm_conj]
  by_contra hne
  nlinarith [norm_pos_iff.2 hne]

theorem sub_mul_norm_le_conformal (α β z : ℂ) :
    (‖α‖ - ‖β‖) * ‖z‖ ≤ ‖α * z + β * conj z‖ := by
  have h := norm_sub_norm_le (α * z) (-(β * conj z))
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_conj] at h
  rw [sub_mul]
  exact h

/-- The coefficients of a linear map which keeps the plane. -/
theorem exists_coefficients (L : E4 →L[ℝ] E4) (hL : ∀ y ∈ planeSubmodule, L y ∈ planeSubmodule) :
    ∃ (α β γ δ : ℂ) (B : E4 →L[ℝ] ℂ), ∀ y,
      tangential (L y) = α * tangential y + β * conj (tangential y) + B y ∧
      transverse (L y) = γ * transverse y + δ * conj (transverse y) ∧
      (transverse y = 0 → B y = 0) := by
  let first : ℂ →ₗ[ℝ] E4 :=
    { toFun := fun z => ofPair z 0
      map_add' := fun a b => by ext i; fin_cases i <;> simp [ofPair]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [ofPair] }
  let second : ℂ →ₗ[ℝ] E4 :=
    { toFun := fun w => ofPair 0 w
      map_add' := fun a b => by ext i; fin_cases i <;> simp [ofPair]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [ofPair] }
  obtain ⟨α, β, h1⟩ := exists_conformal_coefficients
    ((tangential.toLinearMap.comp L.toLinearMap).comp first)
  obtain ⟨γ, δ, h2⟩ := exists_conformal_coefficients
    ((transverse.toLinearMap.comp L.toLinearMap).comp second)
  let B : E4 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    ((tangential.toLinearMap.comp L.toLinearMap).comp (second.comp transverse.toLinearMap))
  refine ⟨α, β, γ, δ, B, fun y => ?_⟩
  have hy : y = first (tangential y) + second (transverse y) := by
    ext i
    fin_cases i <;> simp [first, second, ofPair, tangential_apply, transverse_apply]
  refine ⟨?_, ?_, fun h => ?_⟩
  · conv_lhs => rw [hy]
    rw [map_add, map_add, ← h1]
    rfl
  · have h0 : transverse (L (first (tangential y))) = 0 := mem_planeSubmodule_iff.1
      (hL _ (mem_planeSubmodule_iff.2 (by simp [first])))
    conv_lhs => rw [hy]
    rw [map_add, map_add, h0, zero_add, ← h2]
    rfl
  · show tangential (L (second (transverse y))) = 0
    rw [h, map_zero, map_zero, map_zero]

/-- The determinant in these coordinates. -/
theorem det_eq {L : E4 →L[ℝ] E4} {α β γ δ : ℂ} {B : E4 →L[ℝ] ℂ}
    (h : ∀ y, tangential (L y) = α * tangential y + β * conj (tangential y) + B y ∧
      transverse (L y) = γ * transverse y + δ * conj (transverse y) ∧
      (transverse y = 0 → B y = 0)) :
    L.det = (‖α‖ ^ 2 - ‖β‖ ^ 2) * (‖γ‖ ^ 2 - ‖δ‖ ^ 2) := by
  have hL : ∀ y, L y = ofPair (α * tangential y + β * conj (tangential y) + B y)
      (γ * transverse y + δ * conj (transverse y)) := fun y => by
    rw [← (h y).1, ← (h y).2.1, ofPair_tangential_transverse]
  have b0 : B (EuclideanSpace.single (0 : Fin 4) 1) = 0 := (h _).2.2 (by
    simp [transverse_apply, Complex.ext_iff])
  have b1 : B (EuclideanSpace.single (1 : Fin 4) 1) = 0 := (h _).2.2 (by
    simp [transverse_apply, Complex.ext_iff])
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp [-LinearMap.det_toMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, LinearMap.toMatrix_apply, hL, ofPair, b0, b1,
    tangential_apply, transverse_apply, Complex.normSq_apply, Fin.succAbove]
  ring

/-- A smooth path of injective linear maps which keep the plane, from `L` to the identity. -/
theorem exists_path {L : E4 →L[ℝ] E4} {α β γ δ : ℂ} {B : E4 →L[ℝ] ℂ}
    (h : ∀ y, tangential (L y) = α * tangential y + β * conj (tangential y) + B y ∧
      transverse (L y) = γ * transverse y + δ * conj (transverse y) ∧
      (transverse y = 0 → B y = 0))
    (h1 : ‖β‖ < ‖α‖) (h2 : ‖δ‖ < ‖γ‖) :
    ∃ P : ℝ → E4 →L[ℝ] E4, ContDiff ℝ ∞ (fun p : ℝ × E4 => P p.1 p.2) ∧ Continuous P ∧
      P 0 = L ∧ P 1 = ContinuousLinearMap.id ℝ E4 ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Bijective (P s)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, P s y ∈ planeSubmodule ↔ y ∈ planeSubmodule := by
  let a : ℂ → ℝ → ℂ := fun c t => exp ((1 - t : ℝ) * log c)
  let b : ℂ → ℂ → ℝ → ℂ := fun c d t => ((1 - t) * Real.exp (-t * Real.log ‖c‖) : ℝ) * d
  let f : ℝ → E4 → E4 := fun t y =>
    ofPair (a α t * tangential y + b α β t * conj (tangential y) + ((1 - t : ℝ) : ℂ) * B y)
      (a γ t * transverse y + b γ δ t * conj (transverse y))
  have hlin : ∀ t, ∀ u v : E4, f t (u + v) = f t u + f t v := fun t u v => by
    refine eq_of_coordinates ?_ ?_ <;> simp only [f, map_add, tangential_ofPair,
      transverse_ofPair] <;> ring
  have hsmul : ∀ t (c : ℝ) (u : E4), f t (c • u) = c • f t u := fun t c u => by
    refine eq_of_coordinates ?_ ?_ <;> simp only [f, map_smul, tangential_ofPair,
      transverse_ofPair, real_smul, map_mul, conj_ofReal] <;> ring
  let P : ℝ → E4 →L[ℝ] E4 := fun t => LinearMap.toContinuousLinearMap
    { toFun := f t, map_add' := hlin t, map_smul' := hsmul t }
  have hP : ∀ t y, P t y = f t y := fun t y => rfl
  clear_value P
  have hsmf : ContDiff ℝ ∞ fun p : ℝ × E4 => f p.1 p.2 := by
    have hr : ContDiff ℝ ∞ fun p : ℝ × E4 => ((1 - p.1 : ℝ) : ℂ) :=
      ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)
    have ha : ∀ c : ℂ, ContDiff ℝ ∞ fun p : ℝ × E4 => a c p.1 := fun c =>
      contDiff_exp.comp (hr.mul contDiff_const)
    have hb : ∀ c d : ℂ, ContDiff ℝ ∞ fun p : ℝ × E4 => b c d p.1 := fun c d =>
      (ofRealCLM.contDiff.comp ((contDiff_const.sub contDiff_fst).mul
        (Real.contDiff_exp.comp (contDiff_fst.neg.mul contDiff_const)))).mul contDiff_const
    have hs : ∀ T : E4 →L[ℝ] ℂ, ContDiff ℝ ∞ fun p : ℝ × E4 => T p.2 := fun T =>
      T.contDiff.comp contDiff_snd
    have hconj : ∀ T : E4 →L[ℝ] ℂ, ContDiff ℝ ∞ fun p : ℝ × E4 => conj (T p.2) := fun T =>
      conjCLE.contDiff.comp (hs T)
    exact contDiff_ofPair.comp
      (((((ha α).mul (hs tangential)).add ((hb α β).mul (hconj tangential))).add
          (hr.mul (hs B))).prodMk
        (((ha γ).mul (hs transverse)).add ((hb γ δ).mul (hconj transverse))))
  have hsm : ContDiff ℝ ∞ fun p : ℝ × E4 => P p.1 p.2 := by simpa only [hP] using hsmf
  have hlt : ∀ {c d : ℂ}, ‖d‖ < ‖c‖ → ∀ t ∈ Icc (0 : ℝ) 1, ‖b c d t‖ < ‖a c t‖ := by
    intro c d hcd t ht
    have hc : 0 < ‖c‖ := (norm_nonneg d).trans_lt hcd
    have ea : ‖a c t‖ = Real.exp (-t * Real.log ‖c‖) * ‖c‖ := by
      rw [Complex.norm_exp, show (((1 - t : ℝ) : ℂ) * log c).re = -t * Real.log ‖c‖ + Real.log ‖c‖
        by simp [log_re]; ring, Real.exp_add, Real.exp_log hc]
    rw [ea, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by linarith [ht.2]) (Real.exp_pos _).le)]
    have := Real.exp_pos (-t * Real.log ‖c‖)
    nlinarith [mul_le_of_le_one_left (mul_nonneg this.le (norm_nonneg d))
      (show (1 - t) ≤ 1 by linarith [ht.1])]
  have htr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, transverse (P s y) = 0 ↔ transverse y = 0 := fun s hs y =>
    ⟨fun h0 => eq_zero_of_conformal (hlt h2 s hs) (by simpa [hP, f] using h0),
      fun h0 => by simp [hP, f, h0]⟩
  have hne : ∀ {c d : ℂ}, ‖d‖ < ‖c‖ → c ≠ 0 := fun {c d} hcd hc => by
    rw [hc, norm_zero] at hcd
    linarith [norm_nonneg d]
  refine ⟨P, hsm, ?_, ?_, ?_, fun s hs => ?_, fun s hs y => ?_⟩
  · refine (continuous_clm_apply (𝕜 := ℝ)).2 fun y => ?_
    have hi : Continuous fun t : ℝ => (t, y) := continuous_id.prodMk continuous_const
    exact hsm.continuous.comp hi
  · refine ContinuousLinearMap.ext fun y => ?_
    rw [hP]
    refine eq_of_coordinates ?_ ?_
    · simp [f, a, b, (h y).1, exp_log (hne h1)]
    · simp [f, a, b, (h y).2.1, exp_log (hne h2)]
  · refine ContinuousLinearMap.ext fun y => ?_
    rw [hP, ContinuousLinearMap.id_apply]
    refine eq_of_coordinates ?_ ?_ <;> simp [f, a, b]
  · have hinj : Injective (P s) := by
      refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
      have hw : transverse y = 0 := (htr s hs y).1 (by rw [hy, map_zero])
      have hB : B y = 0 := (h y).2.2 hw
      have hz : tangential y = 0 := by
        refine eq_zero_of_conformal (hlt h1 s hs) ?_
        have := congrArg tangential hy
        simpa [hP, f, hB] using this
      exact eq_of_coordinates (by rw [hz, map_zero]) (by rw [hw, map_zero])
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (P s).toLinearMap) hinj⟩
  · rw [mem_planeSubmodule_iff, mem_planeSubmodule_iff, htr s hs y]

end Lasagna.CapChart

end
