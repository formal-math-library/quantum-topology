/-
Tubes about two curves of the standard torus that agree near a common point.
-/
import Canon.Lemmas.Links2.PlumbedTubes.Germ
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tubes about curves of the standard torus

The longitude of the standard torus in `ℝ³` and the curve that winds `m` times around in the
direction of the longitude and `n ≠ 0` times in that of the meridian have common points, one of them
at the parameter `0` of both curves.  They have tubular neighbourhoods which agree near this point,
after an exchange of the coordinate along the core with the first normal coordinate.

## Main results

* `Published2.PlumbedTubes.torusPoint_eq_iff`: when two points of the torus agree.
* `Published2.PlumbedTubes.exists_tubes_torus`: the tubes.
-/

open Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.PlumbedTubes

/-- The point of space over the point with the angles `x` (longitude) and `y` (meridian) of the
standard torus, at height `z` above the torus. -/
def torusPoint (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(2 + (1 + z) * Real.cos y) * Real.cos x, (2 + (1 + z) * Real.cos y) * Real.sin x,
    (1 + z) * Real.sin y]

/-- The angles of a point of the standard torus are determined up to multiples of a full turn. -/
theorem torusPoint_eq_iff {x y x' y' : ℝ} : torusPoint x y 0 = torusPoint x' y' 0 ↔
    (∃ k : ℤ, x - x' = k * (2 * Real.pi)) ∧ ∃ k : ℤ, y - y' = k * (2 * Real.pi) := by
  constructor
  · intro h
    have h0 : (2 + Real.cos y) * Real.cos x = (2 + Real.cos y') * Real.cos x' := by
      simpa [torusPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 : (2 + Real.cos y) * Real.sin x = (2 + Real.cos y') * Real.sin x' := by
      simpa [torusPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 : Real.sin y = Real.sin y' := by
      simpa [torusPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    have hy := Real.neg_one_le_cos y
    have hy' := Real.neg_one_le_cos y'
    have h3 : (2 + Real.cos y) ^ 2 = (2 + Real.cos y') ^ 2 := by
      linear_combination ((2 + Real.cos y) * Real.cos x + (2 + Real.cos y') * Real.cos x') * h0 +
        ((2 + Real.cos y) * Real.sin x + (2 + Real.cos y') * Real.sin x') * h1 -
        (2 + Real.cos y) ^ 2 * Real.sin_sq_add_cos_sq x +
        (2 + Real.cos y') ^ 2 * Real.sin_sq_add_cos_sq x'
    have h4 : 2 + Real.cos y = 2 + Real.cos y' :=
      (sq_eq_sq₀ (by linarith) (by linarith)).1 h3
    rw [h4] at h0 h1
    have h5 : 2 + Real.cos y' ≠ 0 := by linarith
    have key : ∀ {u v : ℝ}, Real.cos u = Real.cos v → Real.sin u = Real.sin v →
        ∃ k : ℤ, u - v = k * (2 * Real.pi) := fun hc hs => by
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
      exact ⟨k, by rw [hk]; ring⟩
    exact ⟨key (mul_left_cancel₀ h5 h0) (mul_left_cancel₀ h5 h1), key (add_left_cancel h4) h2⟩
  · rintro ⟨⟨k, hk⟩, l, hl⟩
    obtain rfl : x = x' + k * (2 * Real.pi) := by linarith
    obtain rfl : y = y' + l * (2 * Real.pi) := by linarith
    simp [torusPoint]

/-- Full turns do not change the point over the torus. -/
theorem torusPoint_add_int (x y z : ℝ) (k l : ℤ) :
    torusPoint (x + k * (2 * Real.pi)) (y + l * (2 * Real.pi)) z = torusPoint x y z := by
  simp [torusPoint]

/-- The point over the torus depends smoothly on its coordinates. -/
theorem contDiff_torusPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun p => torusPoint (f p) (g p) (h p) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [torusPoint] <;> simp <;> fun_prop

/-- The coordinates of the torus are regular at height zero: in linear coordinates without common
kernel the differential of the parametrization is injective at the points of the torus. -/
theorem injective_fderiv_torusPoint {A B C : ℝ × ℂ →L[ℝ] ℝ}
    (h : ∀ v, A v = 0 → B v = 0 → C v = 0 → v = 0) {p : ℝ × ℂ} (hp : C p = 0) :
    Injective (fderiv ℝ (fun q => torusPoint (A q) (B q) (C q)) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd := (contDiff_torusPoint A.contDiff B.contDiff C.contDiff).differentiable (by simp) p
  have hc : ∀ (i : Fin 3) (f' : ℝ × ℂ →L[ℝ] ℝ),
      HasFDerivAt (fun q => torusPoint (A q) (B q) (C q) i) f' p → f' v = 0 := fun i f' hf => by
    have h1 := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp p
      hd.hasFDerivAt).unique hf
    rw [← h1]
    simp [hv]
  have h0 := hc 0 _ (((((C.hasFDerivAt.const_add 1).mul B.hasFDerivAt.cos).const_add 2).mul
    A.hasFDerivAt.cos))
  have h1 := hc 1 _ (((((C.hasFDerivAt.const_add 1).mul B.hasFDerivAt.cos).const_add 2).mul
    A.hasFDerivAt.sin))
  have h2 := hc 2 _ ((C.hasFDerivAt.const_add 1).mul B.hasFDerivAt.sin)
  simp only [Pi.mul_apply, hp, add_zero, one_mul, one_smul, smul_add, add_apply, smul_apply,
    smul_eq_mul] at h0 h1 h2
  have hA := Real.sin_sq_add_cos_sq (A p)
  have hB := Real.sin_sq_add_cos_sq (B p)
  have h3 : -(Real.sin (B p) * B v) + Real.cos (B p) * C v = 0 := by
    linear_combination Real.cos (A p) * h0 + Real.sin (A p) * h1 -
      (-(Real.sin (B p) * B v) + Real.cos (B p) * C v) * hA
  have h4 : (2 + Real.cos (B p)) * A v = 0 := by
    linear_combination Real.cos (A p) * h1 - Real.sin (A p) * h0 - (2 + Real.cos (B p)) * A v * hA
  refine h v ((mul_eq_zero.1 h4).resolve_left (by linarith [Real.neg_one_le_cos (B p)])) ?_ ?_
  · linear_combination Real.cos (B p) * h2 - Real.sin (B p) * h3 - B v * hB
  · linear_combination Real.sin (B p) * h2 + Real.cos (B p) * h3 - C v * hB

/-- The curve of the standard torus that winds `m` times in the direction of the longitude and
`n ≠ 0` times in that of the meridian, for coprime `m` and `n`, and the longitude have tubular
neighbourhoods `T'` and `T` with `T (t, x + i y) = T' (x / n, t - i y)` near the common point at the
parameters `0`. -/
theorem exists_tubes_torus {m n : ℤ} (hmn : IsCoprime m n) (hn : n ≠ 0) :
    ∃ (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K) (T' : Knot.Tube K'),
      (∀ t, K 0 t = torusPoint t 0 0) ∧ (∀ t, K' 0 t = torusPoint (m * t) (n * t) 0) ∧
      ∀ᶠ p : ℝ × ℂ in 𝓝 0, T 0 p = T' 0 ((n : ℝ)⁻¹ * p.2.re, ⟨p.1, -p.2.im⟩) := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  let t' : ℝ × ℂ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℂ
  let x' : ℝ × ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let y' : ℝ × ℂ →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hinj : ∀ {A B C : ℝ × ℂ →L[ℝ] ℝ}, (∀ v, A v = 0 → B v = 0 → C v = 0 → v = 0) →
      (∀ t : ℝ, C (t, 0) = 0) →
      ∀ t : ℝ, Injective (fderiv ℝ (fun q => torusPoint (A q) (B q) (C q)) (t, 0)) :=
    fun h hC t => injective_fderiv_torusPoint h (hC t)
  obtain ⟨K, T, r, hr, hT⟩ := exists_tube_eq_near_core
    (Φ := fun q => torusPoint ((t' + ((m : ℝ) / n) • x') q) (x' q) (y' q))
    (contDiff_torusPoint (ContinuousLinearMap.contDiff _) x'.contDiff y'.contDiff)
    (fun t w => by
      have h := torusPoint_add_int (t + (m : ℝ) / n * w.re) w.re w.im 1 0
      simp only [t', x', y', add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        Complex.imCLM_apply]
      rw [← h]
      congr 1 <;> push_cast <;> ring)
    (fun s t h => by
      simpa [t', x', y', torusPoint_eq_iff] using h)
    (hinj (fun v h1 h2 h3 => by
      have h2' : v.2.re = 0 := h2
      refine Prod.ext ?_ (Complex.ext h2' h3)
      simpa [t', x', h2'] using h1) fun t => by simp [y'])
  obtain ⟨K', T', r', hr', hT'⟩ := exists_tube_eq_near_core
    (Φ := fun q => torusPoint ((x' + (m : ℝ) • t') q) (((n : ℝ) • t') q) ((-y') q))
    (contDiff_torusPoint (ContinuousLinearMap.contDiff _) (ContinuousLinearMap.contDiff _)
      (ContinuousLinearMap.contDiff _))
    (fun t w => by
      have h := torusPoint_add_int (w.re + m * t) (n * t) (-w.im) m n
      simp only [t', x', y', add_apply, smul_apply, neg_apply, smul_eq_mul,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        Complex.reCLM_apply, Complex.imCLM_apply]
      rw [← h]
      congr 1 <;> ring)
    (fun s t h => by
      obtain ⟨a, b, hab⟩ := hmn
      have hab' : (a : ℝ) * m + b * n = 1 := by exact_mod_cast hab
      obtain ⟨⟨k, hk⟩, l, hl⟩ : (∃ k : ℤ, (m : ℝ) * s - m * t = k * (2 * Real.pi)) ∧
          ∃ l : ℤ, (n : ℝ) * s - n * t = l * (2 * Real.pi) := by
        simpa [t', x', y', torusPoint_eq_iff] using h
      refine ⟨a * k + b * l, ?_⟩
      push_cast
      linear_combination a * hk + b * hl - (s - t) * hab')
    (hinj (fun v h1 h2 h3 => by
      have h2' : v.1 = 0 := by simpa [t', hn'] using h2
      refine Prod.ext h2' (Complex.ext ?_ ?_)
      · simpa [t', x', h2'] using h1
      · simpa [y'] using h3) fun t => by simp [y'])
  refine ⟨K, K', T, T', fun t => ?_, fun t => ?_, ?_⟩
  · rw [← T.core, hT t 0 (by simpa using hr.le)]
    simp [t', x', y']
  · rw [← T'.core, hT' t 0 (by simpa using hr'.le)]
    simp [t', x', y']
  · have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 0, ‖p.2‖ < r :=
      (continuous_snd.norm.tendsto' 0 0 (by simp)).eventually_lt_const hr
    have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 0, |p.1| + |p.2.im| < r' :=
      ((by fun_prop : Continuous fun p : ℝ × ℂ => |p.1| + |p.2.im|).tendsto' 0 0
        (by simp)).eventually_lt_const hr'
    filter_upwards [h1, h2] with p hp hp'
    rw [← Prod.mk.eta (p := p), hT _ _ hp.le, hT' _ _ ((Complex.norm_le_abs_re_add_abs_im _).trans
      (by simpa using hp'.le))]
    suffices h : torusPoint (p.1 + m / n * p.2.re) p.2.re p.2.im =
        torusPoint (p.1 + m * ((n : ℝ)⁻¹ * p.2.re)) (n * ((n : ℝ)⁻¹ * p.2.re)) p.2.im by
      simpa [t', x', y'] using h
    rw [mul_inv_cancel_left₀ hn', div_eq_mul_inv, mul_assoc]

end Published2.PlumbedTubes
