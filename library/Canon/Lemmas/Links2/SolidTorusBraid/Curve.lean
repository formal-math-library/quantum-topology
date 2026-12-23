import Canon.Published2.SolidTorusBraid.Winding
import Canon.Lemmas.Knot.SphereRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The curve traced around the core of a solid torus

The points of the unit sphere of `ℝ⁴ = ℂ²` with first complex coordinate different from zero form
an open solid torus `S¹ × ℂ`, with the pair `(e^{iθ}, z)` at the point `(e^{iθ}, z) / √(1 + |z|²)`.
This file has the facts about a curve that runs `w` times around this solid torus while its second
coordinate follows a closed plane curve.

* `Published2.SolidTorusBraid.braidCurve w W`: the curve.
* `contDiff_braidCurve`, `braidCurve_mem_sphere`, `braidCurve_periodic`,
  `deriv_braidCurve_ne_zero`, `braidCurve_injective`: it is a smooth closed curve on the sphere
  with nowhere vanishing velocity, and it is simple if the `w` strands of the plane curve are
  distinct at every time.
* `exists_isWindingKnot`, `IsWindingKnot.contDiff`, `IsWindingKnot.periodic`,
  `IsWindingKnot.ne`: these plane curves are the ones that braidCurve a closed `w`-braid.
-/

open Real
open scoped ContDiff Manifold

namespace Published2.SolidTorusBraid

/-- The curve `t ↦ (e^{iwt}, W t) / √(1 + |W t|²)` in `ℝ⁴ = ℂ²`. -/
noncomputable def braidCurve (w : ℕ) (W : ℝ → ℂ) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  (√(1 + ‖W t‖ ^ 2))⁻¹ • !₂[cos (w * t), sin (w * t), (W t).re, (W t).im]

variable {w : ℕ} {W : ℝ → ℂ}

private theorem sqrt_pos' (z : ℂ) : 0 < √(1 + ‖z‖ ^ 2) := sqrt_pos.2 (by positivity)

/-- The curve lies on the unit sphere. -/
theorem braidCurve_mem_sphere (w : ℕ) (W : ℝ → ℂ) (t : ℝ) :
    braidCurve w W t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h1 : ‖(!₂[cos (w * t), sin (w * t), (W t).re, (W t).im] : EuclideanSpace ℝ (Fin 4))‖ =
      √(1 + ‖W t‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    congr 1
    have h := Complex.sq_norm (W t)
    rw [Complex.normSq_apply] at h
    have h' := cos_sq_add_sin_sq (w * t)
    simp only [norm_eq_abs, sq_abs]
    simp
    nlinarith
  rw [mem_sphere_zero_iff_norm, braidCurve, norm_smul, h1, norm_inv, norm_eq_abs,
    abs_of_pos (sqrt_pos' _), inv_mul_cancel₀ (sqrt_pos' _).ne']

/-- The curve is smooth if the plane curve is. -/
theorem contDiff_braidCurve (w : ℕ) (hW : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (braidCurve w W) := by
  have h0 : ContDiff ℝ ∞ fun t => 1 + ‖W t‖ ^ 2 := contDiff_const.add (hW.norm_sq ℝ)
  have h1 : ContDiff ℝ ∞ fun t => (√(1 + ‖W t‖ ^ 2))⁻¹ :=
    (h0.sqrt fun t => (by positivity)).inv fun t => (sqrt_pos' _).ne'
  refine h1.smul ?_
  rw [contDiff_euclidean]
  have hre : ContDiff ℝ ∞ fun t => (W t).re := Complex.reCLM.contDiff.comp hW
  have him : ContDiff ℝ ∞ fun t => (W t).im := Complex.imCLM.contDiff.comp hW
  intro i
  fin_cases i
  · exact contDiff_cos.comp (contDiff_const.mul contDiff_id)
  · exact contDiff_sin.comp (contDiff_const.mul contDiff_id)
  · exact hre
  · exact him

/-- The curve is closed if the plane curve is. -/
theorem braidCurve_periodic (w : ℕ) (hper : Function.Periodic W (2 * π)) :
    Function.Periodic (braidCurve w W) (2 * π) := by
  intro t
  rw [braidCurve, braidCurve, hper t, mul_add, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- The velocity of the curve vanishes nowhere, as it moves around the core with positive
speed. -/
theorem deriv_braidCurve_ne_zero (hw : 0 < w) (hW : ContDiff ℝ ∞ W) (t : ℝ) :
    deriv (braidCurve w W) t ≠ 0 := by
  intro h
  have hd : HasDerivAt (braidCurve w W) 0 t := by
    rw [← h]
    exact ((contDiff_braidCurve w hW).differentiable (by simp)).differentiableAt.hasDerivAt
  have hi : ∀ i : Fin 4, HasDerivAt (fun s => braidCurve w W s i) 0 t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
  have h0 := hi 0
  have h1 := hi 1
  -- the angle around the core, taken from the angle `w * t`, has derivative zero and `w`
  set g : ℝ → ℝ := fun s => (√(1 + ‖W s‖ ^ 2))⁻¹ with hg
  have hgd : DifferentiableAt ℝ g t :=
    ((((contDiff_const.add (hW.norm_sq ℝ)).sqrt fun t => (by positivity)).inv
      fun t => (sqrt_pos' _).ne').differentiable (n := ∞) (by simp)).differentiableAt
  have hc : HasDerivAt (fun s : ℝ => (w : ℝ) * s) w t := by
    simpa using (hasDerivAt_id t).const_mul (w : ℝ)
  have e0 := (hgd.hasDerivAt.mul ((hasDerivAt_cos _).comp t hc)).unique h0
  have e1 := (hgd.hasDerivAt.mul ((hasDerivAt_sin _).comp t hc)).unique h1
  rw [Function.comp_apply] at e0 e1
  have hgt : g t ≠ 0 := inv_ne_zero (sqrt_pos' _).ne'
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  refine mul_ne_zero hgt hw' ?_
  linear_combination cos (w * t) * e1 - sin (w * t) * e0 - g t * w * cos_sq_add_sin_sq (w * t)

/-- Two parameters with the same point of the curve differ by a multiple of the period, if the
strands of the plane curve are distinct at every time. -/
theorem braidCurve_injective (hw : 0 < w) (hper : Function.Periodic W (2 * π))
    (hdist : ∀ (t : ℝ) (k : ℕ), 0 < k → k < w → W (t + k * (2 * π / w)) ≠ W t) {s t : ℝ}
    (h : braidCurve w W s = braidCurve w W t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have hs := sqrt_pos' (W s)
  have ht := sqrt_pos' (W t)
  have e := fun i => congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x i) h
  have e0 : (√(1 + ‖W s‖ ^ 2))⁻¹ * cos (w * s) = (√(1 + ‖W t‖ ^ 2))⁻¹ * cos (w * t) := e 0
  have e1 : (√(1 + ‖W s‖ ^ 2))⁻¹ * sin (w * s) = (√(1 + ‖W t‖ ^ 2))⁻¹ * sin (w * t) := e 1
  have e2 : (√(1 + ‖W s‖ ^ 2))⁻¹ * (W s).re = (√(1 + ‖W t‖ ^ 2))⁻¹ * (W t).re := e 2
  have e3 : (√(1 + ‖W s‖ ^ 2))⁻¹ * (W s).im = (√(1 + ‖W t‖ ^ 2))⁻¹ * (W t).im := e 3
  -- the distances to the core agree
  have hr : (√(1 + ‖W s‖ ^ 2))⁻¹ = (√(1 + ‖W t‖ ^ 2))⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    calc (√(1 + ‖W s‖ ^ 2))⁻¹ ^ 2
        = ((√(1 + ‖W s‖ ^ 2))⁻¹ * cos (w * s)) ^ 2 + ((√(1 + ‖W s‖ ^ 2))⁻¹ * sin (w * s)) ^ 2 := by
          linear_combination -(√(1 + ‖W s‖ ^ 2))⁻¹ ^ 2 * cos_sq_add_sin_sq (w * s)
      _ = ((√(1 + ‖W t‖ ^ 2))⁻¹ * cos (w * t)) ^ 2 + ((√(1 + ‖W t‖ ^ 2))⁻¹ * sin (w * t)) ^ 2 := by
          rw [e0, e1]
      _ = (√(1 + ‖W t‖ ^ 2))⁻¹ ^ 2 := by
          linear_combination (√(1 + ‖W t‖ ^ 2))⁻¹ ^ 2 * cos_sq_add_sin_sq (w * t)
  rw [hr] at e0 e1 e2 e3
  have hpos : (√(1 + ‖W t‖ ^ 2))⁻¹ ≠ 0 := inv_ne_zero ht.ne'
  have hW : W s = W t := Complex.ext (mul_left_cancel₀ hpos e2) (mul_left_cancel₀ hpos e3)
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hpos e0) (mul_left_cancel₀ hpos e1))
  -- the number of turns is a multiple of the number of strands
  have hst : s = t + m * (2 * π / w) := by
    field_simp
    linear_combination hm
  obtain ⟨q, r, hr0, hrw, hqr⟩ : ∃ (q : ℤ) (r : ℕ), 0 ≤ r ∧ r < w ∧ m = r + q * w := by
    refine ⟨m / w, (m % w).toNat, Nat.zero_le _, ?_, ?_⟩
    · have := Int.emod_lt_of_pos m (b := w) (by exact_mod_cast hw)
      have := Int.emod_nonneg m (b := w) (by exact_mod_cast hw.ne')
      omega
    · have := Int.emod_nonneg m (b := w) (by exact_mod_cast hw.ne')
      rw [Int.toNat_of_nonneg this, mul_comm, add_comm]
      exact (Int.mul_ediv_add_emod m w).symm
  have hq : s = t + r * (2 * π / w) + q * (2 * π) := by
    rw [hst, hqr]
    push_cast
    field_simp
    ring
  rcases Nat.eq_zero_or_pos r with hr1 | hr1
  · exact ⟨q, by rw [hq, hr1]; push_cast; ring⟩
  · refine absurd ?_ (hdist t r hr1 hrw)
    rw [← hW, hq]
    exact (hper.int_mul q _).symm

/-- A smooth closed plane curve whose `w` strands are distinct at every time traces a closed
`w`-braid. -/
theorem exists_isWindingKnot (hw : 0 < w) (hW : ContDiff ℝ ∞ W)
    (hper : Function.Periodic W (2 * π))
    (hdist : ∀ (t : ℝ) (k : ℕ), 0 < k → k < w → W (t + k * (2 * π / w)) ≠ W t) :
    ∃ K, IsWindingKnot w W K :=
  ⟨Knot.Link.ofSphereCurve (fun _ => braidCurve w W) (fun _ => contDiff_braidCurve w hW)
    (fun _ => braidCurve_mem_sphere w W) (fun _ => braidCurve_periodic w hper)
    (fun _ => deriv_braidCurve_ne_zero hw hW)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, braidCurve_injective hw hper hdist h⟩),
    hw, fun t => ⟨_, inv_pos.2 (sqrt_pos' (W t)), rfl⟩⟩

namespace IsWindingKnot

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The four coordinates of a closed braid traced by a plane curve. -/
theorem exists_coord (h : IsWindingKnot w W K) (t : ℝ) : ∃ r : ℝ, 0 < r ∧
    (K 0 t : EuclideanSpace ℝ (Fin 4)) 0 = r * cos (w * t) ∧
    (K 0 t : EuclideanSpace ℝ (Fin 4)) 1 = r * sin (w * t) ∧
    (K 0 t : EuclideanSpace ℝ (Fin 4)) 2 = r * (W t).re ∧
    (K 0 t : EuclideanSpace ℝ (Fin 4)) 3 = r * (W t).im := by
  obtain ⟨r, hr, he⟩ := h.2 t
  exact ⟨r, hr, by rw [he]; rfl, by rw [he]; rfl, by rw [he]; rfl, by rw [he]; rfl⟩

/-- The distance factor of the point of a closed braid is read off from its first two
coordinates, and the plane curve is the quotient of the last two by it. -/
theorem eq_div (h : IsWindingKnot w W K) (t : ℝ) :
    W t = ((((K 0 t : EuclideanSpace ℝ (Fin 4)) 2 : ℝ) : ℂ) +
      ((K 0 t : EuclideanSpace ℝ (Fin 4)) 3 : ℝ) * Complex.I) /
      ((√((K 0 t : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (K 0 t : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) : ℝ) : ℂ) := by
  obtain ⟨r, hr, e0, e1, e2, e3⟩ := h.exists_coord t
  have hs : √((r * cos (w * t)) ^ 2 + (r * sin (w * t)) ^ 2) = r := by
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, sqrt_sq hr.le]
  rw [e0, e1, e2, e3, hs, eq_div_iff (by exact_mod_cast hr.ne')]
  push_cast
  linear_combination (-(r : ℂ)) * Complex.re_add_im (W t)

/-- The first two coordinates of a closed braid do not vanish together. -/
theorem axis_pos (h : IsWindingKnot w W K) (t : ℝ) :
    0 < (K 0 t : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (K 0 t : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
  obtain ⟨r, hr, e0, e1, -⟩ := h.exists_coord t
  rw [e0, e1, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  positivity

/-- The plane curve of a closed braid is smooth. -/
theorem contDiff (h : IsWindingKnot w W K) : ContDiff ℝ ∞ W := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hK := K.contDiff_coe_sphere 0
  have hi : ∀ i : Fin 4, ContDiff ℝ ∞ fun t => (K 0 t : EuclideanSpace ℝ (Fin 4)) i :=
    contDiff_euclidean.1 hK
  have hs : ContDiff ℝ ∞ fun t => (√((K 0 t : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
      (K 0 t : EuclideanSpace ℝ (Fin 4)) 1 ^ 2))⁻¹ :=
    ((((hi 0).pow 2).add ((hi 1).pow 2)).sqrt fun t => (h.axis_pos t).ne').inv
      fun t => (sqrt_pos.2 (h.axis_pos t)).ne'
  have hc : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun t => (f t : ℂ) := fun f hf =>
    Complex.ofRealCLM.contDiff.comp hf
  rw [funext h.eq_div]
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  exact ((hc _ (hi 2)).add ((hc _ (hi 3)).mul contDiff_const)).mul (hc _ hs)

/-- The plane curve of a closed braid is closed. -/
theorem periodic (h : IsWindingKnot w W K) : Function.Periodic W (2 * π) := fun t => by
  rw [h.eq_div, h.eq_div, K.periodic 0 t]

/-- The strands of the plane curve of a closed braid are distinct at every time. -/
theorem ne (h : IsWindingKnot w W K) (t : ℝ) {k : ℕ} (hk : 0 < k) (hkw : k < w) :
    W (t + k * (2 * π / w)) ≠ W t := by
  intro he
  have hw : (w : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  obtain ⟨r, hr, hs⟩ := h.2 (t + k * (2 * π / w))
  obtain ⟨r', hr', ht⟩ := h.2 t
  have ha : (w : ℝ) * (t + k * (2 * π / w)) = w * t + k * (2 * π) := by field_simp
  rw [ha, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi, he] at hs
  -- the two points lie on the same ray, so they are equal
  have hv : (K 0 (t + k * (2 * π / w)) : EuclideanSpace ℝ (Fin 4)) = (r / r') •
      (K 0 t : EuclideanSpace ℝ (Fin 4)) := by
    rw [hs, ht, smul_smul, div_mul_cancel₀ _ hr'.ne']
  have hn := congrArg norm hv
  rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, norm_eq_abs,
    abs_of_pos (div_pos hr hr')] at hn
  rw [← hn, one_smul] at hv
  obtain ⟨-, m, hm⟩ := K.injective (Subtype.ext hv)
  have hkm : (k : ℝ) = m * w := by
    have h2 : (2 * π : ℝ) ≠ 0 := by positivity
    rw [add_sub_cancel_left] at hm
    field_simp at hm
    linarith
  have hkm' : (k : ℤ) = m * w := by exact_mod_cast hkm
  have hm0 : 0 < m := by
    by_contra hc
    have : m * (w : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) (by positivity)
    omega
  have : (w : ℤ) ≤ m * w := le_mul_of_one_le_left (by positivity) hm0
  omega

end IsWindingKnot

end Published2.SolidTorusBraid
