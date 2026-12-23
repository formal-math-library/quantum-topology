/-
The axes of isometries of the hyperbolic plane and the traces of their matrices.
-/
import Canon.Lemmas.Teichmuller.Penner.IsometryPlane
import Canon.Published3.Geometry.IsometryAxis

/-!
# Axes in the upper half-plane

The Möbius map of a matrix `g` of `SL(2, ℝ)` has an axis if and only if `(tr g)² > 4`, and the axis
is unique up to the parameter: its points are the zeros of a quadratic function of the plane.

## Main statements

* `Published3.Hyperbolic.exists_isAxis_iff`: there is an axis if and only if `(tr g)² > 4`.
* `Published3.Hyperbolic.range_eq_of_isAxis`: the points of an axis.
* `Published3.Hyperbolic.range_eq_range_of_isAxis`: an isometry of the plane has at most one axis.
-/

namespace Published3.Hyperbolic

open Matrix MatrixGroups UpperHalfPlane

variable {g : SL(2, ℝ)} {c d : ℝ → ℍ}

/-- An axis is carried into itself. -/
theorem mapsTo_of_isAxis {f : ℍ → ℍ} (hc : IsAxis f c) :
    Set.MapsTo f (Set.range c) (Set.range c) := by
  obtain ⟨-, ℓ, -, h⟩ := hc
  rintro - ⟨t, rfl⟩
  exact ⟨t + ℓ, (h t).symm⟩

/-- The axes of `p g p⁻¹` are the images of those of `g`. -/
theorem isAxis_conj (hc : IsAxis (g • ·) c) (p : SL(2, ℝ)) :
    IsAxis (fun z : ℍ => (p * g * p⁻¹) • z) fun t => p • c t := by
  obtain ⟨hc, ℓ, hℓ, h⟩ := hc
  refine ⟨(isometry_smul ℍ p).comp hc, ℓ, hℓ, fun t => ?_⟩
  change (p * g * p⁻¹) • p • c t = p • c (t + ℓ)
  rw [mul_smul, inv_smul_smul, mul_smul, ← h t]

/-- The Möbius map of a matrix with an axis has `(tr g)² > 4`. -/
theorem four_lt_of_isAxis (hc : IsAxis (g • ·) c) : 4 < (g 0 0 + g 1 1) ^ 2 := by
  by_contra! ht
  have hm := mapsTo_of_isAxis hc
  obtain ⟨hi, ℓ, hℓ, h⟩ := hc
  simp only at h
  by_cases h0 : g 0 0 + g 1 1 = 0
  · have h1 : (g * g) • c 0 = c 0 := by
      rw [smul_eq_self_iff_fixQuadratic, fixQuadratic_mul_self, h0, Complex.ofReal_zero, zero_mul]
    rw [mul_smul, h, h] at h1
    linarith [hi.injective h1]
  · have h1 := smul_eq_self_of_mapsTo_range hi hm ht h0 ⟨0, rfl⟩
    rw [h] at h1
    linarith [hi.injective h1]

/-- The imaginary axis is an axis of the dilation `z ↦ a² z`, in one of its directions. -/
theorem exists_isAxis_slDilation {a : ℝ} (ha : a ≠ 0) (ha1 : a ^ 2 ≠ 1) :
    ∃ c : ℝ → ℍ, IsAxis (slDilation a ha • ·) c := by
  have hl : Real.log (a ^ 2) ≠ 0 := by
    rw [Real.log_ne_zero]
    exact ⟨by positivity, ha1, by nlinarith [sq_nonneg a]⟩
  rcases hl.lt_or_gt with hl | hl
  · refine ⟨fun t => imAxis (-t), isometry_imAxis.comp (IsometryEquiv.neg ℝ).isometry, _,
      neg_pos.2 hl, fun t => ?_⟩
    change slDilation a ha • imAxis (-t) = _
    rw [slDilation_smul_imAxis]
    congr 1
    ring
  · exact ⟨imAxis, isometry_imAxis, _, hl, slDilation_smul_imAxis a ha⟩

/-- The points of an axis of this dilation are those of the imaginary axis. -/
theorem mem_range_iff_of_isAxis_slDilation {a : ℝ} {ha : a ≠ 0} (ha1 : a ^ 2 ≠ 1)
    (hc : IsAxis (slDilation a ha • ·) c) {z : ℍ} : z ∈ Set.range c ↔ z.re = 0 := by
  rw [range_eq_range_imAxis_of_mapsTo_slDilation ha ha1 hc.1 (mapsTo_of_isAxis hc)]
  exact ⟨fun ⟨t, ht⟩ => by rw [← ht, re_imAxis], fun h => ⟨_, (eq_imAxis_of_re_eq_zero h).symm⟩⟩

/-- The Möbius map of `g` has an axis if and only if `(tr g)² > 4`. -/
theorem exists_isAxis_iff : (∃ c : ℝ → ℍ, IsAxis (g • ·) c) ↔ 4 < (g 0 0 + g 1 1) ^ 2 := by
  refine ⟨fun ⟨c, hc⟩ => four_lt_of_isAxis hc, fun hg => ?_⟩
  obtain ⟨p, a, ha, ha1, rfl⟩ := exists_conj_slDilation g hg
  obtain ⟨c, hc⟩ := exists_isAxis_slDilation ha ha1
  exact ⟨_, isAxis_conj hc p⟩

/-- The distance by which a Möbius map moves a point, through the trace and a real quadratic
function of the plane. -/
theorem cosh_dist_smul_eq (g : SL(2, ℝ)) (z : ℍ) :
    Real.cosh (dist z (g • z)) = (g 0 0 + g 1 1) ^ 2 / 2 - 1 +
      (g 1 0 * (z.re ^ 2 + z.im ^ 2) + (g 1 1 - g 0 0) * z.re - g 0 1) ^ 2 / (2 * z.im ^ 2) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.det_coe
  have hz := z.im_pos
  have h1 : Complex.normSq (fixQuadratic g z) =
      (g 1 0 * (z.re ^ 2 + z.im ^ 2) + (g 1 1 - g 0 0) * z.re - g 0 1) ^ 2 +
        z.im ^ 2 * ((g 0 0 + g 1 1) ^ 2 - 4) := by
    rw [fixQuadratic, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      coe_re, coe_im]
    linear_combination -4 * z.im ^ 2 * hdet
  rw [cosh_dist_smul, h1]
  field_simp
  ring

/-- The zeros of this quadratic function are the points that the Möbius map moves by the least
distance. -/
theorem quadratic_eq_zero_iff (g : SL(2, ℝ)) (z : ℍ) :
    g 1 0 * (z.re ^ 2 + z.im ^ 2) + (g 1 1 - g 0 0) * z.re - g 0 1 = 0 ↔
      Real.cosh (dist z (g • z)) = (g 0 0 + g 1 1) ^ 2 / 2 - 1 := by
  have hz := z.im_pos
  rw [cosh_dist_smul_eq, add_eq_left, div_eq_zero_iff, or_iff_left (by positivity),
    sq_eq_zero_iff]

/-- The trace does not change under conjugation. -/
theorem trace_conj (p g : SL(2, ℝ)) :
    (p * g * p⁻¹) 0 0 + (p * g * p⁻¹) 1 1 = g 0 0 + g 1 1 := by
  have h : ((p * g * p⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (g : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  rwa [Matrix.trace_fin_two, Matrix.trace_fin_two] at h

/-- The points of an axis of `z ↦ (a z + b) / (c z + d)` are those with
`c |z|² + (d - a) Re z = b`. -/
theorem range_eq_of_isAxis (hc : IsAxis (g • ·) c) : Set.range c =
    {z | g 1 0 * (z.re ^ 2 + z.im ^ 2) + (g 1 1 - g 0 0) * z.re - g 0 1 = 0} := by
  obtain ⟨p, a, ha, ha1, rfl⟩ := exists_conj_slDilation g (four_lt_of_isAxis hc)
  have hp : IsAxis (slDilation a ha • ·) fun t => p⁻¹ • c t := by
    have h := isAxis_conj hc p⁻¹
    rwa [show p⁻¹ * (p * slDilation a ha * p⁻¹) * p⁻¹⁻¹ = slDilation a ha by group] at h
  ext z
  have h1 : z ∈ Set.range c ↔ p⁻¹ • z ∈ Set.range fun t => p⁻¹ • c t := by
    simp [Set.mem_range]
  rw [h1, mem_range_iff_of_isAxis_slDilation ha1 hp]
  change _ ↔ _ = _
  rw [quadratic_eq_zero_iff, trace_conj]
  have h3 : dist z ((p * slDilation a ha * p⁻¹) • z) =
      dist (p⁻¹ • z) (slDilation a ha • p⁻¹ • z) := by
    rw [← dist_smul p (p⁻¹ • z), smul_inv_smul, mul_smul, mul_smul]
  have e1 : slDilation a ha 0 0 = a := rfl
  have e2 : slDilation a ha 0 1 = 0 := rfl
  have e3 : slDilation a ha 1 0 = 0 := rfl
  have e4 : slDilation a ha 1 1 = a⁻¹ := rfl
  have h4 : a⁻¹ - a ≠ 0 := by
    intro h
    field_simp at h
    exact ha1 (by linarith)
  rw [h3, ← quadratic_eq_zero_iff, e1, e2, e3, e4, zero_mul, zero_add, sub_zero,
    mul_eq_zero, or_iff_right h4]

/-- The square of an isometry of the upper half-plane is a Möbius map. -/
theorem exists_apply_apply_eq_smul {f : ℍ → ℍ} (hf : Isometry f) :
    ∃ M : SL(2, ℝ), ∀ z, f (f z) = M • z := by
  obtain ⟨M, h | h⟩ := Teichmuller.exists_eq_smul_or_smul_mirror hf
  · exact ⟨M * M, fun z => by rw [h, h, mul_smul]⟩
  · have h1 : ∀ z, f z = ((M : GL (Fin 2) ℝ) * J) • z := by
      intro z
      have h2 : Teichmuller.mirror z = J • z := by
        apply UpperHalfPlane.ext
        rw [coe_J_smul]
        exact Complex.ext rfl (by simp [Teichmuller.mirror])
      rw [h, h2, mul_smul]
      rfl
    refine ⟨⟨((M : GL (Fin 2) ℝ) * J * (M * J)).1, by simp⟩, fun z => ?_⟩
    rw [h1, h1, smul_smul]
    congr 1
    ext i j
    rfl

/-- An isometry of the hyperbolic plane has at most one axis, up to the parameter. -/
theorem range_eq_range_of_isAxis {f : ℍ → ℍ} (hf : Isometry f) (hc : IsAxis f c)
    (hd : IsAxis f d) : Set.range c = Set.range d := by
  obtain ⟨M, hM⟩ := exists_apply_apply_eq_smul hf
  have h : ∀ {c : ℝ → ℍ}, IsAxis f c → IsAxis (M • ·) c := by
    rintro c ⟨hc, ℓ, hℓ, h⟩
    exact ⟨hc, ℓ + ℓ, add_pos hℓ hℓ, fun t => (hM _).symm.trans (by rw [h, h, add_assoc])⟩
  rw [range_eq_of_isAxis (h hc), range_eq_of_isAxis (h hd)]

end Published3.Hyperbolic
