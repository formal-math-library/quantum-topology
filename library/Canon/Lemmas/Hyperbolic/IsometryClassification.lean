/-
Every isometry of hyperbolic 3-space is a Möbius transformation or a Möbius transformation
composed with a reflection.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.GlideReflection

/-!
# The isometries of hyperbolic 3-space

The isometry group of the upper half-space model of hyperbolic 3-space consists of the Poincaré
extensions of the Möbius transformations and of their composites with the reflection
`(z, t) ↦ (conj z, t)`.

* `Hyperbolic.UpperHalfSpace.eq_of_dist_eq_of_four`: a point is determined by its distances from
  the four points `(0, 1)`, `(0, 2)`, `(1, 1)` and `(i, 1)`, since the hyperbolic cosine of the
  distance from a fixed point is an affine function of `(|z|² + t², z) / t`.
* `Hyperbolic.UpperHalfSpace.exists_smul_eq_smul_eq`,
  `Hyperbolic.UpperHalfSpace.exists_smul_eq_of_normSq_eq_one`: Möbius transformations move two
  points at the right distance to `(0, 1)` and `(0, 2)`, and rotate about the vertical line
  over `0`.
* `Hyperbolic.exists_moebius_eq_or_eq_mul_reflection`: the classification.
-/

open ComplexConjugate Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The reference point `(0, 1)` of the upper half-space. -/
abbrev refPoint₀ : UpperHalfSpace := mk 0 1 one_pos

/-- The reference point `(0, 2)` of the upper half-space. -/
abbrev refPoint₁ : UpperHalfSpace := mk 0 2 two_pos

/-- The reference point `(1, 1)` of the upper half-space. -/
abbrev refPoint₂ : UpperHalfSpace := mk 1 1 one_pos

/-- The reference point `(i, 1)` of the upper half-space. -/
abbrev refPoint₃ : UpperHalfSpace := mk Complex.I 1 one_pos

namespace UpperHalfSpace

/-- Two points at the same distance from a third one: the equation of the distances, cleared of
denominators. -/
theorem mul_normSq_eq_of_dist_eq {p p' q : UpperHalfSpace} (h : dist p' q = dist p q) :
    p.t * (Complex.normSq (p'.z - q.z) + (p'.t - q.t) ^ 2) =
      p'.t * (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
  have hp := p.t_pos
  have hp' := p'.t_pos
  have hq := q.t_pos
  have h1 := congrArg Real.cosh h
  rw [cosh_dist, cosh_dist] at h1
  have h2 : (Complex.normSq (p'.z - q.z) + (p'.t - q.t) ^ 2) / (2 * p'.t * q.t) =
      (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * p.t * q.t) := by linarith
  rw [div_eq_div_iff (by positivity) (by positivity)] at h2
  have h3 : q.t * (p.t * (Complex.normSq (p'.z - q.z) + (p'.t - q.t) ^ 2) -
      p'.t * (Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2)) = 0 := by
    linear_combination h2 / 2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 hq.ne'
  · linarith

/-- A point of hyperbolic 3-space is determined by its distances from the four points `(0, 1)`,
`(0, 2)`, `(1, 1)` and `(i, 1)`. -/
theorem eq_of_dist_eq_of_four {p p' : UpperHalfSpace} (h0 : dist p' refPoint₀ = dist p refPoint₀)
    (h1 : dist p' refPoint₁ = dist p refPoint₁) (h2 : dist p' refPoint₂ = dist p refPoint₂)
    (h3 : dist p' refPoint₃ = dist p refPoint₃) : p' = p := by
  have e0 := mul_normSq_eq_of_dist_eq h0
  have e1 := mul_normSq_eq_of_dist_eq h1
  have e2 := mul_normSq_eq_of_dist_eq h2
  have e3 := mul_normSq_eq_of_dist_eq h3
  simp only [mk_z, mk_t, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, sub_zero] at e0 e1 e2 e3
  have hp := p.t_pos
  have ht : p'.t = p.t := by linear_combination (e0 - e1) / 3
  rw [ht] at e0 e2 e3
  have e0' := mul_left_cancel₀ hp.ne' e0
  have e2' := mul_left_cancel₀ hp.ne' e2
  have e3' := mul_left_cancel₀ hp.ne' e3
  refine UpperHalfSpace.ext (Complex.ext ?_ ?_) ht
  · linear_combination (e0' - e2') / 2
  · linear_combination (e0' - e3') / 2

/-- A point at the distances from `(0, 1)` and from `(0, 2)` of a point of the unit circle at
height one lies on the unit circle at height one. -/
theorem normSq_eq_one_and_t_eq_one_of_dist_eq {p b : UpperHalfSpace}
    (hb : Complex.normSq b.z = 1) (hbt : b.t = 1) (h0 : dist p refPoint₀ = dist b refPoint₀)
    (h1 : dist p refPoint₁ = dist b refPoint₁) : Complex.normSq p.z = 1 ∧ p.t = 1 := by
  have e0 := mul_normSq_eq_of_dist_eq h0
  have e1 := mul_normSq_eq_of_dist_eq h1
  simp only [mk_z, mk_t, sub_zero, hb, hbt, one_mul] at e0 e1
  have ht : p.t = 1 := by linear_combination (e0 - e1) / 3
  refine ⟨?_, ht⟩
  rw [ht] at e0
  linear_combination e0

/-- Two points at the distance of `(0, 1)` and `(0, 2)` are mapped to these two points by a
Möbius transformation. -/
theorem exists_smul_eq_smul_eq {P₀ P₁ : UpperHalfSpace}
    (h : dist P₀ P₁ = dist refPoint₀ refPoint₁) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, A • P₀ = refPoint₀ ∧ A • P₁ = refPoint₁ := by
  obtain ⟨g, ⟨a₀, ha₀, hP₀⟩, ⟨a₁, ha₁, hP₁⟩⟩ := Geodesic.exists_image_axis_mem_mem P₀ P₁
  replace ha₀ : a₀.z = 0 := ha₀
  replace ha₁ : a₁.z = 0 := ha₁
  replace hP₀ : g • a₀ = P₀ := hP₀
  replace hP₁ : g • a₁ = P₁ := hP₁
  have hs := a₀.t_pos
  have hs₁ := a₁.t_pos
  have hr := div_pos hs₁ hs
  set D : SpecialLinearGroup (Fin 2) ℂ := affineMatrix ((-Real.log a₀.t : ℝ) : ℂ) 0 with hD
  have hexp : Real.exp (((-Real.log a₀.t : ℝ) : ℂ)).re = a₀.t⁻¹ := by
    rw [Complex.ofReal_re, Real.exp_neg, Real.exp_log hs]
  have hD₀ : D • a₀ = refPoint₀ := by
    refine UpperHalfSpace.ext ?_ ?_
    · rw [hD, affineMatrix_smul_z, ha₀, mul_zero, add_zero, mk_z]
    · rw [hD, affineMatrix_smul_t, hexp, mk_t, inv_mul_cancel₀ hs.ne']
  have hD₁ : D • a₁ = mk 0 (a₁.t / a₀.t) hr := by
    refine UpperHalfSpace.ext ?_ ?_
    · rw [hD, affineMatrix_smul_z, ha₁, mul_zero, add_zero, mk_z]
    · rw [hD, affineMatrix_smul_t, hexp, mk_t, div_eq_inv_mul]
  have hd : dist (mk 0 (a₁.t / a₀.t) hr) refPoint₀ = dist refPoint₁ refPoint₀ := by
    calc dist (mk 0 (a₁.t / a₀.t) hr) refPoint₀ = dist (D • a₁) (D • a₀) := by rw [hD₀, hD₁]
      _ = dist (g • a₁) (g • a₀) := by rw [dist_smul, dist_smul]
      _ = dist refPoint₁ refPoint₀ := by rw [hP₀, hP₁, dist_comm, h, dist_comm]
  have e := mul_normSq_eq_of_dist_eq hd
  simp only [mk_z, mk_t, sub_self, map_zero, zero_add] at e
  have hr2 : (a₁.t / a₀.t - 2) * (2 * (a₁.t / a₀.t) - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 hr2 with h2 | h2
  · refine ⟨D * g⁻¹, ?_, ?_⟩
    · rw [← hP₀, mul_smul, inv_smul_smul, hD₀]
    · rw [← hP₁, mul_smul, inv_smul_smul, hD₁]
      exact UpperHalfSpace.ext rfl (by simp only [mk_t]; linarith)
  · have hinv : ∀ (t : ℝ) (ht : 0 < t), inversionMatrix • mk 0 t ht = mk 0 t⁻¹ (inv_pos.2 ht) := by
      intro t ht
      refine UpperHalfSpace.ext ?_ ?_
      · rw [inversionMatrix_smul_z]
        simp
      · rw [inversionMatrix_smul_t]
        simp only [mk_z, mk_t, map_zero, zero_add]
        field_simp
    refine ⟨inversionMatrix * (D * g⁻¹), ?_, ?_⟩
    · rw [← hP₀, mul_smul, mul_smul, inv_smul_smul, hD₀, hinv]
      exact UpperHalfSpace.ext rfl (by simp)
    · rw [← hP₁, mul_smul, mul_smul, inv_smul_smul, hD₁, hinv]
      refine UpperHalfSpace.ext rfl ?_
      have h3 : a₁.t / a₀.t = 1 / 2 := by linarith
      simp only [mk_t, h3]
      norm_num

/-- A point of the unit circle at height one is rotated to `(1, 1)` by a Möbius transformation
that fixes the vertical line over `0` pointwise. -/
theorem exists_smul_eq_of_normSq_eq_one {P : UpperHalfSpace} (hz : Complex.normSq P.z = 1)
    (ht : P.t = 1) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ,
      A • refPoint₀ = refPoint₀ ∧ A • refPoint₁ = refPoint₁ ∧ A • P = refPoint₂ := by
  have hz0 : conj P.z ≠ 0 := by
    rw [Ne, map_eq_zero]
    rintro h0
    rw [h0, map_zero] at hz
    exact zero_ne_one hz
  have hnorm : ‖conj P.z‖ = 1 := by
    rw [Complex.norm_conj]
    have h1 : ‖P.z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hz]
    nlinarith [norm_nonneg P.z]
  have hexp : Real.exp (Complex.log (conj P.z)).re = 1 := by
    rw [Complex.log_re, hnorm, Real.log_one, Real.exp_zero]
  refine ⟨affineMatrix (Complex.log (conj P.z)) 0, ?_, ?_, ?_⟩
  · refine UpperHalfSpace.ext ?_ ?_
    · rw [affineMatrix_smul_z, mk_z, mul_zero, add_zero]
    · rw [affineMatrix_smul_t, hexp, one_mul]
  · refine UpperHalfSpace.ext ?_ ?_
    · rw [affineMatrix_smul_z, mk_z, mul_zero, add_zero]
    · rw [affineMatrix_smul_t, hexp, one_mul]
  · refine UpperHalfSpace.ext ?_ ?_
    · rw [affineMatrix_smul_z, Complex.exp_log hz0, add_zero, mk_z, mul_comm, Complex.mul_conj, hz,
        Complex.ofReal_one]
    · rw [affineMatrix_smul_t, hexp, one_mul, ht, mk_t]

end UpperHalfSpace

/-- The reflection `(z, t) ↦ (conj z, t)` is an involution. -/
theorem reflection_mul_reflection : reflection * reflection = 1 :=
  IsometryEquiv.ext fun p => UpperHalfSpace.ext (Complex.conj_conj p.z) rfl

/-- Every isometry of hyperbolic 3-space is the Poincaré extension of a Möbius transformation, or
such an extension composed with the reflection `(z, t) ↦ (conj z, t)`: the isometry group of
`H³` is generated by `PSL(2, ℂ)` and one reflection. -/
theorem exists_moebius_eq_or_eq_mul_reflection (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ A : SpecialLinearGroup (Fin 2) ℂ, f = moebius A ∨ f = moebius A * reflection := by
  obtain ⟨A₁, h₁0, h₁1⟩ :=
    exists_smul_eq_smul_eq (P₀ := f refPoint₀) (P₁ := f refPoint₁) (f.dist_eq _ _)
  have hg₁0 : (moebius A₁ * f) refPoint₀ = refPoint₀ := h₁0
  have hg₁1 : (moebius A₁ * f) refPoint₁ = refPoint₁ := h₁1
  obtain ⟨hz, ht⟩ := normSq_eq_one_and_t_eq_one_of_dist_eq (p := (moebius A₁ * f) refPoint₂)
    (b := refPoint₂) (by simp) rfl
    (by have h := (moebius A₁ * f).dist_eq refPoint₂ refPoint₀; rwa [hg₁0] at h)
    (by have h := (moebius A₁ * f).dist_eq refPoint₂ refPoint₁; rwa [hg₁1] at h)
  obtain ⟨A₂, h₂0, h₂1, h₂2⟩ := exists_smul_eq_of_normSq_eq_one hz ht
  have hmul : ∀ p, (moebius (A₂ * A₁) * f) p = A₂ • (moebius A₁ * f) p := fun p => by
    rw [map_mul, mul_assoc]
    rfl
  set g := moebius (A₂ * A₁) * f with hg
  have hg0 : g refPoint₀ = refPoint₀ := by rw [hmul, hg₁0, h₂0]
  have hg1 : g refPoint₁ = refPoint₁ := by rw [hmul, hg₁1, h₂1]
  have hg2 : g refPoint₂ = refPoint₂ := by rw [hmul, h₂2]
  have hfix : ∀ k : UpperHalfSpace ≃ᵢ UpperHalfSpace, k refPoint₀ = refPoint₀ →
      k refPoint₁ = refPoint₁ → k refPoint₂ = refPoint₂ → k refPoint₃ = refPoint₃ → k = 1 :=
    fun k h0 h1 h2 h3 => IsometryEquiv.ext fun p => eq_of_dist_eq_of_four
      (by have h := k.dist_eq p refPoint₀; rwa [h0] at h)
      (by have h := k.dist_eq p refPoint₁; rwa [h1] at h)
      (by have h := k.dist_eq p refPoint₂; rwa [h2] at h)
      (by have h := k.dist_eq p refPoint₃; rwa [h3] at h)
  obtain ⟨hz3, ht3⟩ := normSq_eq_one_and_t_eq_one_of_dist_eq (p := g refPoint₃) (b := refPoint₃)
    (by simp) rfl (by have h := g.dist_eq refPoint₃ refPoint₀; rwa [hg0] at h)
    (by have h := g.dist_eq refPoint₃ refPoint₁; rwa [hg1] at h)
  have e := mul_normSq_eq_of_dist_eq (p := refPoint₃) (p' := g refPoint₃) (q := refPoint₂)
    (by have h := g.dist_eq refPoint₃ refPoint₂; rwa [hg2] at h)
  rw [ht3] at e
  simp only [mk_z, mk_t, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, sub_zero, one_mul, sub_self] at e hz3
  have hre : (g refPoint₃).z.re = 0 := by linear_combination (hz3 - e) / 2
  rw [hre] at hz3
  have him : ((g refPoint₃).z.im - 1) * ((g refPoint₃).z.im + 1) = 0 := by linear_combination hz3
  rcases mul_eq_zero.1 him with h | h
  · have hg3 : g refPoint₃ = refPoint₃ :=
      UpperHalfSpace.ext (Complex.ext (by simp [hre]) (by simp; linarith)) ht3
    have h1 := hfix g hg0 hg1 hg2 hg3
    refine ⟨(A₂ * A₁)⁻¹, Or.inl ?_⟩
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_right h1
  · have hrefl : ∀ (x : ℝ) (t : ℝ) (ht : 0 < t), reflection (mk x t ht) = mk x t ht := fun x t ht =>
      UpperHalfSpace.ext (Complex.conj_ofReal x) rfl
    have h0 : (reflection * g) refPoint₀ = refPoint₀ := by
      rw [IsometryEquiv.mul_apply, hg0]
      exact_mod_cast hrefl 0 1 one_pos
    have h1 : (reflection * g) refPoint₁ = refPoint₁ := by
      rw [IsometryEquiv.mul_apply, hg1]
      exact_mod_cast hrefl 0 2 two_pos
    have h2 : (reflection * g) refPoint₂ = refPoint₂ := by
      rw [IsometryEquiv.mul_apply, hg2]
      exact_mod_cast hrefl 1 1 one_pos
    have h3 : (reflection * g) refPoint₃ = refPoint₃ := by
      rw [IsometryEquiv.mul_apply]
      refine UpperHalfSpace.ext (Complex.ext ?_ ?_) ht3
      · rw [reflection_apply_z, Complex.conj_re, hre]
        simp
      · rw [reflection_apply_z, Complex.conj_im]
        simp
        linarith
    have h4 := hfix _ h0 h1 h2 h3
    refine ⟨(A₂ * A₁)⁻¹, Or.inr ?_⟩
    rw [map_inv, eq_inv_mul_iff_mul_eq, ← hg]
    calc g = reflection * (reflection * g) := by
          rw [← mul_assoc, reflection_mul_reflection, one_mul]
      _ = reflection := by rw [h4, mul_one]

end Hyperbolic
