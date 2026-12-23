import Canon.Lemmas.FurtherNotions.WeilPetersson.Potential
import Canon.FurtherNotions.WeilPetersson

/-!
# Harmonic deformations of hyperbolic metrics

The real parts of a potential of a quadratic differential `φ` give a vector field on the upper
half-plane with the Beltrami differential `y² φ̄`.  If `φ` is a bounded quadratic differential of a
hyperbolic surface, then the vector field is an infinitesimal deformation of the metric, which
changes the lengths of the closed geodesics by the real parts of the periods of `φ`.

## Main results

* `FurtherNotions.WeilPetersson.IsPotential.beltrami_harmonicField`: the Beltrami differential.
* `FurtherNotions.WeilPetersson.IsPotential.alongGeodesic_sub`: the first variation of lengths.
-/

open Complex UpperHalfPlane Teichmuller
open scoped MatrixGroups ModularForm ComplexConjugate

namespace FurtherNotions.WeilPetersson

variable {φ : ℍ → ℂ} {P : ℍ → Fin 3 → ℂ} (g : SL(2, ℝ))

/-- The vector field with the potential `P`. -/
noncomputable def harmonicField (P : ℍ → Fin 3 → ℂ) (z : ℍ) : ℂ :=
  -(1 / 2) * quadraticAt (fun k => ((P z k).re : ℂ)) z

/-! ### The Beltrami differential -/

/-- The real derivative of the real part of a holomorphic function with the derivative `a`. -/
noncomputable def reDerivative (a : ℂ) : ℂ →L[ℝ] ℂ :=
  ofRealCLM ∘L reCLM ∘L (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ

/-- Its part that is conjugate linear. -/
theorem reDerivative_one_add (a : ℂ) : reDerivative a 1 + Complex.I * reDerivative a Complex.I =
    conj a := by
  refine Complex.ext ?_ ?_ <;> simp [reDerivative]

/-- The real part of a holomorphic function is differentiable. -/
theorem hasFDerivAt_ofReal_re {f : ℂ → ℂ} {a z : ℂ} (hf : HasDerivAt f a z) :
    HasFDerivAt (fun w => ((f w).re : ℂ)) (reDerivative a) z :=
  (ofRealCLM ∘L reCLM).hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)

/-- **The Beltrami differential** of the vector field of a potential is harmonic. -/
theorem IsPotential.beltrami_harmonicField (hP : IsPotential φ P) (z : ℍ) :
    beltrami (harmonicField P) z = z.im ^ 2 * conj (φ z) := by
  obtain ⟨h0, h1, h2⟩ := hP.hasDerivAt z
  have e : harmonicField P ∘ ofComplex =ᶠ[nhds (z : ℂ)] fun w => -(1 / 2) *
      (((P (ofComplex w) 0).re : ℂ) * w ^ 2 + ((P (ofComplex w) 1).re : ℂ) * w +
        ((P (ofComplex w) 2).re : ℂ)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    rw [Function.comp_apply, harmonicField, quadraticAt, ofComplex_apply_of_im_pos hw]
  have hid : HasFDerivAt (fun w : ℂ => w) (ContinuousLinearMap.id ℝ ℂ) (z : ℂ) := hasFDerivAt_id _
  have h := (((((hasFDerivAt_ofReal_re h0).mul (hid.pow 2)).add
    ((hasFDerivAt_ofReal_re h1).mul hid)).add (hasFDerivAt_ofReal_re h2)).const_mul
      (-(1 / 2) : ℂ)).congr_of_eventuallyEq e
  have k0 := reDerivative_one_add (φ z)
  have k1 := reDerivative_one_add (-2 * z * φ z)
  have k2 := reDerivative_one_add (z ^ 2 * φ z)
  have k3 : (z : ℂ) - conj (z : ℂ) = 2 * z.im * Complex.I := by
    rw [sub_conj]
    push_cast
    rfl
  simp only [map_neg, map_mul, map_pow, map_ofNat] at k1 k2
  rw [beltrami, h.fderiv]
  simp only [ofComplex_apply, smul_apply, add_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    nsmul_eq_mul]
  linear_combination (-(z : ℂ) ^ 2 / 4) * k0 - (z : ℂ) / 4 * k1 - k2 / 4 -
    (((P z 0).re : ℂ) * (2 * z) + (P z 1).re) / 4 * Complex.I_mul_I -
    conj (φ z) / 4 * ((z : ℂ) - conj (z : ℂ) + 2 * z.im * Complex.I) * k3 -
    conj (φ z) * (z.im : ℂ) ^ 2 * Complex.I_mul_I

/-! ### The properties of a deformation -/

/-- The vector field of a potential is continuously differentiable. -/
theorem IsPotential.contDiffOn_harmonicField (hP : IsPotential φ P) :
    ContDiffOn ℝ 1 (harmonicField P ∘ ofComplex) {z | 0 < z.im} := by
  have h : ∀ k, ContDiffOn ℝ 1 (fun w => ((P (ofComplex w) k).re : ℂ)) {z | 0 < z.im} := fun k => by
    refine (ofRealCLM ∘L reCLM).contDiff.comp_contDiffOn (ContDiffOn.restrict_scalars ℝ
      (DifferentiableOn.contDiffOn (fun z hz => ?_) isOpen_upperHalfPlaneSet))
    exact (hasDerivAt_pi.1 (hP ⟨z, hz⟩) k).differentiableAt.differentiableWithinAt
  refine (contDiffOn_const.mul ((((h 0).mul (contDiffOn_id.pow 2)).add
    ((h 1).mul contDiffOn_id)).add (h 2))).congr (f₁ := harmonicField P ∘ ofComplex)
      (f := fun w => -(1 / 2) * (((P (ofComplex w) 0).re : ℂ) * w ^ 2 +
      ((P (ofComplex w) 1).re : ℂ) * w + ((P (ofComplex w) 2).re : ℂ))) fun w hw => ?_
  rw [Function.comp_apply, harmonicField, quadraticAt, ofComplex_apply_of_im_pos hw]

/-- The vector field of a bounded quadratic differential is bounded for the metric of the Riemann
sphere. -/
theorem IsPotential.exists_norm_harmonicField_le (hP : IsPotential φ P) {C : ℝ}
    (hC : ∀ z : ℍ, ‖φ z‖ * z.im ^ 2 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℍ, ‖harmonicField P z‖ ≤ K * (1 + ‖(z : ℂ)‖ ^ 2) := by
  obtain ⟨K, hK, h⟩ := hP.exists_norm_quadraticAt_le hC
  refine ⟨K, hK, fun z => ?_⟩
  have h1 : harmonicField P z =
      -(1 / 4) * (quadraticAt (P z) z + conj (quadraticAt (P z) (conj (z : ℂ)))) := by
    have h2 : ∀ w : ℂ, (w.re : ℂ) = (w + conj w) / 2 := fun w => by
      rw [add_conj]
      push_cast
      ring
    simp only [harmonicField, quadraticAt, h2, map_add, map_mul, map_pow, conj_conj]
    ring
  have h2 := h z z rfl (abs_of_pos z.im_pos)
  have h3 := h z (conj (z : ℂ)) (conj_re _) (by rw [conj_im, abs_neg, coe_im, abs_of_pos z.im_pos])
  have h4 : ‖(-(1 / 4) : ℂ)‖ = 1 / 4 := by norm_num
  have h5 := norm_add_le (quadraticAt (P z) z) (conj (quadraticAt (P z) (conj (z : ℂ))))
  have h6 : 0 ≤ K * (1 + ‖(z : ℂ)‖ ^ 2) := by positivity
  rw [norm_conj] at h5
  rw [h1, norm_mul, h4]
  linarith

/-- The substitution of a real matrix commutes with real parts. -/
theorem re_inCoordinate (c : Fin 3 → ℂ) :
    (fun k => ((inCoordinate g c k).re : ℂ)) = inCoordinate g fun k => ((c k).re : ℂ) := by
  have h : ∀ w : ℂ, (w.re : ℂ) = (w + conj w) / 2 := fun w => by
    rw [add_conj]
    push_cast
    ring
  funext k
  fin_cases k <;> refine (h _).trans ?_ <;> simp [inCoordinate, h, map_ofNat] <;> ring

/-- The vector field of a potential in the coordinate of `g`. -/
theorem harmonicField_slash (P : ℍ → Fin 3 → ℂ) :
    harmonicField P ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ) =
      harmonicField fun z => inCoordinate g (P (g • z)) := by
  funext z
  rw [slash_coe_apply, harmonicField, harmonicField, re_inCoordinate, quadraticAt_inCoordinate,
    neg_neg, zpow_ofNat]
  ring

/-- The vector field of an automorphic form changes under the group by infinitesimal isometries. -/
theorem IsPotential.exists_slash_sub (hP : IsPotential φ P)
    (hg : φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ) = φ) : ∃ a b c : ℝ, ∀ z : ℍ,
      (harmonicField P ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) z - harmonicField P z =
        a * (z : ℂ) ^ 2 + b * z + c := by
  have h1 := hP.slash g
  rw [hg] at h1
  obtain ⟨c, hc⟩ := hP.exists_eq_add h1
  refine ⟨-(c 0).re / 2, -(c 1).re / 2, -(c 2).re / 2, fun z => ?_⟩
  rw [harmonicField_slash, harmonicField, harmonicField]
  simp only [hc, Pi.add_apply, add_re, ofReal_add, quadraticAt]
  push_cast
  ring

/-! ### Lengths -/

/-- The component of the vector field of a potential along a geodesic. -/
theorem alongGeodesic_harmonicField (P : ℍ → Fin 3 → ℂ) (r : {r : ℝ // 0 < r}) :
    alongGeodesic (harmonicField P) g r =
      -(inCoordinate g (P (g • r • UpperHalfPlane.I)) 1).re / 2 := by
  have hr := r.2.ne'
  rw [alongGeodesic, harmonicField_slash, harmonicField, quadraticAt]
  simp [sq]
  field_simp

/-- **The first variation of the length of a geodesic** along the vector field of a potential. -/
theorem IsPotential.alongGeodesic_sub (hP : IsPotential φ P) (L : ℝ) :
    alongGeodesic (harmonicField P) g ⟨Real.exp L, Real.exp_pos L⟩ -
      alongGeodesic (harmonicField P) g ⟨1, one_pos⟩ =
    (∫ s in (0 : ℝ)..L, (φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ))
      ((⟨Real.exp s, Real.exp_pos s⟩ : {r : ℝ // 0 < r}) • UpperHalfPlane.I) *
        (Real.exp s * Complex.I) ^ 2).re := by
  have hP' := hP.slash g
  set ψ := φ ∣[(4 : ℤ)] (g : GL (Fin 2) ℝ)
  let ζ : ℝ → ℍ := fun s => (⟨Real.exp s, Real.exp_pos s⟩ : {r : ℝ // 0 < r}) • UpperHalfPlane.I
  have hζ : ∀ s, (ζ s : ℂ) = Real.exp s * Complex.I := fun s => by simp [ζ]
  have hd : ∀ s, HasDerivAt (fun s => -(inCoordinate g (P (g • ζ s)) 1) / 2)
      (ψ (ζ s) * (Real.exp s * Complex.I) ^ 2) s := fun s => by
    have h1 : HasDerivAt (fun s => (ζ s : ℂ)) (Real.exp s * Complex.I) s := by
      rw [funext hζ]
      exact (Real.hasDerivAt_exp s).ofReal_comp.mul_const Complex.I
    have h2 := ((hP'.hasDerivAt (ζ s)).2.1.comp_of_eq s h1 rfl).neg.div_const 2
    simp only [Function.comp_def, ofComplex_apply] at h2
    refine h2.congr_deriv ?_
    rw [hζ]
    ring
  have hcont : Continuous fun s => ψ (ζ s) * (Real.exp s * Complex.I) ^ 2 := by
    have h1 : Continuous ζ := by
      rw [isEmbedding_coe.continuous_iff, Function.comp_def, funext hζ]
      fun_prop
    exact (hP'.continuous.comp h1).mul (by fun_prop)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hcont.intervalIntegrable 0 L)
  have h1 : (⟨Real.exp 0, Real.exp_pos 0⟩ : {r : ℝ // 0 < r}) = ⟨1, one_pos⟩ :=
    Subtype.ext Real.exp_zero
  have h2 : ∀ a : ℂ, (-a / 2).re = -a.re / 2 := fun a => by simp
  rw [h, sub_re, alongGeodesic_harmonicField, alongGeodesic_harmonicField, ← h1, h2, h2]

end FurtherNotions.WeilPetersson
