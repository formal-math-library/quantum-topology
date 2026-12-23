/-
Transverse circles on a Riemann surface, by their velocities.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Manifold.Intersection
import Canon.Surface.Torus

/-!
# Transverse circles on a Riemann surface

* `Published2.Heegaard.mfderiv_circleTangent`: the velocity is the image of the unit tangent
  vector of the circle.
* `Published2.Heegaard.transverse_iff_velocity`: two circles are transverse if and only if their
  velocities are linearly independent at every common point.
-/

open scoped Manifold ContDiff ComplexConjugate

namespace Published2.Heegaard

open HeegaardFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The velocity of a smooth circle is the image of the unit tangent vector. -/
theorem mfderiv_circleTangent {c : Circle → X} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (s : Circle) :
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c s (Surface.circleTangent s) = velocity c s := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun θ : ℝ => s * Circle.exp θ) :=
    contMDiff_const.mul contMDiff_circleExp
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 :=
    (hc.comp h1).mdifferentiable (by simp) 0
  have h3 : velocity c s =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 (1 : ℝ) := by
    rw [h2.mfderiv]
    simp [velocity, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (I'' := 𝓘(ℝ, ℂ)) (g := c)
    (f := fun θ : ℝ => s * Circle.exp θ) 0 (hc.mdifferentiable (by simp) _)
    (h1.mdifferentiable (by simp) 0)
  rw [Circle.exp_zero, mul_one] at h4
  exact (congrArg (fun L => L (1 : ℝ)) h4).symm.trans h3.symm

/-- Every tangent vector of the circle is a multiple of the unit tangent vector. -/
theorem exists_eq_smul_circleTangent (s : Circle) (u : EuclideanSpace ℝ (Fin 1)) :
    ∃ a : ℝ, u = a • (show EuclideanSpace ℝ (Fin 1) from Surface.circleTangent s) := by
  have h := finrank_eq_one_iff_of_nonzero' (K := ℝ)
    (show EuclideanSpace ℝ (Fin 1) from Surface.circleTangent s) (Surface.circleTangent_ne_zero s)
  obtain ⟨a, ha⟩ := h.1 (by simp) u
  exact ⟨a, ha.symm⟩

/-- The sums of tangent vectors of two circles are the combinations of the velocities. -/
theorem sumDeriv_smul_circleTangent {c c' : Circle → X} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hc' : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c') (s t : Circle) (a b : ℝ) :
    Manifold.sumDeriv (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) c c' s t
      (a • (show EuclideanSpace ℝ (Fin 1) from Surface.circleTangent s),
        b • (show EuclideanSpace ℝ (Fin 1) from Surface.circleTangent t)) =
      a • velocity c s + b • velocity c' t := by
  have hu : (show EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c s)
      (a • (show EuclideanSpace ℝ (Fin 1) from Surface.circleTangent s)) = a • velocity c s :=
    (map_smul _ a _).trans (congrArg (a • ·) (mfderiv_circleTangent hc s))
  have hv : (show EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c' t)
      (b • (show EuclideanSpace ℝ (Fin 1) from Surface.circleTangent t)) = b • velocity c' t :=
    (map_smul _ b _).trans (congrArg (b • ·) (mfderiv_circleTangent hc' t))
  exact congrArg₂ (· + ·) hu hv

/-- **Two smooth circles on a Riemann surface are transverse** if and only if their velocities are
linearly independent over the reals at every common point. -/
theorem transverse_iff_velocity {c c' : Circle → X} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hc' : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c') :
    Manifold.Transverse (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) c c' ↔
      ∀ s t, c s = c' t → (conj (velocity c s) * velocity c' t).im ≠ 0 := by
  refine forall₂_congr fun s t => imp_congr_right fun _ => ?_
  have key : Function.Surjective (Manifold.sumDeriv (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) c c' s t) ↔
      ∀ z : ℂ, ∃ a b : ℝ, a • velocity c s + b • velocity c' t = z := by
    refine forall_congr' fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, rfl⟩
      obtain ⟨a, rfl⟩ := exists_eq_smul_circleTangent s u
      obtain ⟨b, rfl⟩ := exists_eq_smul_circleTangent t v
      exact ⟨a, b, (sumDeriv_smul_circleTangent hc hc' s t a b).symm⟩
    · rintro ⟨a, b, h⟩
      exact ⟨_, (sumDeriv_smul_circleTangent hc hc' s t a b).trans h⟩
  rw [key]
  generalize velocity c s = p
  generalize velocity c' t = q
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  constructor
  · intro h h0
    obtain ⟨a, b, h1⟩ := h 1
    obtain ⟨a', b', h2⟩ := h Complex.I
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.im h1
    have e3 := congrArg Complex.re h2
    have e4 := congrArg Complex.im h2
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      at e1 e2 e3 e4
    have : (a * b' - b * a') * (p.re * q.im + -p.im * q.re) = 1 := by
      rw [show (a * b' - b * a') * (p.re * q.im + -p.im * q.re) =
        (a * p.re + b * q.re) * (a' * p.im + b' * q.im) -
          (a * p.im + b * q.im) * (a' * p.re + b' * q.re) by ring, e1, e2, e3, e4]
      ring
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  · intro hd w
    obtain ⟨d, hpq⟩ : ∃ d, p.re * q.im + -p.im * q.re = d := ⟨_, rfl⟩
    rw [hpq] at hd
    refine ⟨(w.re * q.im - w.im * q.re) / d, (p.re * w.im - p.im * w.re) / d,
      Complex.ext ?_ ?_⟩ <;>
    · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul]
      field_simp
      rw [← hpq]
      ring

end Published2.Heegaard
