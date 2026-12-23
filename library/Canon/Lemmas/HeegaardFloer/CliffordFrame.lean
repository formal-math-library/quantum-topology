/-
Crossings of curves on the Clifford torus, read on the torus of two angles.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.HeegaardFloer.CliffordSurface
import Canon.Lemmas.Manifold3.CrossingFrame

/-!
# Crossings on the Clifford torus and the complex coordinate of the torus of two angles

The torus of two angles is embedded onto the Clifford torus of the unit sphere of `ℝ⁴`, the
Heegaard surface of the splitting into the solid tori `x₀² + x₁² ≤ x₂² + x₃²` and
`x₂² + x₃² ≤ x₀² + x₁²`, by `(u, v) ↦ (u, v) / √2`, or, after a quarter turn of the torus, by
`(u, v) ↦ (v, u⁻¹) / √2`.  Whenever the images of two closed curves of the torus cross with sign
`ε` in the sphere, and the curves have non-zero velocities `v` and `v'` there in the complex
coordinate of the torus, `ε Im (conj v * v') > 0`: the orientation of the torus as a complex
curve is that of the Clifford torus as the boundary of the first solid torus.

## Main results

* `HeegaardFloer.AngleTorus.hasDerivAt_coords`: the derivatives of the four real coordinates of
  a closed curve of the torus of two angles.
* `HeegaardFloer.pos_of_isHeegaardCrossing_clifford`,
  `HeegaardFloer.pos_of_isHeegaardCrossing_clifford_turn`: the sign of the frame of the
  velocities of two curves of the torus whose images cross on the Clifford torus.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric

namespace HeegaardFloer

namespace AngleTorus

/-- The derivatives of the four real coordinates of a continuous closed curve of the torus of
two angles at a parameter where its velocity `v`, in the complex coordinate of the torus, is not
zero: with the two angles `u` and `v` of the point, they are `-Im u Re v`, `Re u Re v`,
`-Im v Im v` and `Re v Im v`. -/
theorem hasDerivAt_coords {c : Circle → AngleTorus} (hc : Continuous c) {s : Circle}
    (hv : deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 ≠ 0) :
    HasDerivAt (fun θ : ℝ => ((c (s * Circle.exp θ)).1 : ℂ).re)
      (-((c s).1 : ℂ).im * (deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0).re)
      0 ∧
    HasDerivAt (fun θ : ℝ => ((c (s * Circle.exp θ)).1 : ℂ).im)
      (((c s).1 : ℂ).re * (deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0).re)
      0 ∧
    HasDerivAt (fun θ : ℝ => ((c (s * Circle.exp θ)).2 : ℂ).re)
      (-((c s).2 : ℂ).im * (deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0).im)
      0 ∧
    HasDerivAt (fun θ : ℝ => ((c (s * Circle.exp θ)).2 : ℂ).im)
      (((c s).2 : ℂ).re * (deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0).im)
      0 := by
  set Z : ℝ → ℂ := fun θ => chartAt ℂ (c s) (c (s * Circle.exp θ)) with hZdef
  have hZ : HasDerivAt Z (deriv Z 0) 0 := (differentiableAt_of_deriv_ne_zero hv).hasDerivAt
  have hZ0 : Z 0 = 0 := by
    change chart (c s) (c (s * Circle.exp 0)) = 0
    rw [Circle.exp_zero, mul_one, chart_apply, angleChart_apply, angleChart_apply, div_self',
      Circle.coe_one, Complex.arg_one]
    simp
  have hev := Manifold3.eventually_eq_chartAt_symm (H := ℂ) hc s
  have hre : HasDerivAt (fun θ => (Z θ).re) (deriv Z 0).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hZ
  have him : HasDerivAt (fun θ => (Z θ).im) (deriv Z 0).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hZ
  -- the derivative of `u₀ exp (i X)` for a real function `X` with `X 0 = 0`
  have key : ∀ (u₀ : Circle) (X : ℝ → ℝ) (x : ℝ), HasDerivAt X x 0 → X 0 = 0 →
      HasDerivAt (fun θ : ℝ => ((u₀ * Circle.exp (X θ) : Circle) : ℂ))
        ((u₀ : ℂ) * ((x : ℂ) * Complex.I)) 0 := by
    intro u₀ X x hX hX0
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp (((X θ : ℝ) : ℂ) * Complex.I))
        (Complex.exp (((X 0 : ℝ) : ℂ) * Complex.I) * ((x : ℂ) * Complex.I)) 0 :=
      (hX.ofReal_comp.mul_const Complex.I).cexp
    have h2 := h1.const_mul (u₀ : ℂ)
    rw [hX0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h2
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun θ => ?_)
    simp only [Circle.coe_mul, Circle.coe_exp]
  have h1 : HasDerivAt (fun θ : ℝ => ((c (s * Circle.exp θ)).1 : ℂ))
      (((c s).1 : ℂ) * (((deriv Z 0).re : ℂ) * Complex.I)) 0 := by
    refine (key (c s).1 (fun θ => (Z θ).re) _ hre (by simp [hZ0])).congr_of_eventuallyEq ?_
    filter_upwards [hev] with θ hθ
    exact congrArg (fun p : AngleTorus => ((p.1 : Circle) : ℂ)) hθ
  have h2 : HasDerivAt (fun θ : ℝ => ((c (s * Circle.exp θ)).2 : ℂ))
      (((c s).2 : ℂ) * (((deriv Z 0).im : ℂ) * Complex.I)) 0 := by
    refine (key (c s).2 (fun θ => (Z θ).im) _ him (by simp [hZ0])).congr_of_eventuallyEq ?_
    filter_upwards [hev] with θ hθ
    exact congrArg (fun p : AngleTorus => ((p.2 : Circle) : ℂ)) hθ
  refine ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv ?_,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h1).congr_deriv ?_,
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h2).congr_deriv ?_,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h2).congr_deriv ?_⟩ <;> simp

end AngleTorus

/-- **Crossings on the Clifford torus, standard embedding.** Let the torus of two angles be
embedded in the unit sphere of `ℝ⁴` by `(u, v) ↦ (u, v) / √2`.  If the images of two closed
curves `c` and `c'` of the torus cross with sign `ε` for the splitting of the sphere into the
solid tori `x₀² + x₁² ≤ x₂² + x₃²` and `x₂² + x₃² ≤ x₀² + x₁²`, and the curves have non-zero
velocities `v` and `v'` there, in the complex coordinate of the torus, then
`ε Im (conj v * v') > 0`. -/
theorem pos_of_isHeegaardCrossing_clifford
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2])
    {c c' : Circle → AngleTorus} {s t : Circle} {ε : ℤˣ}
    (hv : deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 ≠ 0)
    (hv' : deriv (fun θ : ℝ => chartAt ℂ (c' t) (c' (t * Circle.exp θ))) 0 ≠ 0)
    (h : Manifold3.IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (ι ∘ c) (ι ∘ c') s t ε) :
    0 < ((ε : ℤ) : ℝ) *
      ((starRingEnd ℂ) (deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0) *
        deriv (fun θ : ℝ => chartAt ℂ (c' t) (c' (t * Circle.exp θ))) 0).im := by
  have hemb := (isEmbedding_and_range_of_coe_eq hι).1
  have hc : Continuous c := hemb.continuous_iff.2 h.2.1.continuous
  have hc' : Continuous c' := hemb.continuous_iff.2 h.2.2.1.continuous
  have hst : c' t = c s := (hemb.injective h.eq).symm
  obtain ⟨d0, d1, d2, d3⟩ := AngleTorus.hasDerivAt_coords hc hv
  obtain ⟨d0', d1', d2', d3'⟩ := AngleTorus.hasDerivAt_coords hc' hv'
  set w := deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 with hw
  set w' := deriv (fun θ : ℝ => chartAt ℂ (c' t) (c' (t * Circle.exp θ))) 0 with hw'
  rw [hst] at d0' d1' d2' d3'
  have hr : (0 : ℝ) < (√2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  have hAB := Circle.normSq_coe (c s).1
  have hCD := Circle.normSq_coe (c s).2
  rw [Complex.normSq_apply, ← sq, ← sq] at hAB hCD
  have hfun : ∀ p : AngleTorus, (ι p : EuclideanSpace ℝ (Fin 4)) =
      !₂[(√2)⁻¹ * (p.1 : ℂ).re, (√2)⁻¹ * (p.1 : ℂ).im, (√2)⁻¹ * (p.2 : ℂ).re,
        (√2)⁻¹ * (p.2 : ℂ).im] := fun p => by
    change (ι (AngleTorus.mk p.1 p.2) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hι]
    simp only [div_eq_inv_mul]
  have hg : HasDerivAt (fun θ : ℝ => ((ι ∘ c) (s * Circle.exp θ) : EuclideanSpace ℝ (Fin 4)))
      !₂[(√2)⁻¹ * (-((c s).1 : ℂ).im * w.re), (√2)⁻¹ * (((c s).1 : ℂ).re * w.re),
        (√2)⁻¹ * (-((c s).2 : ℂ).im * w.im), (√2)⁻¹ * (((c s).2 : ℂ).re * w.im)] 0 := by
    refine Manifold3.hasDerivAt_euclidean_of_forall fun i => ?_
    simp only [Function.comp_apply, hfun]
    fin_cases i
    · exact d0.const_mul _
    · exact d1.const_mul _
    · exact d2.const_mul _
    · exact d3.const_mul _
  have hg' : HasDerivAt
      (fun θ : ℝ => ((ι ∘ c') (t * Circle.exp θ) : EuclideanSpace ℝ (Fin 4)))
      !₂[(√2)⁻¹ * (-((c s).1 : ℂ).im * w'.re), (√2)⁻¹ * (((c s).1 : ℂ).re * w'.re),
        (√2)⁻¹ * (-((c s).2 : ℂ).im * w'.im), (√2)⁻¹ * (((c s).2 : ℂ).re * w'.im)] 0 := by
    refine Manifold3.hasDerivAt_euclidean_of_forall fun i => ?_
    simp only [Function.comp_apply, hfun]
    fin_cases i
    · exact d0'.const_mul _
    · exact d1'.const_mul _
    · exact d2'.const_mul _
    · exact d3'.const_mul _
  rw [Manifold3.im_conj_mul]
  exact h.pos_of_clifford (fun p hp => hp) (fun p hp => hp) hr hAB hCD (hfun (c s)) hg hg'
    (Manifold3.re_ne_zero_or_im_ne_zero hv) (Manifold3.re_ne_zero_or_im_ne_zero hv')

/-- **Crossings on the Clifford torus, after a quarter turn.** Let the torus of two angles be
embedded in the unit sphere of `ℝ⁴` by `(u, v) ↦ (v, u⁻¹) / √2`, the standard embedding after a
quarter turn of the torus.  If the images of two closed curves `c` and `c'` of the torus cross
with sign `ε` for the splitting of the sphere into the solid tori `x₀² + x₁² ≤ x₂² + x₃²` and
`x₂² + x₃² ≤ x₀² + x₁²`, and the curves have non-zero velocities `v` and `v'` there, in the
complex coordinate of the torus, then `ε Im (conj v * v') > 0`. -/
theorem pos_of_isHeegaardCrossing_clifford_turn
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(v : ℂ).re / √2, (v : ℂ).im / √2, (u : ℂ).re / √2, -(u : ℂ).im / √2])
    {c c' : Circle → AngleTorus} {s t : Circle} {ε : ℤˣ}
    (hv : deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 ≠ 0)
    (hv' : deriv (fun θ : ℝ => chartAt ℂ (c' t) (c' (t * Circle.exp θ))) 0 ≠ 0)
    (h : Manifold3.IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      (ι ∘ c) (ι ∘ c') s t ε) :
    0 < ((ε : ℤ) : ℝ) *
      ((starRingEnd ℂ) (deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0) *
        deriv (fun θ : ℝ => chartAt ℂ (c' t) (c' (t * Circle.exp θ))) 0).im := by
  have hemb := (isEmbedding_and_range_of_coe_eq_turn hι).1
  have hc : Continuous c := hemb.continuous_iff.2 h.2.1.continuous
  have hc' : Continuous c' := hemb.continuous_iff.2 h.2.2.1.continuous
  have hst : c' t = c s := (hemb.injective h.eq).symm
  obtain ⟨d0, d1, d2, d3⟩ := AngleTorus.hasDerivAt_coords hc hv
  obtain ⟨d0', d1', d2', d3'⟩ := AngleTorus.hasDerivAt_coords hc' hv'
  set w := deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 with hw
  set w' := deriv (fun θ : ℝ => chartAt ℂ (c' t) (c' (t * Circle.exp θ))) 0 with hw'
  rw [hst] at d0' d1' d2' d3'
  have hr : (0 : ℝ) < (√2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 two_pos)
  have hAB := Circle.normSq_coe (c s).2
  have hCD := Circle.normSq_coe (c s).1
  rw [Complex.normSq_apply, ← sq, ← sq] at hAB hCD
  rw [← neg_sq ((c s).1 : ℂ).im] at hCD
  have hfun : ∀ p : AngleTorus, (ι p : EuclideanSpace ℝ (Fin 4)) =
      !₂[(√2)⁻¹ * (p.2 : ℂ).re, (√2)⁻¹ * (p.2 : ℂ).im, (√2)⁻¹ * (p.1 : ℂ).re,
        (√2)⁻¹ * -(p.1 : ℂ).im] := fun p => by
    change (ι (AngleTorus.mk p.1 p.2) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hι]
    simp only [div_eq_inv_mul]
  have hg : HasDerivAt (fun θ : ℝ => ((ι ∘ c) (s * Circle.exp θ) : EuclideanSpace ℝ (Fin 4)))
      !₂[(√2)⁻¹ * (-((c s).2 : ℂ).im * w.im), (√2)⁻¹ * (((c s).2 : ℂ).re * w.im),
        (√2)⁻¹ * (-(-((c s).1 : ℂ).im) * -w.re), (√2)⁻¹ * (((c s).1 : ℂ).re * -w.re)] 0 := by
    refine Manifold3.hasDerivAt_euclidean_of_forall fun i => ?_
    simp only [Function.comp_apply, hfun]
    fin_cases i
    · exact d2.const_mul _
    · exact d3.const_mul _
    · exact (d0.const_mul _).congr_deriv (by ring :
        (√2)⁻¹ * (-((c s).1 : ℂ).im * w.re) = (√2)⁻¹ * (-(-((c s).1 : ℂ).im) * -w.re))
    · exact (d1.neg.const_mul _).congr_deriv (by ring :
        (√2)⁻¹ * -(((c s).1 : ℂ).re * w.re) = (√2)⁻¹ * (((c s).1 : ℂ).re * -w.re))
  have hg' : HasDerivAt
      (fun θ : ℝ => ((ι ∘ c') (t * Circle.exp θ) : EuclideanSpace ℝ (Fin 4)))
      !₂[(√2)⁻¹ * (-((c s).2 : ℂ).im * w'.im), (√2)⁻¹ * (((c s).2 : ℂ).re * w'.im),
        (√2)⁻¹ * (-(-((c s).1 : ℂ).im) * -w'.re), (√2)⁻¹ * (((c s).1 : ℂ).re * -w'.re)] 0 := by
    refine Manifold3.hasDerivAt_euclidean_of_forall fun i => ?_
    simp only [Function.comp_apply, hfun]
    fin_cases i
    · exact d2'.const_mul _
    · exact d3'.const_mul _
    · exact (d0'.const_mul _).congr_deriv (by ring :
        (√2)⁻¹ * (-((c s).1 : ℂ).im * w'.re) = (√2)⁻¹ * (-(-((c s).1 : ℂ).im) * -w'.re))
    · exact (d1'.neg.const_mul _).congr_deriv (by ring :
        (√2)⁻¹ * -(((c s).1 : ℂ).re * w'.re) = (√2)⁻¹ * (((c s).1 : ℂ).re * -w'.re))
  rw [Manifold3.im_conj_mul]
  refine lt_of_lt_of_eq (h.pos_of_clifford (fun p hp => hp) (fun p hp => hp) hr hAB hCD
    (hfun (c s)) hg hg' ((Manifold3.re_ne_zero_or_im_ne_zero hv).symm.imp_right neg_ne_zero.2)
    ((Manifold3.re_ne_zero_or_im_ne_zero hv').symm.imp_right neg_ne_zero.2)) ?_
  ring

end HeegaardFloer
