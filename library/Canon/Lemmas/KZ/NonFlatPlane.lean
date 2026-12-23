import Canon.KZ.ConnectionEquation
import Canon.Lemmas.KZ.ConnectionEquation
import Canon.Lemmas.RingTheory.GradedCompletionDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# An equation on the plane that is not flat

On the plane with the coordinates `x` and `y`, and for the free algebra on two variables `a` and
`b`, the form `ω = dx a + dy b` has `ω ∧ ω = dx ∧ dy (a b - b a) ≠ 0`, and the equation
`dF = ω · F` has no solution with the value `1` at a point on any neighbourhood of that point.
The term of degree `0` of such a solution would be `1`, the term of degree `1` would be
`(x - x₀) a + (y - y₀) b`, and the coefficient of the word `a b` in the term of degree `2` would
be a function with the differential `(y - y₀) dx`, which is not closed.
-/

namespace GradedCompletion

open FreeAlgebra

open scoped Manifold

/-- On an open subset of the plane, no function with the value `1` at a point `x₀` solves
`dF = (dx a + dy b) · F` for the free algebra on two variables `a` and `b`: in every degree and
for every linear functional, the differentials of the coordinates of the terms cannot all be
those that the equation prescribes. -/
theorem not_hasFDerivAt_re_im_freeAlgebra {U : Set ℂ} (hU : IsOpen U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    {F : ℂ → GradedCompletion (gradedPart ℂ (Fin 2))} (h1 : F x₀ = 1)
    (hF : ∀ x ∈ U, ∀ (φ : FreeAlgebra ℂ (Fin 2) →ₗ[ℂ] ℂ) (d : ℕ),
      HasFDerivAt (fun y => φ (component (gradedPart ℂ (Fin 2)) d (F y)))
        (φ (component (gradedPart ℂ (Fin 2)) d
            (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0) * F x)) •
            Complex.ofRealCLM.comp Complex.reCLM +
          φ (component (gradedPart ℂ (Fin 2)) d
            (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 1) * F x)) •
            Complex.ofRealCLM.comp Complex.imCLM) x) : False := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hBo : IsOpen (Metric.ball x₀ r) := Metric.isOpen_ball
  have hBc : IsPreconnected (Metric.ball x₀ r) := (convex_ball x₀ r).isPreconnected
  have hx₀B : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
  set dx : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM with hdx
  set dy : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM with hdy
  -- the term of degree `0` is `1` near `x₀`
  have h0 : ∀ y ∈ Metric.ball x₀ r, ∀ φ : FreeAlgebra ℂ (Fin 2) →ₗ[ℂ] ℂ,
      φ (component (gradedPart ℂ (Fin 2)) 0 (F y)) = φ 1 := by
    intro y hy φ
    have hd : ∀ x ∈ Metric.ball x₀ r,
        HasFDerivAt (fun y => φ (component (gradedPart ℂ (Fin 2)) 0 (F y)))
          (0 : ℂ →L[ℝ] ℂ) x := by
      intro x hx
      have h := hF x (hB hx) φ 0
      rw [component_zero_ofHomogeneous_one_mul, component_zero_ofHomogeneous_one_mul,
        map_zero] at h
      have e : (0 : ℂ) • dx + (0 : ℂ) • dy = 0 := by
        rw [zero_smul ℂ dx, zero_smul ℂ dy, add_zero]
      rwa [e] at h
    have h := hBo.is_const_of_fderiv_eq_zero hBc
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).fderiv) hy hx₀B
    rw [h, h1, component_zero_one]
  -- the term of degree `1` is `(x - x₀) a + (y - y₀) b` near `x₀`
  have h1' : ∀ y ∈ Metric.ball x₀ r, ∀ φ : FreeAlgebra ℂ (Fin 2) →ₗ[ℂ] ℂ,
      φ (component (gradedPart ℂ (Fin 2)) 1 (F y)) =
        φ (ι ℂ 0) * (dx y - dx x₀) + φ (ι ℂ 1) * (dy y - dy x₀) := by
    intro y hy φ
    have hd : ∀ x ∈ Metric.ball x₀ r,
        HasFDerivAt (fun y => φ (component (gradedPart ℂ (Fin 2)) 1 (F y)) -
          (φ (ι ℂ 0) * (dx y - dx x₀) + φ (ι ℂ 1) * (dy y - dy x₀))) (0 : ℂ →L[ℝ] ℂ) x := by
      intro x hx
      have h := hF x (hB hx) φ 1
      have e0 := h0 x hx (φ.comp (LinearMap.mulLeft ℂ (ι ℂ (0 : Fin 2))))
      have e1 := h0 x hx (φ.comp (LinearMap.mulLeft ℂ (ι ℂ (1 : Fin 2))))
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] at e0 e1
      have c0 : component (gradedPart ℂ (Fin 2)) 1
          (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0) * F x) =
            ι ℂ 0 * component (gradedPart ℂ (Fin 2)) 0 (F x) :=
        component_succ_ofHomogeneous_one_mul _ _ 0
      have c1 : component (gradedPart ℂ (Fin 2)) 1
          (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 1) * F x) =
            ι ℂ 1 * component (gradedPart ℂ (Fin 2)) 0 (F x) :=
        component_succ_ofHomogeneous_one_mul _ _ 0
      rw [c0, c1, e0, e1] at h
      have h2 : HasFDerivAt (fun y => φ (ι ℂ 0) * (dx y - dx x₀) + φ (ι ℂ 1) * (dy y - dy x₀))
          (φ (ι ℂ 0) • dx + φ (ι ℂ 1) • dy) x :=
        ((dx.hasFDerivAt.sub_const (dx x₀)).const_mul (φ (ι ℂ 0))).add
          ((dy.hasFDerivAt.sub_const (dy x₀)).const_mul (φ (ι ℂ 1)))
      have h3 := h.sub h2
      rwa [sub_self] at h3
    have h := hBo.is_const_of_fderiv_eq_zero hBc
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).fderiv) hy hx₀B
    rw [h1, component_one, if_neg one_ne_zero, map_zero, sub_self, sub_self, mul_zero, mul_zero,
      add_zero, sub_zero, sub_eq_zero] at h
    exact h
  -- the coefficient of the word `a b` in the term of degree `2`
  set ψ : FreeAlgebra ℂ (Fin 2) →ₗ[ℂ] ℂ :=
    wordCoord ℂ (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of (1 : Fin 2)) with hψ
  have hw : ∀ i j : Fin 2, ι ℂ i * ι ℂ j =
      FreeMonoid.lift (ι ℂ) (FreeMonoid.of i * FreeMonoid.of j) := by
    intro i j
    rw [map_mul, FreeMonoid.lift_eval_of, FreeMonoid.lift_eval_of]
  have hψ01 : ψ (ι ℂ 0 * ι ℂ 1) = 1 := by
    rw [hw, hψ, wordCoord_lift_self]
  have hne : ∀ i j : Fin 2, (i, j) ≠ (0, 1) → ψ (ι ℂ i * ι ℂ j) = 0 := by
    intro i j hij
    rw [hw, hψ]
    refine wordCoord_lift_of_ne ℂ fun h => hij ?_
    have h' := congrArg FreeMonoid.toList h
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
      List.cons.injEq, and_true] at h'
    rw [h'.1, h'.2]
  have hψ00 : ψ (ι ℂ 0 * ι ℂ 0) = 0 := hne 0 0 (by decide)
  have hψ10 : ψ (ι ℂ 1 * ι ℂ 0) = 0 := hne 1 0 (by decide)
  have hψ11 : ψ (ι ℂ 1 * ι ℂ 1) = 0 := hne 1 1 (by decide)
  have h2 : ∀ x ∈ Metric.ball x₀ r,
      HasFDerivAt (fun y => ψ (component (gradedPart ℂ (Fin 2)) 2 (F y)))
        ((dy x - dy x₀) • dx) x := by
    intro x hx
    have h := hF x (hB hx) ψ 2
    have e0 := h1' x hx (ψ.comp (LinearMap.mulLeft ℂ (ι ℂ (0 : Fin 2))))
    have e1 := h1' x hx (ψ.comp (LinearMap.mulLeft ℂ (ι ℂ (1 : Fin 2))))
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at e0 e1
    rw [hψ00, hψ01, zero_mul, zero_add, one_mul] at e0
    rw [hψ10, hψ11, zero_mul, zero_mul, add_zero] at e1
    have c0 : component (gradedPart ℂ (Fin 2)) 2
        (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0) * F x) =
          ι ℂ 0 * component (gradedPart ℂ (Fin 2)) 1 (F x) :=
      component_succ_ofHomogeneous_one_mul _ _ 1
    have c1 : component (gradedPart ℂ (Fin 2)) 2
        (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 1) * F x) =
          ι ℂ 1 * component (gradedPart ℂ (Fin 2)) 1 (F x) :=
      component_succ_ofHomogeneous_one_mul _ _ 1
    rw [c0, c1, e0, e1] at h
    have e : (dy x - dy x₀) • dx + (0 : ℂ) • dy = (dy x - dy x₀) • dx := by
      rw [zero_smul ℂ dy, add_zero]
    rwa [e] at h
  -- the differential `(y - y₀) dx` is not closed
  have hev : ∀ᶠ y in nhds x₀,
      HasFDerivAt (fun y => ψ (component (gradedPart ℂ (Fin 2)) 2 (F y)))
        ((fun x => (dy x - dy x₀) • dx) y) y := by
    filter_upwards [hBo.mem_nhds hx₀B] with y hy using h2 y hy
  have hsec : HasFDerivAt (fun x => (dy x - dy x₀) • dx) (dy.smulRight dx) x₀ :=
    (dy.hasFDerivAt.sub_const (dy x₀)).smul_const dx
  have hsym := second_derivative_symmetric_of_eventually_of_real hev hsec Complex.I 1
  simp [hdx, hdy] at hsym

/-- The statement of `GradedCompletion.not_hasFDerivAt_re_im_freeAlgebra` for the plane as a
manifold and two forms `η₀ = dx`, `η₁ = dy`: no function on an open subset of the plane with the
value `1` at a point of it solves `dF = (η₀ a + η₁ b) · F`. -/
theorem not_hasMFDerivAt_re_im_freeAlgebra {U : Set ℂ} (hU : IsOpen U) {x₀ : ℂ} (hx₀ : x₀ ∈ U)
    {η : Fin 2 → (z : ℂ) → TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℂ}
    (hη₀ : ∀ z, η 0 z = Complex.ofRealCLM.comp Complex.reCLM)
    (hη₁ : ∀ z, η 1 z = Complex.ofRealCLM.comp Complex.imCLM)
    {F : ℂ → GradedCompletion (gradedPart ℂ (Fin 2))} (h1 : F x₀ = 1)
    (hF : ∀ x ∈ U, ∀ (φ : FreeAlgebra ℂ (Fin 2) →ₗ[ℂ] ℂ) (d : ℕ),
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun y => φ (component (gradedPart ℂ (Fin 2)) d (F y))) x
        (∑ j, φ (component (gradedPart ℂ (Fin 2)) d
          (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ j) * F x)) • η j x)) : False := by
  refine not_hasFDerivAt_re_im_freeAlgebra hU hx₀ h1 fun x hx φ d => ?_
  have e : (∑ j, φ (component (gradedPart ℂ (Fin 2)) d
      (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ j) * F x)) • η j x :
        TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] ℂ) =
      φ (component (gradedPart ℂ (Fin 2)) d
        (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 0) * F x)) •
          Complex.ofRealCLM.comp Complex.reCLM +
      φ (component (gradedPart ℂ (Fin 2)) d
        (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ 1) * F x)) •
          Complex.ofRealCLM.comp Complex.imCLM := by
    rw [← hη₀ x, ← hη₁ x]
    exact Fin.sum_univ_two fun j => φ (component (gradedPart ℂ (Fin 2)) d
      (ofHomogeneous (gradedPart ℂ (Fin 2)) 1 (gradedι ℂ j) * F x)) • η j x
  exact hasMFDerivAt_iff_hasFDerivAt.1 ((hF x hx φ d).congr_mfderiv e)

/-- On the plane, a form of degree one with constant coefficients, given by a real linear map
to the complex numbers, is closed. -/
theorem isClosedOneForm_const_plane (L : ℂ →L[ℝ] ℂ) :
    IsClosedOneForm 𝓘(ℝ, ℂ) fun _ : ℂ => L := fun x =>
  ⟨Set.univ, isOpen_univ, Set.mem_univ x, L, L.contMDiff.contMDiffOn, fun _ _ => L.mfderiv_eq⟩

end GradedCompletion
