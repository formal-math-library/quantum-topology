/-
The Chern–Simons three-form of a connection over a normed space.
-/
import Canon.Lemmas.Gauge.ChernSimons.Form
import Canon.Lemmas.Gauge.VectorSpace
import Canon.Lemmas.Gauge.CovariantSquare

/-!
# The Chern–Simons three-form over a normed space

A connection on the trivial bundle over a normed space `E` is given by a smooth map `a` from `E`
to the linear maps from `E` to matrices (`Gauge.Connection.ofContDiff`).  This file computes its
exterior derivative, shows that its Chern–Simons form is continuous and vanishes outside the
support of `a`, and describes the effect of multiplying the connection by a function `χ`: the
term `Re trace (A ∧ dA)` is multiplied by `χ ^ 2` and the term `Re trace (A ∧ A ∧ A)` by
`χ ^ 3`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open ContinuousAlternatingMap

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The exterior derivative of the connection form given by a smooth map `a`: on `u`, `v` it is
`D_u a v - D_v a u`. -/
theorem Connection.extDeriv_ofContDiff_apply {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} (a : E → E →L[ℝ] 𝔸) (ha : ContDiff ℝ ∞ a)
    (hG : ∀ x v, a x v ∈ lieAlgebra G) (x : E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    Manifold.extDeriv 𝓘(ℝ, E) (Connection.ofContDiff a ha hG).toFun x ![u, v] =
      fderiv ℝ a x u v - fderiv ℝ a x v u := by
  have key : ∀ u v : E,
      Manifold.extDeriv 𝓘(ℝ, E) (Connection.ofContDiff a ha hG).toFun x ![u, v] =
        fderiv ℝ a x u v - fderiv ℝ a x v u := by
    intro u v
    have hform : (Connection.ofContDiff a ha hG).toFun =
        fun x => ofSubsingleton ℝ E 𝔸 (0 : Fin 1) (a x) := rfl
    have hd : DifferentiableAt ℝ a x := (ha.differentiable (by simp)).differentiableAt
    have hL : (fun x => ofSubsingleton ℝ E 𝔸 (0 : Fin 1) (a x)) =
        ⇑(ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸) (0 : Fin 1)).toContinuousLinearEquiv ∘
          a := rfl
    have hfd : ∀ w : E, fderiv ℝ (fun x => ofSubsingleton ℝ E 𝔸 (0 : Fin 1) (a x) ![w]) x =
        (ContinuousLinearMap.apply ℝ 𝔸 w).comp (fderiv ℝ a x) := fun w =>
      ((ContinuousLinearMap.apply ℝ 𝔸 w).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    have hdiff : DifferentiableAt ℝ (fun x => ofSubsingleton ℝ E 𝔸 (0 : Fin 1) (a x)) x := by
      rw [hL]
      exact ((ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸) (0 : Fin 1)).toContinuousLinearEquiv
        : (E →L[ℝ] 𝔸) →L[ℝ] E [⋀^Fin 1]→L[ℝ] 𝔸).differentiableAt.comp x hd
    have h0 : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] := by
      funext j
      fin_cases j
      rfl
    have h1 : Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
      funext j
      fin_cases j
      rfl
    rw [hform]
    refine (congrArg (fun ζ : E [⋀^Fin 2]→L[ℝ] 𝔸 => ζ ![u, v])
      (congrFun (Manifold.extDeriv_self (E := E) (V := 𝔸) (k := 1) _) x)).trans ?_
    show _root_.extDeriv (fun x => ofSubsingleton ℝ E 𝔸 (0 : Fin 1) (a x)) x ![u, v] = _
    rw [extDeriv_apply hdiff, Fin.sum_univ_two, h0, h1, hfd, hfd]
    simp [sub_eq_add_neg]
  exact key u v

/-- The wedge product of a one-form and a `k`-form on a vector space depends continuously on
the two forms. -/
theorem continuous_wedgeOneAt {X : Type*} [TopologicalSpace X]
    {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] {k : ℕ}
    (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {f : X → E [⋀^Fin 1]→L[ℝ] V₁} {g : X → E [⋀^Fin k]→L[ℝ] V₂}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => Manifold.wedgeOneAt B (f x) (g x) := by
  simp only [Manifold.wedgeOneAt_eq_alternatizeUncurryFin]
  have h : Continuous fun x => Manifold.wedgeOneCurried B (f x) (g x) :=
    ((Manifold.wedgeOneCurried B).continuous.comp hf).clm_apply hg
  exact (alternatizeUncurryFinCLM ℝ E V₃).continuous.comp h

/-- Over a normed space the form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` of a connection is
continuous. -/
theorem Connection.continuous_csForm (κ : ℝ) (A : Connection 𝓘(ℝ, E) E G) :
    Continuous (X := E) (Y := E [⋀^Fin 3]→L[ℝ] ℝ) (A.csForm κ) := by
  have hA : ContDiff ℝ ∞ _ := (Manifold.isSmoothForm_self_iff (E := E)
    (V := Matrix (Fin n) (Fin n) ℂ) (k := 1) A.toFun).1 A.smooth'
  have hd : Continuous (X := E) (Y := E [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      (Manifold.extDeriv 𝓘(ℝ, E) A.toFun) := by
    have h := Manifold.extDeriv_self (E := E) (V := Matrix (Fin n) (Fin n) ℂ) (k := 1) A.toFun
    rw [h]
    exact (alternatizeUncurryFinCLM ℝ E (Matrix (Fin n) (Fin n) ℂ)).continuous.comp
      (hA.continuous_fderiv (by simp))
  have h1 := continuous_wedgeOneAt (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
    hA.continuous hd
  have h2 := continuous_wedgeOneAt (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
    hA.continuous (continuous_wedgeOneAt (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ))
      hA.continuous hA.continuous)
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E (Matrix (Fin n) (Fin n) ℂ) ℝ
    (Fin 3) (reTrace n)).continuous.comp (h1.add (h2.const_smul κ))

/-- Over a normed space the form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` of a connection with compact
support has compact support. -/
theorem Connection.hasCompactSupport_csForm (κ : ℝ) (A : Connection 𝓘(ℝ, E) E G)
    (hA : HasCompactSupport (α := E) (β := E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      A.toFun) :
    HasCompactSupport (α := E) (β := E [⋀^Fin 3]→L[ℝ] ℝ) (A.csForm κ) := by
  refine hA.mono fun x hx => ?_
  intro h0
  exact hx (A.csForm_eq_zero κ h0)

/-- The cubic trace expression is homogeneous of degree three. -/
theorem reTrace_cubic_smul (c : ℝ) (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    reTrace n ((c • X) * ((c • Y) * (c • Z) - (c • Z) * (c • Y))) =
      c ^ 3 * reTrace n (X * (Y * Z - Z * Y)) := by
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, map_smul, smul_eq_mul]
  ring

/-- The quadratic trace expression of a connection multiplied by a function: the terms with the
derivative of the function cancel, by the symmetry of the trace of a product. -/
theorem reTrace_quad_smul (c c₀ c₁ c₂ : ℝ) (X₀ X₁ X₂ D₀₁ D₀₂ D₁₂ : Matrix (Fin n) (Fin n) ℂ) :
    reTrace n ((c • X₀) * (c₁ • X₂ - c₂ • X₁ + c • D₁₂) -
        (c • X₁) * (c₀ • X₂ - c₂ • X₀ + c • D₀₂) +
        (c • X₂) * (c₀ • X₁ - c₁ • X₀ + c • D₀₁)) =
      c ^ 2 * reTrace n (X₀ * D₁₂ - X₁ * D₀₂ + X₂ * D₀₁) := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, mul_add, smul_smul,
    map_add, map_sub, map_smul, smul_eq_mul]
  rw [reTrace_mul_comm X₁ X₀, reTrace_mul_comm X₂ X₀, reTrace_mul_comm X₂ X₁]
  ring

/-- The value of `Re trace (A ∧ dA)` on three vectors, for the connection given by a smooth map
`a` on a normed space. -/
theorem Connection.quadForm_ofContDiff_apply (a : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (ha : ContDiff ℝ ∞ a) (hG : ∀ x v, a x v ∈ lieAlgebra G) (x : E)
    (u v w : TangentSpace 𝓘(ℝ, E) x) :
    (Connection.ofContDiff a ha hG).quadForm x ![u, v, w] =
      reTrace n (a x u * (fderiv ℝ a x v w - fderiv ℝ a x w v) -
        a x v * (fderiv ℝ a x u w - fderiv ℝ a x w u) +
        a x w * (fderiv ℝ a x u v - fderiv ℝ a x v u)) := by
  have d₁ := Connection.extDeriv_ofContDiff_apply a ha hG x v w
  have d₂ := Connection.extDeriv_ofContDiff_apply a ha hG x u w
  have d₃ := Connection.extDeriv_ofContDiff_apply a ha hG x u v
  refine (Connection.quadForm_apply _ x u v w).trans ?_
  rw [d₁, d₂, d₃]
  rfl

/-- The value of `Re trace (A ∧ A ∧ A)` on three vectors, for the connection given by a smooth
map `a` on a normed space. -/
theorem Connection.cubicForm_ofContDiff_apply (a : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (ha : ContDiff ℝ ∞ a) (hG : ∀ x v, a x v ∈ lieAlgebra G) (x : E)
    (u v w : TangentSpace 𝓘(ℝ, E) x) :
    (Connection.ofContDiff a ha hG).cubicForm x ![u, v, w] =
      3 * reTrace n (a x u * (a x v * a x w - a x w * a x v)) :=
  Connection.cubicForm_apply _ x u v w

section Scaling

variable (a : E → E →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (ha : ContDiff ℝ ∞ a)
  (hG : ∀ x v, a x v ∈ lieAlgebra G) (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)

/-- The product of a connection over a normed space by a smooth function. -/
def Connection.smulOfContDiff : Connection 𝓘(ℝ, E) E G :=
  Connection.ofContDiff (fun x => χ x • a x) (hχ.smul ha)
    (fun x v => smul_mem_lieAlgebra (hG x v) (χ x))

theorem Connection.smulOfContDiff_apply (x v : E) :
    Connection.smulOfContDiff a ha hG χ hχ x ![v] = χ x • a x v := rfl

/-- The exterior derivative of the product of a connection form by a function:
`d (χ A) = dχ ∧ A + χ dA`. -/
theorem Connection.extDeriv_smulOfContDiff_apply (x : E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    Manifold.extDeriv 𝓘(ℝ, E) (Connection.smulOfContDiff a ha hG χ hχ).toFun x ![u, v] =
      fderiv ℝ χ x u • a x v - fderiv ℝ χ x v • a x u +
        χ x • Manifold.extDeriv 𝓘(ℝ, E) (Connection.ofContDiff a ha hG).toFun x ![u, v] := by
  have hfd : fderiv ℝ (fun y => χ y • a y) x =
      χ x • fderiv ℝ a x + (fderiv ℝ χ x).smulRight (a x) :=
    fderiv_fun_smul (hχ.differentiable (by simp)).differentiableAt
      (ha.differentiable (by simp)).differentiableAt
  have h1 := Connection.extDeriv_ofContDiff_apply (G := G) (fun y => χ y • a y) (hχ.smul ha)
    (fun x v => smul_mem_lieAlgebra (hG x v) (χ x)) x u v
  have h2 := Connection.extDeriv_ofContDiff_apply a ha hG x u v
  rw [h2]
  refine h1.trans ?_
  rw [hfd]
  have key : ∀ u v : E,
      (χ x • fderiv ℝ a x + (fderiv ℝ χ x).smulRight (a x)) u v -
          (χ x • fderiv ℝ a x + (fderiv ℝ χ x).smulRight (a x)) v u =
        fderiv ℝ χ x u • a x v - fderiv ℝ χ x v • a x u +
          χ x • (fderiv ℝ a x u v - fderiv ℝ a x v u) := by
    intro u v
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_sub]
    abel
  exact key u v

/-- Multiplying a connection by a function `χ` multiplies `Re trace (A ∧ A ∧ A)` by `χ ^ 3`. -/
theorem Connection.cubicForm_smulOfContDiff (x : E) :
    (Connection.smulOfContDiff a ha hG χ hχ).cubicForm x =
      χ x ^ 3 • (Connection.ofContDiff a ha hG).cubicForm x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v, Connection.cubicForm_apply, ContinuousAlternatingMap.smul_apply,
    Connection.cubicForm_apply]
  refine (congrArg (fun t : ℝ => 3 * t)
    (reTrace_cubic_smul (χ x) (a x (v 0)) (a x (v 1)) (a x (v 2)))).trans ?_
  rw [smul_eq_mul]
  ring_nf
  rfl

/-- Multiplying a connection by a function `χ` multiplies `Re trace (A ∧ dA)` by `χ ^ 2`. -/
theorem Connection.quadForm_smulOfContDiff (x : E) :
    (Connection.smulOfContDiff a ha hG χ hχ).quadForm x =
      χ x ^ 2 • (Connection.ofContDiff a ha hG).quadForm x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v, Connection.quadForm_apply, ContinuousAlternatingMap.smul_apply,
    Connection.quadForm_apply, Connection.extDeriv_smulOfContDiff_apply,
    Connection.extDeriv_smulOfContDiff_apply, Connection.extDeriv_smulOfContDiff_apply]
  exact reTrace_quad_smul (χ x) (fderiv ℝ χ x (v 0)) (fderiv ℝ χ x (v 1)) (fderiv ℝ χ x (v 2))
    (a x (v 0)) (a x (v 1)) (a x (v 2)) _ _ _

/-- The form `Re trace (A ∧ dA + κ A ∧ A ∧ A)` of the product of a connection by a function
`χ`. -/
theorem Connection.csForm_smulOfContDiff (κ : ℝ) (x : E) :
    (Connection.smulOfContDiff a ha hG χ hχ).csForm κ x =
      χ x ^ 2 • (Connection.ofContDiff a ha hG).quadForm x +
        (κ * χ x ^ 3) • (Connection.ofContDiff a ha hG).cubicForm x := by
  rw [Connection.csForm_eq, Connection.quadForm_smulOfContDiff,
    Connection.cubicForm_smulOfContDiff, smul_smul]

end Scaling

end Gauge
