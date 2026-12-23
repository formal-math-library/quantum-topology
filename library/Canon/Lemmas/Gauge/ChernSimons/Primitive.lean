/-
The exterior derivative of the Chern–Simons form.
-/
import Canon.Lemmas.Gauge.ChernSimons.Form.Core
import Canon.Lemmas.Gauge.ChernSimons.GaugeLaw
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth

/-!
# The Chern–Simons form is a primitive of `trace (F ∧ F)`

For a connection `A` with the curvature `F`, the exterior derivative of the form
`trace (A ∧ dA + (2/3) A ∧ A ∧ A)` is `trace (F ∧ F)`.

## Main results

* `Manifold.extDeriv_wedgeOne_apply_two`: the Leibniz rule for a one-form and a two-form.
* `Gauge.Connection.extDeriv_csFormOf`: the exterior derivative of the Chern–Simons form.
-/

open Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
  {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- The families of three of four vectors. -/
theorem removeNth_four {T : Type*} (u v w t : T) :
    Fin.removeNth (0 : Fin 4) ![u, v, w, t] = ![v, w, t] ∧
      Fin.removeNth (1 : Fin 4) ![u, v, w, t] = ![u, w, t] ∧
      Fin.removeNth (2 : Fin 4) ![u, v, w, t] = ![u, v, t] ∧
      Fin.removeNth (3 : Fin 4) ![u, v, w, t] = ![u, v, w] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (funext j; fin_cases j <;> rfl)

/-- The families of two of three vectors. -/
theorem removeNth_three {T : Type*} (u v w : T) :
    Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] ∧
      Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] ∧
      Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by
  refine ⟨?_, ?_, ?_⟩ <;> (funext j; fin_cases j <;> rfl)

/-- The exterior derivative of a two-form on a vector space, on three vectors. -/
theorem extDerivWithin_apply_three (b : E → E [⋀^Fin 2]→L[ℝ] V₂) (s : Set E) (z p q r : E) :
    extDerivWithin b s z ![p, q, r] = fderivWithin ℝ b s z p ![q, r] -
      fderivWithin ℝ b s z q ![p, r] + fderivWithin ℝ b s z r ![p, q] := by
  obtain ⟨r0, r1, r2⟩ := removeNth_three p q r
  rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three,
    r0, r1, r2]
  simp [sub_eq_add_neg]

/-- The derivative of the product of a one-form and a two-form on a vector space. -/
theorem fderivWithin_wedgeOneAt_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {a : E → E [⋀^Fin 1]→L[ℝ] V₁}
    {b : E → E [⋀^Fin 2]→L[ℝ] V₂} {s : Set E} {z : E} (ha : DifferentiableWithinAt ℝ a s z)
    (hb : DifferentiableWithinAt ℝ b s z) (hs : UniqueDiffWithinAt ℝ s z) (p q r t : E) :
    fderivWithin ℝ (fun z => wedgeOneAt B (a z) (b z)) s z p ![q, r, t] =
      B (fderivWithin ℝ a s z p ![q]) (b z ![r, t]) -
          B (fderivWithin ℝ a s z p ![r]) (b z ![q, t]) +
          B (fderivWithin ℝ a s z p ![t]) (b z ![q, r]) +
        (B (a z ![q]) (fderivWithin ℝ b s z p ![r, t]) -
          B (a z ![r]) (fderivWithin ℝ b s z p ![q, t]) +
          B (a z ![t]) (fderivWithin ℝ b s z p ![q, r])) := by
  have hfun : (fun z => wedgeOneAt B (a z) (b z)) = fun z =>
      ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 2) ℝ E V₃
        (wedgeOneCurried B (a z) (b z)) := by
    funext z
    rw [wedgeOneAt_eq_alternatizeUncurryFin]
    rfl
  obtain ⟨r0, r1, r2⟩ := removeNth_three q r t
  rw [hfun, fderivWithin_clm_bilinear _ _ ha hb hs]
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three, r0, r1, r2,
    wedgeOneCurried_apply]
  abel

/-- The Leibniz rule for a one-form and a two-form on a vector space. -/
theorem extDerivWithin_wedgeOneAt_apply (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {a : E → E [⋀^Fin 1]→L[ℝ] V₁}
    {b : E → E [⋀^Fin 2]→L[ℝ] V₂} {s : Set E} {z : E} (ha : DifferentiableWithinAt ℝ a s z)
    (hb : DifferentiableWithinAt ℝ b s z) (hs : UniqueDiffWithinAt ℝ s z) (u v w t : E) :
    extDerivWithin (fun z => wedgeOneAt B (a z) (b z)) s z ![u, v, w, t] =
      B (extDerivWithin a s z ![u, v]) (b z ![w, t]) -
          B (extDerivWithin a s z ![u, w]) (b z ![v, t]) +
          B (extDerivWithin a s z ![u, t]) (b z ![v, w]) +
          B (extDerivWithin a s z ![v, w]) (b z ![u, t]) -
          B (extDerivWithin a s z ![v, t]) (b z ![u, w]) +
          B (extDerivWithin a s z ![w, t]) (b z ![u, v]) -
        (B (a z ![u]) (extDerivWithin b s z ![v, w, t]) -
          B (a z ![v]) (extDerivWithin b s z ![u, w, t]) +
          B (a z ![w]) (extDerivWithin b s z ![u, v, t]) -
          B (a z ![t]) (extDerivWithin b s z ![u, v, w])) := by
  obtain ⟨r0, r1, r2, r3⟩ := removeNth_four u v w t
  have h (f : E → E [⋀^Fin 3]→L[ℝ] V₃) : extDerivWithin f s z ![u, v, w, t] =
      fderivWithin ℝ f s z u ![v, w, t] - fderivWithin ℝ f s z v ![u, w, t] +
        fderivWithin ℝ f s z w ![u, v, t] - fderivWithin ℝ f s z t ![u, v, w] := by
    rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_four,
      r0, r1, r2, r3]
    norm_num [sub_eq_add_neg]
    rfl
  simp only [h, fderivWithin_wedgeOneAt_apply B ha hb hs, extDerivWithin_apply_pair,
    extDerivWithin_apply_three, map_sub, map_add, sub_apply]
  abel

/-- **The Leibniz rule for a one-form and a two-form**, on four vectors. -/
theorem extDeriv_wedgeOne_apply_two (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃)
    {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁}
    {β : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V₂}
    (hα : IsSmoothForm I α) (hβ : IsSmoothForm I β) (x : M) (u v w t : TangentSpace I x) :
    extDeriv I (wedgeOne I B α β) x ![u, v, w, t] =
      B (extDeriv I α x ![u, v]) (β x ![w, t]) - B (extDeriv I α x ![u, w]) (β x ![v, t]) +
          B (extDeriv I α x ![u, t]) (β x ![v, w]) + B (extDeriv I α x ![v, w]) (β x ![u, t]) -
          B (extDeriv I α x ![v, t]) (β x ![u, w]) + B (extDeriv I α x ![w, t]) (β x ![u, v]) -
        (B (α x ![u]) (extDeriv I β x ![v, w, t]) - B (α x ![v]) (extDeriv I β x ![u, w, t]) +
          B (α x ![w]) (extDeriv I β x ![u, v, t]) - B (α x ![t]) (extDeriv I β x ![u, v, w])) := by
  have h := extDerivWithin_wedgeOneAt_apply B (hα.differentiableWithinAt x)
    (hβ.differentiableWithinAt x) (I.uniqueDiffOn _ (mem_range_self _)) u v w t
  rw [← funext (formInChart_wedgeOne B α β x), formInChart_extChartAt_self,
    formInChart_extChartAt_self] at h
  exact h

end Manifold

namespace Gauge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The identity between the Chern–Simons form and the curvature, for a trace `τ`, the values `a` of
a connection and `D` of its derivative. -/
theorem trace_curvature_square {R : Type*} [Ring R] [Module ℝ R] {τ : R →ₗ[ℝ] F}
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (a b c d Dab Dac Dad Dbc Dbd Dcd : R) :
    τ (Dab * Dcd - Dac * Dbd + Dad * Dbc + Dbc * Dad - Dbd * Dac + Dcd * Dab) +
        (2 / 3 : ℝ) • τ (Dab * (c * d - d * c) - Dac * (b * d - d * b) + Dad * (b * c - c * b) +
            Dbc * (a * d - d * a) - Dbd * (a * c - c * a) + Dcd * (a * b - b * a) -
          (a * (Dbc * d - Dbd * c + Dcd * b - (b * Dcd - c * Dbd + d * Dbc)) -
            b * (Dac * d - Dad * c + Dcd * a - (a * Dcd - c * Dad + d * Dac)) +
            c * (Dab * d - Dad * b + Dbd * a - (a * Dbd - b * Dad + d * Dab)) -
            d * (Dab * c - Dac * b + Dbc * a - (a * Dbc - b * Dac + c * Dab)))) =
      (2 : ℝ) • (τ ((Dab + (a * b - b * a)) * (Dcd + (c * d - d * c))) -
        τ ((Dac + (a * c - c * a)) * (Dbd + (b * d - d * b))) +
          τ ((Dad + (a * d - d * a)) * (Dbc + (b * c - c * b)))) := by
  have r1 : ∀ D X Y, τ (X * (D * Y)) = τ (D * (Y * X)) := fun D X Y => by
    rw [hτ, mul_assoc]
  have r2 : ∀ D X Y, τ (X * (Y * D)) = τ (D * (X * Y)) := fun D X Y => by
    rw [← mul_assoc, hτ]
  have q1 : ∀ X Y Z, τ (X * (a * (Y * Z))) = τ (a * (Y * (Z * X))) := fun X Y Z => by
    rw [hτ, mul_assoc, mul_assoc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, map_add, map_sub]
  simp only [r1 Dab, r1 Dac, r1 Dad, r1 Dbc, r1 Dbd, r1 Dcd, r2 Dab, r2 Dac, r2 Dad, r2 Dbc,
    r2 Dbd, r2 Dcd, q1, hτ Dcd Dab, hτ Dbd Dac, hτ Dbc Dad]
  module

/-- **The Chern–Simons form is a primitive of `trace (F ∧ F)`**: the exterior derivative of
`τ (A ∧ dA + (2/3) A ∧ A ∧ A)` for a trace `τ`, on four vectors. -/
theorem Connection.extDeriv_csFormOf {τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F}
    (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (A : Connection I M G) (x : M)
    (u v w t : TangentSpace I x) :
    Manifold.extDeriv I (A.csFormOf τ (2 / 3)) x ![u, v, w, t] =
      (2 : ℝ) • (τ (A.curvature x ![u, v] * A.curvature x ![w, t]) -
        τ (A.curvature x ![u, w] * A.curvature x ![v, t]) +
          τ (A.curvature x ![u, t] * A.curvature x ![v, w])) := by
  set m := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)
  have hA := A.smooth'
  have hd : Manifold.IsSmoothForm I (Manifold.extDeriv I A.toFun) := hA.extDeriv
  have hw : Manifold.IsSmoothForm I (Manifold.wedgeOne I m A.toFun A.toFun) := hA.wedgeOne m hA
  have h1 := hA.wedgeOne m hd
  have h2 := hA.wedgeOne m hw
  have hdd : Manifold.extDeriv I (Manifold.extDeriv I A.toFun) = 0 := Manifold.extDeriv_extDeriv hA
  have h3 : Manifold.extDeriv I (A.csFormOf τ (2 / 3)) x =
      τ.compContinuousAlternatingMap (Manifold.extDeriv I
        (Manifold.wedgeOne I m A.toFun (Manifold.extDeriv I A.toFun) + (2 / 3 : ℝ) •
          Manifold.wedgeOne I m A.toFun (Manifold.wedgeOne I m A.toFun A.toFun)) x) :=
    Manifold.extDeriv_comp_continuousLinearMap τ (h1.add (h2.const_smul _)) x
  rw [h3, Manifold.extDeriv_add h1 (h2.const_smul _), Manifold.extDeriv_smul]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, map_add, map_smul,
    Manifold.extDeriv_wedgeOne_apply_two m hA hd, Manifold.extDeriv_wedgeOne_apply_two m hA hw,
    Manifold.extDeriv_wedgeOne_apply_one m hA hA, Manifold.wedgeOne_apply_one, hdd,
    A.curvature_apply_pair]
  have h := trace_curvature_square (τ := (τ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] F)) hτ
    (A x ![u]) (A x ![v]) (A x ![w]) (A x ![t]) (Manifold.extDeriv I A.toFun x ![u, v])
    (Manifold.extDeriv I A.toFun x ![u, w]) (Manifold.extDeriv I A.toFun x ![u, t])
    (Manifold.extDeriv I A.toFun x ![v, w]) (Manifold.extDeriv I A.toFun x ![v, t])
    (Manifold.extDeriv I A.toFun x ![w, t])
  simpa [m] using h

end Gauge

end
