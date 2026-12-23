/-
Values of wedge products and exterior derivatives of forms with values in an algebra.
-/
import Canon.Lemmas.Gauge.EnergyQuantization.WedgeTrace
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.Analysis.Quaternion

/-!
# Values of forms with values in an algebra

For one-forms `A` and two-forms `f` with values in a normed algebra:

* `Published2.ChernWeil.map_wedgeAt_self`: the trace of `f ∧ f` on four vectors;
* `Published2.ChernWeil.wedgeOne_wedgeOne_apply`: the cube `A ∧ A ∧ A` on three vectors;
* `Published2.ChernWeil.extDeriv_apply_pair`: the derivative `dA` on two vectors of a normed space;
* `Published2.ChernWeil.quaternionTrace`: the real part as a trace on the quaternions;
* `Published2.ChernWeil.extDeriv_re_smul`: the derivative of `y ↦ re y • id` on the quaternions.
-/

namespace Published2.ChernWeil

open Gauge.EnergyQuantization
open scoped ContDiff Manifold Quaternion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The trace of `f ∧ f` on four vectors is a quarter of the alternating sum over their orders. -/
theorem map_wedgeAt_self (τ : 𝔸 →L[ℝ] ℝ) (f : E [⋀^Fin 2]→L[ℝ] 𝔸) (v : Fin 4 → E) :
    τ (Manifold.wedgeAt f f v) =
      1 / 4 * alt4 fun i j k l => τ (f ![v i, v j] * f ![v k, v l]) := by
  have h2 : ∀ w : Fin 2 → E, f w = f ![w 0, w 1] := fun w => by
    congr 1; funext i; fin_cases i <;> rfl
  have hsum : τ (Manifold.wedgeAt f f v) = 1 / 4 * ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * τ (f ![v (σ 0), v (σ 1)] * f ![v (σ 2), v (σ 3)]) := by
    simp only [Manifold.wedgeAt, ContinuousAlternatingMap.smul_apply, map_smul,
      ContinuousMultilinearMap.alternatization_apply_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, map_zsmul, zsmul_eq_mul]
    simp [finSumFinEquiv, Function.comp_def, Nat.factorial]
    norm_num
    congr 3 <;> funext k <;> fin_cases k <;> rfl
  rw [hsum]
  congr 1
  apply Complex.ofReal_injective
  push_cast
  refine (Manifold.sum_perm_four fun t =>
    ((τ (f ![v (t 0), v (t 1)] * f ![v (t 2), v (t 3)]) : ℝ) : ℂ)).trans ?_
  simp only [alt4, alt3]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Matrix.cons_val]
  ring

/-- The cube of a one-form on three vectors. -/
theorem wedgeOne_wedgeOne_apply {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (A : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸) (x : M) (p q r : TangentSpace I x) :
    Manifold.wedgeOne I (.mul ℝ 𝔸) A (Manifold.wedgeOne I (.mul ℝ 𝔸) A A) x ![p, q, r] =
      A x ![p] * (A x ![q] * A x ![r] - A x ![r] * A x ![q]) -
        A x ![q] * (A x ![p] * A x ![r] - A x ![r] * A x ![p]) +
          A x ![r] * (A x ![p] * A x ![q] - A x ![q] * A x ![p]) := by
  rw [Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one,
    Manifold.wedgeOne_apply_one]
  rfl

/-- The exterior derivative of a one-form on two vectors. -/
theorem extDeriv_apply_pair {A : E → E [⋀^Fin 1]→L[ℝ] 𝔸} {y : E} (hA : DifferentiableAt ℝ A y)
    (u w : E) :
    Manifold.extDeriv 𝓘(ℝ, E) A y ![u, w] =
      fderiv ℝ (fun z => A z ![w]) y u - fderiv ℝ (fun z => A z ![u]) y w := by
  refine (congrArg (fun η : E [⋀^Fin 2]→L[ℝ] 𝔸 => η ![u, w])
    (congrFun (Manifold.extDeriv_self A) y)).trans ?_
  refine (extDeriv_apply hA _).trans ?_
  rw [Fin.sum_univ_two]
  have e0 : (0 : Fin 2).removeNth ![u, w] = ![w] := by funext i; fin_cases i; rfl
  have e1 : (1 : Fin 2).removeNth ![u, w] = ![u] := by funext i; fin_cases i; rfl
  rw [e0, e1]
  simp [sub_eq_add_neg]

/-- The real part, a trace on the quaternions. -/
noncomputable def quaternionTrace : {τ : ℍ[ℝ] →L[ℝ] ℝ // ∀ a b, τ (a * b) = τ (b * a)} :=
  ⟨innerSL ℝ (1 : ℍ[ℝ]), fun a b => by
    rw [innerSL_apply_apply, innerSL_apply_apply, Quaternion.inner_def, Quaternion.inner_def]
    simp
    ring⟩

/-- The exterior derivative of the one-form `re y • id` on the quaternions. -/
theorem extDeriv_re_smul (y u w : ℍ[ℝ]) :
    Manifold.extDeriv 𝓘(ℝ, ℍ[ℝ])
      (fun y : ℍ[ℝ] => .ofSubsingleton ℝ ℍ[ℝ] ℍ[ℝ] 0 (y.re • .id ℝ ℍ[ℝ])) y ![u, w] =
        u.re • w - w.re • u := by
  refine (Manifold.extDeriv_apply_of_forall_apply_eq_add (E := ℍ[ℝ]) (V := ℍ[ℝ]) (L := 0)
    (η := fun y : ℍ[ℝ] => .ofSubsingleton ℝ ℍ[ℝ] ℍ[ℝ] 0 (y.re • .id ℝ ℍ[ℝ]))
    (T := (innerSL ℝ (1 : ℍ[ℝ])).smulRight (.id ℝ ℍ[ℝ])) (fun x v => ?_) y u w).trans ?_
  · change x.re • v = (0 : ℍ[ℝ]) + inner ℝ (1 : ℍ[ℝ]) x • v
    simp [Quaternion.inner_def]
  · change inner ℝ (1 : ℍ[ℝ]) u • w - inner ℝ (1 : ℍ[ℝ]) w • u = _
    simp [Quaternion.inner_def]

end Published2.ChernWeil
