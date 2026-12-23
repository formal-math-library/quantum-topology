/-
Covariant derivatives and curvature under a unitary change of gauge, in components.
-/
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# A unitary change of gauge in components

For a component `A` along `v` of a connection form and a unitary valued `u` the transformed
component is `u⋆ A u + u⋆ ∂ᵥu`.  The covariant derivative commutes with `T ↦ u⋆ T u`, and the
curvature is conjugated.

## Main results

* `Gauge.RadialGauge.fderiv_conj_add_bracket`: covariant derivatives.
* `Gauge.RadialGauge.curvature_transformed`: the curvature.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace Gauge.RadialGauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸]
  [ContinuousStar 𝔸]

/-- The conjugate `u⋆ T u`. -/
def conj (u T : E → 𝔸) (x : E) : 𝔸 :=
  star (u x) * T x * u x

/-- The component `u⋆ A u + u⋆ ∂ᵥu` along `v` of the transformed connection form. -/
def transformed (u A : E → 𝔸) (v : E) (x : E) : 𝔸 :=
  star (u x) * A x * u x + star (u x) * fderiv ℝ u x v

omit [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
/-- The product rule along a vector. -/
theorem fderiv_mul_apply {a b : E → 𝔸} {x : E} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (v : E) :
    fderiv ℝ (fun y => a y * b y) x v = a x * fderiv ℝ b x v + fderiv ℝ a x v * b x := by
  rw [fderiv_fun_mul' ha hb]
  simp

variable {u A B T : E → 𝔸} {U : Set E} {x : E}

/-- The derivative of the adjoint of a unitary valued function. -/
theorem fderiv_star_apply_of_unitary (hU : IsOpen U) (hu : DifferentiableAt ℝ u x)
    (huU : ∀ y ∈ U, u y ∈ unitary 𝔸) (hx : x ∈ U) (v : E) :
    fderiv ℝ (fun y => star (u y)) x v = -(star (u x) * fderiv ℝ u x v * star (u x)) := by
  have h := fderiv_mul_apply hu.star hu v
  have hev : (fun y => star (u y) * u y) =ᶠ[𝓝 x] fun _ => (1 : 𝔸) :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => (Unitary.mem_iff.1 (huU y hy)).1
  rw [hev.fderiv_eq, fderiv_const_apply, zero_apply] at h
  calc fderiv ℝ (fun y => star (u y)) x v
      = fderiv ℝ (fun y => star (u y)) x v * (u x * star (u x)) := by
        rw [(Unitary.mem_iff.1 (huU x hx)).2, mul_one]
    _ = fderiv ℝ (fun y => star (u y)) x v * u x * star (u x) := by rw [mul_assoc]
    _ = _ := by rw [eq_neg_of_add_eq_zero_right h.symm, neg_mul]

omit [NormedAlgebra ℝ 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
/-- A conjugate by `g⋆` on the left of a product with `g` cancels. -/
theorem mul_star_mul_cancel {g : 𝔸} (hg : g ∈ unitary 𝔸) (p q : 𝔸) :
    p * g * (star g * q) = p * q := by
  rw [mul_assoc, ← mul_assoc g, (Unitary.mem_iff.1 hg).2, one_mul]

/-- **The covariant derivative commutes with conjugation.** -/
theorem fderiv_conj_add_bracket (hU : IsOpen U) (hu : DifferentiableAt ℝ u x)
    (hT : DifferentiableAt ℝ T x) (huU : ∀ y ∈ U, u y ∈ unitary 𝔸) (hx : x ∈ U) (v : E) :
    fderiv ℝ (conj u T) x v +
        (transformed u A v x * conj u T x - conj u T x * transformed u A v x) =
      conj u (fun y => fderiv ℝ T y v + (A y * T y - T y * A y)) x := by
  have h1 : fderiv ℝ (conj u T) x v = star (u x) * T x * fderiv ℝ u x v +
      (star (u x) * fderiv ℝ T x v - star (u x) * fderiv ℝ u x v * star (u x) * T x) * u x := by
    show fderiv ℝ (fun y => star (u y) * T y * u y) x v = _
    rw [fderiv_mul_apply (hu.star.fun_mul hT) hu, fderiv_mul_apply hu.star hT,
      fderiv_star_apply_of_unitary hU hu huU hx]
    noncomm_ring
  have h2 := fun p q : 𝔸 => mul_star_mul_cancel (huU x hx) p q
  simp only [h1, transformed, conj, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc] at h2 ⊢
  simp only [h2]
  abel

/-- **The curvature is conjugated.** -/
theorem curvature_transformed (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (huU : ∀ y ∈ U, u y ∈ unitary 𝔸) (hx : x ∈ U) (v w : E) :
    fderiv ℝ (transformed u B w) x v - fderiv ℝ (transformed u A v) x w +
        (transformed u A v x * transformed u B w x - transformed u B w x * transformed u A v x) =
      conj u (fun y => fderiv ℝ B y v - fderiv ℝ A y w + (A y * B y - B y * A y)) x := by
  have hcd : ContDiffAt ℝ 2 u x := hu.contDiffAt (hU.mem_nhds hx)
  have hud : DifferentiableAt ℝ u x := hcd.differentiableAt (by norm_num)
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ (C : E → 𝔸) (c d : E), DifferentiableAt ℝ C x →
      fderiv ℝ (transformed u C d) x c =
        star (u x) * C x * fderiv ℝ u x c +
          (star (u x) * fderiv ℝ C x c - star (u x) * fderiv ℝ u x c * star (u x) * C x) * u x +
        (star (u x) * fderiv ℝ (fderiv ℝ u) x c d -
          star (u x) * fderiv ℝ u x c * star (u x) * fderiv ℝ u x d) := by
    intro C c d hC
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ u y d) x :=
      hdu.clm_apply (differentiableAt_const _)
    show fderiv ℝ (fun y => star (u y) * C y * u y + star (u y) * fderiv ℝ u y d) x c = _
    rw [fderiv_fun_add ((hud.star.fun_mul hC).fun_mul hud) (hud.star.fun_mul hd), add_apply,
      fderiv_mul_apply (hud.star.fun_mul hC) hud, fderiv_mul_apply hud.star hC,
      fderiv_mul_apply hud.star hd, fderiv_star_apply_of_unitary hU hud huU hx,
      fderiv_clm_apply hdu (differentiableAt_const _)]
    simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply]
    noncomm_ring
  have hsymm := (hcd.isSymmSndFDerivAt (by simp)).eq v w
  have h2 := fun p q : 𝔸 => mul_star_mul_cancel (huU x hx) p q
  simp only [key B v w hB, key A w v hA, hsymm, transformed, conj, mul_add, add_mul, mul_sub,
    sub_mul, ← mul_assoc] at h2 ⊢
  simp only [h2]
  abel

end Gauge.RadialGauge
