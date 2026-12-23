/-
The Levi-Civita connection of a Kähler form in complex coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Local

/-!
# The Levi-Civita connection of a Kähler form in complex coordinates

On an open set of a power of the complex numbers let `B` be a closed form of type `(1, 1)` that is
positive on complex lines.  The form and multiplication with `√-1` are parallel for one torsion-free
connection, `d + Γ`, the Levi-Civita connection of the metric `B(v, √-1 w)`.

## Main definitions and results

* `FurtherNotions.HitchinOperator.IsKahlerFormOn`: the forms.
* `FurtherNotions.HitchinOperator.christoffel`: the symbols `Γ`.
* `FurtherNotions.HitchinOperator.IsKahlerFormOn.christoffel_symm`,
  `FurtherNotions.HitchinOperator.IsKahlerFormOn.christoffel_smul_I`,
  `FurtherNotions.HitchinOperator.IsKahlerFormOn.form_christoffel_add`: their properties.
-/

open Filter
open scoped Topology ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherNotions.HitchinOperator

variable {κ : Type*} [Fintype κ]

variable (κ) in
/-- Multiplication with `√-1`, as a real linear map. -/
def mulI : (κ → ℂ) →L[ℝ] κ → ℂ :=
  Complex.I • ContinuousLinearMap.id ℝ (κ → ℂ)

omit [Fintype κ] in
/-- The value of the multiplication with `√-1`. -/
@[simp]
theorem mulI_apply (v : κ → ℂ) : mulI κ v = Complex.I • v :=
  rfl

/-- The form `B` on the open set `U` is a Kähler form: it is smooth, closed, of type `(1, 1)` and
positive on complex lines. -/
structure IsKahlerFormOn (B : (κ → ℂ) → (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ) (U : Set (κ → ℂ)) :
    Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ B U
  skew : ∀ z ∈ U, ∀ v w, B z v w = -B z w v
  invariant : ∀ z ∈ U, ∀ v w, B z (Complex.I • v) (Complex.I • w) = B z v w
  pos : ∀ z ∈ U, ∀ v, v ≠ 0 → 0 < B z v (Complex.I • v)
  closed : ∀ z ∈ U, ∀ u v w,
    fderiv ℝ B z u v w + fderiv ℝ B z v w u + fderiv ℝ B z w u v = 0

/-- The bilinear form `b(·, √-1 ·)`, as a linear map in `b`. -/
def compMulI : ((κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ) →L[ℝ] (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ (κ → ℂ) ((κ → ℂ) →L[ℝ] ℝ) ((κ → ℂ) →L[ℝ] ℝ)
    ((ContinuousLinearMap.compL ℝ (κ → ℂ) (κ → ℂ) ℝ).flip (mulI κ))

variable (B : (κ → ℂ) → (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ)

/-- The contractions `B(Γ(u)v, w) = (∂_u B(v, w) + ∂_{√-1 u} B(v, √-1 w)) / 2` of the Christoffel
symbols with the form. -/
def christoffelForm (z : κ → ℂ) : (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (fderiv ℝ B z + compMulI ∘L fderiv ℝ B z ∘L mulI κ)

/-- The Christoffel symbols of the form `B`: the covariant derivative of the field `Y` along `v` is
`dY(v) + Γ(v)Y`. -/
def christoffel (z : κ → ℂ) : (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] κ → ℂ :=
  ContinuousLinearMap.compL ℝ (κ → ℂ) ((κ → ℂ) →L[ℝ] ℝ) (κ → ℂ) (B z).inverse ∘L
    christoffelForm B z

variable {B} {U : Set (κ → ℂ)} (h : IsKahlerFormOn B U) {z : κ → ℂ} (hz : z ∈ U)

namespace IsKahlerFormOn

include h hz

/-- The form is differentiable. -/
theorem differentiableAt : DifferentiableAt ℝ B z :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt (by simp)

/-- The derivatives of the values of the form. -/
theorem fderiv_apply (u v w : κ → ℂ) :
    fderiv ℝ B z u v w = fderiv ℝ (fun x => B x v w) z u := by
  have h1 := ((h.differentiableAt hz).hasFDerivAt.clm_apply (hasFDerivAt_const v z)).clm_apply
    (hasFDerivAt_const w z)
  rw [h1.fderiv]
  simp

/-- The derivatives of the form are skew. -/
theorem fderiv_skew (u v w : κ → ℂ) : fderiv ℝ B z u v w = -fderiv ℝ B z u w v := by
  have h1 : (fun x => B x v w) =ᶠ[𝓝 z] fun x => -B x w v :=
    eventually_of_mem (h.isOpen.mem_nhds hz) fun x hx => h.skew x hx v w
  rw [h.fderiv_apply hz, h.fderiv_apply hz, h1.fderiv_eq, fderiv_fun_neg, neg_apply]

/-- The derivatives of the form have type `(1, 1)`. -/
theorem fderiv_invariant (u v w : κ → ℂ) :
    fderiv ℝ B z u (Complex.I • v) (Complex.I • w) = fderiv ℝ B z u v w := by
  have h1 : (fun x => B x (Complex.I • v) (Complex.I • w)) =ᶠ[𝓝 z] fun x => B x v w :=
    eventually_of_mem (h.isOpen.mem_nhds hz) fun x hx => h.invariant x hx v w
  rw [h.fderiv_apply hz, h.fderiv_apply hz, h1.fderiv_eq]

/-- The form is nondegenerate. -/
theorem eq_zero {v : κ → ℂ} (hv : ∀ w, B z v w = 0) : v = 0 :=
  by_contra fun h0 => (h.pos z hz v h0).ne' (hv _)

/-- The form identifies vectors and linear forms. -/
theorem isInvertible : (B z).IsInvertible := by
  have h1 : Function.Injective (B z).toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv =>
    h.eq_zero hz fun w => congrArg (fun L : (κ → ℂ) →L[ℝ] ℝ => L w) hv
  have h2 : Module.finrank ℝ (κ → ℂ) = Module.finrank ℝ ((κ → ℂ) →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq (R := ℝ) (M := (κ → ℂ) →ₗ[ℝ] ℝ),
      Module.finrank_linearMap_self]
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ h1 h2).toContinuousLinearEquiv, rfl⟩

/-- The contractions of the Christoffel symbols with the form. -/
theorem form_christoffel (u v w : κ → ℂ) : B z (christoffel B z u v) w =
    2⁻¹ * (fderiv ℝ B z u v w + fderiv ℝ B z (Complex.I • u) v (Complex.I • w)) :=
  congrArg (fun L : (κ → ℂ) →L[ℝ] ℝ => L w)
    ((h.isInvertible hz).self_apply_inverse (christoffelForm B z u v))

/-- **The connection has no torsion.** -/
theorem christoffel_symm (u v : κ → ℂ) : christoffel B z u v = christoffel B z v u := by
  refine sub_eq_zero.1 (h.eq_zero hz fun w => ?_)
  rw [map_sub, sub_apply, h.form_christoffel hz, h.form_christoffel hz]
  have h1 := h.closed z hz u v w
  have h2 := h.closed z hz (Complex.I • u) (Complex.I • v) w
  have h3 := h.fderiv_invariant hz w u v
  have h4 := h.fderiv_invariant hz (Complex.I • u) v (Complex.I • w)
  have h5 := h.fderiv_invariant hz (Complex.I • v) u (Complex.I • w)
  have h6 := h.fderiv_skew hz (Complex.I • v) w (Complex.I • u)
  have h7 := h.fderiv_skew hz v w u
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h4 h5
  linarith

/-- **Multiplication with `√-1` is parallel.** -/
theorem christoffel_smul_I (u v : κ → ℂ) :
    christoffel B z u (Complex.I • v) = Complex.I • christoffel B z u v := by
  refine sub_eq_zero.1 (h.eq_zero hz fun w => ?_)
  have h1 := h.invariant z hz (christoffel B z u v) (-(Complex.I • w))
  rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, map_neg,
    h.form_christoffel hz] at h1
  have h2 := h.fderiv_invariant hz u v (-(Complex.I • w))
  have h3 := h.fderiv_invariant hz (Complex.I • u) v w
  rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, map_neg] at h2
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h1
  rw [map_sub, sub_apply, h1, h.form_christoffel hz]
  linarith

/-- **The form is parallel.** -/
theorem form_christoffel_add (u v w : κ → ℂ) :
    B z (christoffel B z u v) w + B z v (christoffel B z u w) = fderiv ℝ B z u v w := by
  rw [h.skew z hz v, h.form_christoffel hz, h.form_christoffel hz]
  have h1 := h.fderiv_skew hz u w v
  have h2 := h.fderiv_skew hz (Complex.I • u) w (Complex.I • v)
  have h3 := h.fderiv_invariant hz (Complex.I • u) v (-(Complex.I • w))
  rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, map_neg] at h3
  linarith

omit hz in
/-- The Christoffel symbols are smooth. -/
theorem contDiffOn_christoffel : ContDiffOn ℝ ∞ (christoffel B) U := fun z hz => by
  have h1 : ContDiffAt ℝ ∞ B z := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ B) z := h1.fderiv_right (by simp)
  have h3 : ContDiffAt ℝ ∞ (fun x => (B x).inverse) z :=
    ((h.isInvertible hz).contDiffAt_map_inverse).comp z h1
  have h4 : ContDiffAt ℝ ∞ (christoffelForm B) z :=
    (h2.add (contDiffAt_const.clm_comp (h2.clm_comp contDiffAt_const))).const_smul (2⁻¹ : ℝ)
  exact (((ContinuousLinearMap.compL ℝ (κ → ℂ) ((κ → ℂ) →L[ℝ] ℝ)
    (κ → ℂ)).contDiff.contDiffAt.comp z h3).clm_comp h4).contDiffWithinAt

end IsKahlerFormOn

end FurtherNotions.HitchinOperator

end
