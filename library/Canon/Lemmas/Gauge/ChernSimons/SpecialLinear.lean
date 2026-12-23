/-
Two families of `SL(2, ℂ)`-connections and the integrals of their Chern–Simons forms.
-/
import Canon.Lemmas.Gauge.ChernSimons.Complex
import Canon.Lemmas.Gauge.SpecialLinear
import Canon.Lemmas.Gauge.Inclusion
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# `SL(2, ℂ)`-connections with known Chern–Simons integrals

Let `I`, `J`, `K` be the matrices with rows `(i, 0), (0, -i)`, `(0, 1), (-1, 0)` and
`(0, i), (i, 0)`, a basis of the Lie algebra of `SU(2)`.

* `Gauge.Connection.flatTorusSL2 c`: the connection `c (I dx₀ + J dx₁ + K dx₂)` on the flat
  torus `ℝ³ / ℤ³`, for a complex number `c`, a connection for the group `SL(2, ℂ)`.
* `Gauge.integral_csFormOf_flatTorusSL2`: for this connection the integral of
  `f (trace (A ∧ dA + κ A ∧ A ∧ A))` over the torus is `3 κ f (-4 c³)`, for every real-linear
  map `f` on the complex numbers.
* `Gauge.Connection.abelianSL2 χ hχ`: the connection `χ (dx₀ + x₂ dx₁) I` over `ℝ³`, for a
  smooth function `χ`, read as a connection for the group `SL(2, ℂ)`.
* `Gauge.integral_csFormOf_abelianSL2`, `Gauge.Connection.cubicFormOf_abelianSL2`: for `χ` of
  compact support the integral of `trace (A ∧ dA + κ A ∧ A ∧ A)` is `2 ∫ χ²`, and
  `trace (A ∧ A ∧ A)` vanishes.
* `Gauge.im_eq_of_coe_eq`, `Gauge.exists_int_of_coe_ofReal_eq`: complex numbers with the same
  class modulo the integers have the same imaginary part, and real numbers with the same class
  in `ℂ / ℤ` differ by an integer.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open MeasureTheory

noncomputable section

namespace Gauge

open Manifold

/-! ### Constant connections on the three-torus -/

/-- The connection `c (I dx₀ + J dx₁ + K dx₂)` on the flat torus `ℝ³ / ℤ³`, for the group
`SL(2, ℂ)` of complex matrices of determinant one. -/
def Connection.flatTorusSL2 (c : ℂ) :
    Connection (𝓡 3) (FlatTorus 3)
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)) :=
  Connection.flatTorusLinear (c • su2Linear) fun _ =>
    smul_mem_lieAlgebra_mker_det (SU2Rep.su2Mat_mem _ _ _).1 (SU2Rep.su2Mat_mem _ _ _).2 _

/-- The value of the connection `c (I dx₀ + J dx₁ + K dx₂)` on a tangent vector. -/
theorem Connection.flatTorusSL2_apply (c : ℂ) (q : FlatTorus 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    Connection.flatTorusSL2 c q ![v] = c •
      !![(v 0 : ℂ) * Complex.I, (v 1 : ℂ) + (v 2 : ℂ) * Complex.I;
        -(v 1 : ℂ) + (v 2 : ℂ) * Complex.I, -((v 0 : ℂ) * Complex.I)] :=
  rfl

/-- For the connection `A = c (I dx₀ + J dx₁ + K dx₂)` on the flat torus and a real-linear map
`f` on the complex numbers, the integral of `f (trace (A ∧ dA + κ A ∧ A ∧ A))` is
`3 κ f (-4 c³)`. -/
theorem integral_csFormOf_flatTorusSL2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (f : ℂ →L[ℝ] F) (κ : ℝ) (c : ℂ) :
    Manifold.integral (𝓡 3) (FlatTorus.orientation 3)
        ((Connection.flatTorusSL2 c).csFormOf (f.comp (traceCLM 2)) κ) =
      (3 * κ) • f (-4 * c ^ 3) := by
  have hτ : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      (f.comp (traceCLM 2)) (X * Y) = (f.comp (traceCLM 2)) (Y * X) := fun X Y =>
    congrArg f (traceCLM_mul_comm X Y)
  refine (integral_csFormOf_flatTorusLinear (c • su2Linear) _ hτ κ).trans ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, traceCLM_apply]
  rw [trace_cubic_smul, trace_su2Linear_single]
  congr 2
  ring

/-! ### A connection with commuting values over `ℝ³` -/

/-- The diagonal matrix with entries `i`, `-i` lies in the Lie algebra of `SU(2)`. -/
theorem diagonal_I_mem_lieAlgebra_specialUnitaryGroup :
    (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  have h0 := su2Linear_mem_lieAlgebra (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  rw [su2Linear_apply] at h0
  convert h0 using 1
  simp [SU2Rep.su2Mat]

variable (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (hχ : ContDiff ℝ ∞ χ)

/-- The connection `χ (dx₀ + x₂ dx₁) I` over `ℝ³`, where `I` is the diagonal matrix with
entries `i`, `-i` and `χ` is a smooth function, as a connection for the group `SL(2, ℂ)`. -/
def Connection.abelianSL2 :
    Connection (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)) :=
  (Connection.smulAbelian diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ).ofLE
    specialUnitaryGroup_le_mker_det

/-- The value of the connection `χ (dx₀ + x₂ dx₁) I` on a tangent vector. -/
theorem Connection.abelianSL2_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    Connection.abelianSL2 χ hχ x ![v] =
      χ x • ((v 0 + x 2 * v 1) • !![Complex.I, 0; 0, -Complex.I]) :=
  Connection.smulAbelian_apply diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ x v

/-- For the connection `A = χ (dx₀ + x₂ dx₁) I` over `ℝ³`, with `χ` smooth of compact support,
the integral of `trace (A ∧ dA + κ A ∧ A ∧ A)` is `2 ∫ χ²`, whatever `κ` is. -/
theorem integral_csFormOf_abelianSL2 (hc : HasCompactSupport χ) (κ : ℝ) :
    Manifold.integral (𝓡 3) (Manifold.Orientation.euclidean 3)
        ((Connection.abelianSL2 χ hχ).csFormOf (traceCLM 2) κ) =
      ((2 * ∫ x, χ x ^ 2 : ℝ) : ℂ) := by
  refine ((integral_csFormOf_traceCLM_of_le_unitaryGroup
    Matrix.specialUnitaryGroup_le_unitaryGroup (Manifold.Orientation.euclidean 3) κ
    (Connection.smulAbelian diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ)).trans
      (congrArg Complex.ofReal (integral_csForm_smulAbelian
        diagonal_I_mem_lieAlgebra_specialUnitaryGroup χ hχ hc κ))).trans ?_
  have htr : reTrace 2 ((!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![Complex.I, 0; 0, -Complex.I]) = -2 := by
    rw [reTrace_apply]
    simp [Matrix.trace_fin_two]
    norm_num
  rw [htr, neg_neg]

/-- For the connection `A = χ (dx₀ + x₂ dx₁) I` over `ℝ³` the form `τ (A ∧ A ∧ A)` vanishes,
for every trace functional `τ`. -/
theorem Connection.cubicFormOf_abelianSL2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] F} (hτ : ∀ X Y, τ (X * Y) = τ (Y * X))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (Connection.abelianSL2 χ hχ).cubicFormOf τ x = 0 :=
  (Connection.abelianSL2 χ hχ).cubicFormOf_eq_zero_of_commute hτ (fun y u v =>
    (congrArg₂ (· * ·) (Connection.abelianSL2_apply χ hχ y u)
      (Connection.abelianSL2_apply χ hχ y v)).trans
    ((by
      simp only [smul_mul_smul_comm]
      congr 2
      ring : _ = _).trans
    (congrArg₂ (· * ·) (Connection.abelianSL2_apply χ hχ y v)
      (Connection.abelianSL2_apply χ hχ y u)).symm)) x

/-! ### Classes modulo the integers -/

/-- Complex numbers with the same class modulo the integers have the same imaginary part. -/
theorem im_eq_of_coe_eq {z w : ℂ} (h : (z : AddCircle (1 : ℂ)) = (w : AddCircle (1 : ℂ))) :
    z.im = w.im := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, mul_one] at hk
  have h1 := congrArg Complex.im hk
  simp at h1
  linarith

/-- Real numbers with the same class in `ℂ / ℤ` differ by an integer. -/
theorem exists_int_of_coe_ofReal_eq {x y : ℝ}
    (h : ((x : ℂ) : AddCircle (1 : ℂ)) = ((y : ℂ) : AddCircle (1 : ℂ))) :
    ∃ k : ℤ, y = x + k := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul, mul_one] at hk
  have h1 := congrArg Complex.re hk
  simp at h1
  exact ⟨k, by linarith⟩

end Gauge
