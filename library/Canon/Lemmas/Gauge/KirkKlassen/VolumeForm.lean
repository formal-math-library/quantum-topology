/-
The volume form of a flat connection, and the imaginary part of its Chern–Simons functional.
-/
import Canon.Gauge.ChernSimons
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegralChain
import Canon.Lemmas.Gauge.ChernSimons.GaugeLaw
import Canon.Lemmas.Gauge.ChernSimons.MulForm
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Integral.ProductStokes
import Mathlib.Topology.Algebra.Module.Star

/-!
# The volume form of a connection

Let `A` be a matrix of one-forms, `φ = (A + A*) / 2` its Hermitian and `ω = (A - A*) / 2` its
skew-Hermitian part.  The three-form `(2 i / 3) trace (φ ∧ φ ∧ φ)` is real.  For a flat connection
with values in the `2 × 2` matrices of trace zero it is the pull-back of the volume form of
hyperbolic space by the developing map (`Canon.Lemmas.Gauge.KirkKlassen.DevelopedVolume`).

* `Gauge.Connection.volumeForm A`: this three-form.
* `Gauge.Connection.IsFlat.im_chernSimons`: for flat `A` the number `4 π² Im CS(A)` is the integral
  of the volume form, up to a boundary term.
-/

open Module
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

/-- For a linear functional `τ` with `τ (X Y) = τ (Y X)` the sum of `τ (a [b, c])` and
`τ (a' [b', c'])` in terms of the half sums and half differences of `a`, `a'`, of `b`, `b'` and
of `c`, `c'`. -/
theorem apply_mul_commutator_add {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ : 𝔸 →L[ℝ] F) (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (a b c a' b' c' : 𝔸) :
    τ (a * (b * c - c * b)) + τ (a' * (b' * c' - c' * b')) =
      (2 : ℝ) • (
        (τ ((1 / 2 : ℝ) • (-(a * b - b * a) - (a' * b' - b' * a')) * (1 / 2 : ℝ) • (c + c')) -
          τ ((1 / 2 : ℝ) • (-(a * c - c * a) - (a' * c' - c' * a')) * (1 / 2 : ℝ) • (b + b')) +
          τ ((1 / 2 : ℝ) • (-(b * c - c * b) - (b' * c' - c' * b')) * (1 / 2 : ℝ) • (a + a'))) -
        (τ ((1 / 2 : ℝ) • (a - a') * (1 / 2 : ℝ) • (-(b * c - c * b) + (b' * c' - c' * b'))) -
          τ ((1 / 2 : ℝ) • (b - b') * (1 / 2 : ℝ) • (-(a * c - c * a) + (a' * c' - c' * a'))) +
          τ ((1 / 2 : ℝ) • (c - c') * (1 / 2 : ℝ) • (-(a * b - b * a) + (a' * b' - b' * a'))))) +
      (8 : ℝ) • τ ((1 / 2 : ℝ) • (a + a') *
        ((1 / 2 : ℝ) • (b + b') * (1 / 2 : ℝ) • (c + c') -
          (1 / 2 : ℝ) • (c + c') * (1 / 2 : ℝ) • (b + b'))) := by
  have e₁ : ∀ X Y Z : 𝔸, τ (Y * X * Z) = τ (X * Z * Y) := fun X Y Z => by
    rw [mul_assoc, hτ, mul_assoc]
  have e₂ : ∀ X Y : 𝔸, τ (Y * X) = τ (X * Y) := fun X Y => hτ Y X
  simp only [mul_add, mul_sub, add_mul, sub_mul, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_sub, smul_neg, map_add, map_sub, map_neg, map_smul, ← mul_assoc]
  simp only [e₁ a, e₁ a', e₂ a, e₂ a', ← mul_assoc]
  module

/-- The Hermitian part `(X + X*) / 2` of a complex matrix, as a continuous real-linear map. -/
def hermitianPart (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ).toContinuousLinearMap)

/-- The skew-Hermitian part `(X - X*) / 2` of a complex matrix, as a continuous real-linear
map. -/
def skewHermitianPart (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ -
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ).toContinuousLinearMap)

variable {n : ℕ}

theorem hermitianPart_apply (X : Matrix (Fin n) (Fin n) ℂ) :
    hermitianPart n X = (1 / 2 : ℝ) • (X + star X) := rfl

theorem skewHermitianPart_apply (X : Matrix (Fin n) (Fin n) ℂ) :
    skewHermitianPart n X = (1 / 2 : ℝ) • (X - star X) := rfl

/-- The traces of a matrix and of its adjoint have opposite imaginary parts. -/
theorem im_traceCLM_star (X : Matrix (Fin n) (Fin n) ℂ) :
    (traceCLM n (star X)).im = -(traceCLM n X).im := by
  rw [traceCLM_apply, traceCLM_apply, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

namespace Connection

/-- A continuous linear map applied to the values of a connection. -/
def mapValues (L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (A : Connection I M G) : Connection I M (⊤ : Submonoid (Matrix (Fin n) (Fin n) ℂ)) where
  toFun x := L.compContinuousAlternatingMap (A x)
  smooth' := Manifold.IsSmoothForm.clm_comp (L := fun _ => L) contMDiff_const A.smooth'
  mem_lieAlgebra' _ _ _ := Submonoid.mem_top _

/-- The three-form `(2 i / 3) trace (φ ∧ φ ∧ φ)` of a connection `A`, with `φ` the Hermitian part
`(A + A*) / 2`.  The trace is purely imaginary, so the form is `-2 / 3` times its imaginary part. -/
def volumeForm (A : Connection I M G) : (x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] ℝ :=
  (-(2 / 3) : ℝ) • (A.mapValues (hermitianPart n)).cubicFormOf (Complex.imCLM ∘L traceCLM n)

/-- The two-form `trace (ω ∧ φ)` of the skew-Hermitian and the Hermitian part of a connection. -/
def volumeTransgression (A : Connection I M G) : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ :=
  Manifold.wedgeOne I (mulForm (traceCLM n)) (A.mapValues (skewHermitianPart n)).toFun
    (A.mapValues (hermitianPart n)).toFun

/-- The values of the volume form. -/
theorem volumeForm_apply (A : Connection I M G) (x : M) (u v w : TangentSpace I x) :
    A.volumeForm x ![u, v, w] = -2 * (Matrix.trace (hermitianPart n (A x ![u]) *
      (hermitianPart n (A x ![v]) * hermitianPart n (A x ![w]) -
        hermitianPart n (A x ![w]) * hermitianPart n (A x ![v])))).im := by
  have h := (A.mapValues (hermitianPart n)).cubicFormOf_apply
    (τ := Complex.imCLM ∘L traceCLM n)
    (fun X Y => congrArg Complex.im (traceCLM_mul_comm X Y)) x u v w
  have h' : A.volumeForm x ![u, v, w] = (-(2 / 3) : ℝ) •
    (A.mapValues (hermitianPart n)).cubicFormOf (Complex.imCLM ∘L traceCLM n) x ![u, v, w] := rfl
  rw [h', h, smul_smul, smul_eq_mul]
  norm_num
  rfl

theorem isSmoothForm_volumeTransgression (A : Connection I M G) :
    Manifold.IsSmoothForm I A.volumeTransgression :=
  (A.mapValues (skewHermitianPart n)).smooth'.wedgeOne _ (A.mapValues (hermitianPart n)).smooth'

/-- For a flat connection the imaginary part of the Chern–Simons form is twice the volume form,
minus the imaginary part of `d trace (ω ∧ φ)`. -/
theorem IsFlat.im_form_apply {A : Connection I M G} (hA : A.IsFlat) (x : M)
    (u v w : TangentSpace I x) :
    (chernSimons.form A x ![u, v, w]).im = 2 * A.volumeForm x ![u, v, w] -
      (Manifold.extDeriv I A.volumeTransgression x ![u, v, w]).im := by
  have hq : ∀ p q : TangentSpace I x, Manifold.extDeriv I A.toFun x ![p, q] =
      -(A x ![p] * A x ![q] - A x ![q] * A x ![p]) := fun p q => by
    have h := A.curvature_apply_pair x p q
    rw [hA x] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hL : ∀ (L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      (p q : TangentSpace I x), Manifold.extDeriv I (A.mapValues L).toFun x ![p, q] =
        L (-(A x ![p] * A x ![q] - A x ![q] * A x ![p])) := fun L p q => by
    rw [← hq]
    exact congrArg (fun f : TangentSpace I x [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ => f ![p, q])
      (Manifold.extDeriv_comp_continuousLinearMap L A.smooth' x)
  have hv : ∀ (L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      (p : TangentSpace I x), (A.mapValues L).toFun x ![p] = L (A x ![p]) := fun L p => rfl
  have hform : chernSimons.form A x ![u, v, w] =
      -traceCLM n (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v])) := by
    have h1 : chernSimons.form A x = (2 / 3 - 1 : ℝ) • A.cubicFormOf (traceCLM n) x :=
      hA.csFormOf_eq (traceCLM n) _ x
    rw [h1, ContinuousAlternatingMap.smul_apply, A.cubicFormOf_apply traceCLM_mul_comm, smul_smul]
    norm_num
  have hθ : Manifold.extDeriv I A.volumeTransgression x ![u, v, w] = _ :=
    Manifold.extDeriv_wedgeOne_apply_one (mulForm (traceCLM n))
      (A.mapValues (skewHermitianPart n)).smooth' (A.mapValues (hermitianPart n)).smooth' x u v w
  simp only [hL, hv, mulForm_apply, hermitianPart_apply, skewHermitianPart_apply] at hθ
  have hV := A.volumeForm_apply x u v w
  simp only [hermitianPart_apply] at hV
  have hid := apply_mul_commutator_add (traceCLM n) traceCLM_mul_comm (A x ![u]) (A x ![v])
    (A x ![w]) (star (A x ![u])) (star (A x ![v])) (star (A x ![w]))
  have hstar : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, star (-(X * Y - Y * X)) =
      star X * star Y - star Y * star X := fun X Y => by
    rw [star_neg, star_sub, star_mul, star_mul, neg_sub]
  simp only [hstar] at hθ
  have hadj : (traceCLM n (star (A x ![u]) * (star (A x ![v]) * star (A x ![w]) -
      star (A x ![w]) * star (A x ![v])))).im =
      (traceCLM n (A x ![u] * (A x ![v] * A x ![w] - A x ![w] * A x ![v]))).im := by
    rw [← hstar, ← star_mul, im_traceCLM_star, neg_mul, map_neg, Complex.neg_im, neg_neg,
      traceCLM_mul_comm]
  have him := congrArg Complex.im (hid.trans (congrArg₂ (fun p q => (2 : ℝ) • p + (8 : ℝ) • q)
    hθ.symm rfl))
  simp only [Complex.add_im, Complex.smul_im, hadj, smul_eq_mul] at him
  rw [hform, hV, Complex.neg_im]
  simp only [traceCLM_apply] at him ⊢
  linarith

/-- The volume form is smooth. -/
theorem isSmoothForm_volumeForm (A : Connection I M G) : Manifold.IsSmoothForm I A.volumeForm := by
  set B := A.mapValues (hermitianPart n)
  exact (Manifold.IsSmoothForm.clm_comp (L := fun _ => Complex.imCLM ∘L traceCLM n) contMDiff_const
    (B.smooth'.wedgeOne _ (B.smooth'.wedgeOne _ B.smooth'))).const_smul _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M]

/-- **The imaginary part of the Chern–Simons functional.**  For a flat connection `A` on a compact
manifold of dimension three `4 π² Im CS(A)` is the integral of the volume form, minus half the
imaginary part of the integral of `d trace (ω ∧ φ)`, a boundary term. -/
theorem IsFlat.im_chernSimons {A : Connection I M G} (hA : A.IsFlat)
    (o : Manifold.Orientation I M) (hE : 3 = finrank ℝ E) :
    4 * Real.pi ^ 2 * (chernSimons o A).im = Manifold.integral I o A.volumeForm -
      (Manifold.integral I o (Manifold.extDeriv I A.volumeTransgression)).im / 2 := by
  have hs : Manifold.IsSmoothForm I (chernSimons.form A) :=
    Manifold.IsSmoothForm.clm_comp (L := fun _ => traceCLM n) contMDiff_const
      ((A.smooth'.wedgeOne _ A.smooth'.extDeriv).add
        ((A.smooth'.wedgeOne _ (A.smooth'.wedgeOne _ A.smooth')).const_smul _))
  have hd := A.isSmoothForm_volumeTransgression.extDeriv
  have hdi : Manifold.IsSmoothForm I fun x => Complex.imCLM.compContinuousAlternatingMap
      (Manifold.extDeriv I A.volumeTransgression x) :=
    Manifold.IsSmoothForm.clm_comp (L := fun _ => Complex.imCLM) contMDiff_const hd
  have hsplit : (fun x => Complex.imCLM.compContinuousAlternatingMap (chernSimons.form A x)) =
      fun x => (2 : ℝ) • A.volumeForm x + (-1 : ℝ) • Complex.imCLM.compContinuousAlternatingMap
        (Manifold.extDeriv I A.volumeTransgression x) := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [eq_vecCons_three v]
    refine (hA.im_form_apply x _ _ _).trans ?_
    rw [sub_eq_add_neg, neg_eq_neg_one_mul]
    rfl
  have hadd : Manifold.integral I o (fun x => (2 : ℝ) • A.volumeForm x +
        (-1 : ℝ) • Complex.imCLM.compContinuousAlternatingMap
          (Manifold.extDeriv I A.volumeTransgression x)) =
      (2 : ℝ) • Manifold.integral I o A.volumeForm +
        (-1 : ℝ) • Manifold.integral I o (fun x => Complex.imCLM.compContinuousAlternatingMap
          (Manifold.extDeriv I A.volumeTransgression x)) := by
    rw [← Manifold.integral_smul_top o hE, ← Manifold.integral_smul_top o hE]
    exact Manifold.integral_add_of_continuousInCharts I o
      (A.isSmoothForm_volumeForm.const_smul 2).continuousInCharts
      (hdi.const_smul (-1)).continuousInCharts hE
  have h1 : (Manifold.integral I o (chernSimons.form A)).im = _ :=
    congrArg Complex.im (Manifold.integral_eq_re_im I o hs hE)
  have h2 : (Manifold.integral I o (Manifold.extDeriv I A.volumeTransgression)).im = _ :=
    congrArg Complex.im (Manifold.integral_eq_re_im I o hd hE)
  simp only [hsplit, hadd, smul_eq_mul] at h1 h2
  have h3 : chernSimons o A =
      ((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ) * Manifold.integral I o (chernSimons.form A) := by
    rw [chernSimons]
    push_cast
    rfl
  rw [h3, Complex.im_ofReal_mul, h1, h2]
  have hpi := Real.pi_ne_zero
  field_simp
  ring

end Connection

end Gauge
