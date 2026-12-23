/-
Gauge transformations of connections for the special linear group and the cubic trace form.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.Gauge.CheegerChernSimons.Pushforward
import Canon.Lemmas.Gauge.ChernSimons.MulForm
import Canon.Lemmas.Gauge.ChernSimons.TraceForm
import Canon.Lemmas.Lie.CompactReal.DetExp
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.QuantumRep.SUnVelocity
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Gauge transformations for `SL(n, ℂ)`

Smooth maps to `SL(n, ℂ)` act on connections by `g⁻¹ A g + g⁻¹ dg`, preserving flatness. For flat
`A` the cubic form `trace (A ∧ A ∧ A)`, a multiple of the Chern–Simons form, changes by that of
`g⁻¹ dg` and an exact form.

## Main definitions

* `Gauge.GaugeTransformation.ofDet`: the gauge transformation of a smooth map of determinant one.
* `Gauge.GaugeTransformation.act`: its action on connections.
* `Gauge.GaugeTransformation.maurerCartan`: the connection `g⁻¹ dg`.

## Main results

* `Gauge.Connection.IsFlat.act`: flatness is preserved.
* `Gauge.Connection.IsFlat.cubicFormOf_act`: the transformation law of the cubic form.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ}

/-- The derivative of the determinant at a matrix of determinant one. -/
theorem fderiv_det_mul {g : Matrix (Fin n) (Fin n) ℂ} (hg : g.det = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℝ Matrix.det g (g * X) = X.trace := by
  have hentry : ∀ i j, ContDiff ℝ 1 fun Y : Matrix (Fin n) (Fin n) ℂ => Y i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff
  have hd : ContDiff ℝ 1 (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
    simp only [funext fun Y : Matrix (Fin n) (Fin n) ℂ => Matrix.det_apply' Y]
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hentry _ _)
  have hc : HasDerivAt (fun t : ℝ => g * (1 + t • X)) (g * X) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const X).const_add 1).const_mul g
  have h1 := ((hd.differentiable one_ne_zero) g).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc
    (by simp)
  have h2 : HasDerivAt (fun t : ℝ => (1 + t • X).det) X.trace 0 := by
    refine QuantumRep.SUn.Velocity.hasDerivAt_det (fun i j => ?_) (by simp)
    have h := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const X).const_add 1)
    simpa [Function.comp_def] using h
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  simp [hg]

/-- The Lie algebra of `SL(n, ℂ)` consists of the matrices of trace zero. -/
theorem mem_lieAlgebra_mker_det_iff (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ lieAlgebra (specialLinearMker n) ↔ X.trace = 0 := by
  refine ⟨fun h => ?_, fun h t => ?_⟩
  · have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
      let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
      simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)).det) X.trace 0 := by
      refine QuantumRep.SUn.Velocity.hasDerivAt_det (fun i j => ?_) (by simp)
      exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt
        |>.comp_hasDerivAt (0 : ℝ) hexp
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (h t).symm)).unique
      (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  · show (NormedSpace.exp (t • X)).det = 1
    exact det_exp_of_trace_eq_zero (by rw [Matrix.trace_smul, h, smul_zero])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The values of a connection for `SL(n, ℂ)` have trace zero. -/
theorem Connection.trace_eq_zero (A : Connection I M (specialLinearMker n)) (x : M)
    (v : Fin 1 → TangentSpace I x) : (A x v).trace = 0 :=
  (mem_lieAlgebra_mker_det_iff _).1 (A.mem_lieAlgebra' x v)

namespace GaugeTransformation

theorem det_eq_one (g : GaugeTransformation I M (specialLinearMker n)) (x : M) :
    (g x).det = 1 :=
  g.mem' x

theorem adjugate_mul_self (g : GaugeTransformation I M (specialLinearMker n)) (x : M) :
    (g x).adjugate * g x = 1 := by
  rw [Matrix.adjugate_mul, g.det_eq_one, one_smul]

theorem mul_adjugate_self (g : GaugeTransformation I M (specialLinearMker n)) (x : M) :
    g x * (g x).adjugate = 1 := by
  rw [Matrix.mul_adjugate, g.det_eq_one, one_smul]

theorem inverse_eq_adjugate (g : GaugeTransformation I M (specialLinearMker n)) (x : M) :
    Ring.inverse (g x) = (g x).adjugate :=
  Ring.inverse_unit ⟨g x, (g x).adjugate, g.mul_adjugate_self x, g.adjugate_mul_self x⟩

/-- The gauge transformation of a smooth map of determinant one. -/
def ofDet (f : M → Matrix (Fin n) (Fin n) ℂ) (hf : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ f)
    (hd : ∀ x, (f x).det = 1) : GaugeTransformation I M (specialLinearMker n) where
  toFun := f
  smooth' := hf
  mem' := hd
  isUnit' x := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hd]; exact isUnit_one)
  inverse_mem' x := by
    have h : Ring.inverse (f x) = (f x).adjugate :=
      Ring.inverse_unit ⟨f x, (f x).adjugate, by rw [Matrix.mul_adjugate, hd, one_smul],
        by rw [Matrix.adjugate_mul, hd, one_smul]⟩
    show (Ring.inverse (f x)).det = 1
    rw [h, Matrix.det_adjugate, hd, one_pow]

@[simp]
theorem ofDet_apply (f : M → Matrix (Fin n) (Fin n) ℂ) (hf hd) (x : M) :
    (ofDet (I := I) f hf hd) x = f x := rfl

theorem contMDiff_adjugate (g : GaugeTransformation I M (specialLinearMker n)) :
    ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ fun x => (g x).adjugate := by
  have hentry : ∀ i j, ContDiff ℝ ∞ fun Y : Matrix (Fin n) (Fin n) ℂ => Y i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff
  have hadj : ContDiff ℝ ∞ fun Y : Matrix (Fin n) (Fin n) ℂ => Y.adjugate := by
    have h : ∀ i j, ContDiff ℝ ∞ fun Y : Matrix (Fin n) (Fin n) ℂ => Y.adjugate i j := fun i j => by
      simp only [Matrix.adjugate_apply, Matrix.det_apply']
      refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun k _ => ?_)
      by_cases hk : σ k = j
      · simp [Matrix.updateRow_apply, hk, contDiff_const]
      · simp [Matrix.updateRow_apply, hk, hentry]
    have he : (fun Y : Matrix (Fin n) (Fin n) ℂ => Y.adjugate) =
        fun Y => ∑ i, ∑ j, Y.adjugate i j • Matrix.single i j (1 : ℂ) := funext fun Y => by
      conv_lhs => rw [Matrix.matrix_eq_sum_single Y.adjugate]
      simp
    rw [he]
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (h i j).smul contDiff_const
  exact hadj.comp_contMDiff g.smooth'

/-- The product of two gauge transformations. -/
def mulSL (g h : GaugeTransformation I M (specialLinearMker n)) :
    GaugeTransformation I M (specialLinearMker n) :=
  ofDet (fun x => g x * h x)
    ((contDiff_mul (𝕜 := ℝ) (n := ∞)).comp_contMDiff (g.smooth'.prodMk_space h.smooth'))
    fun x => by rw [Matrix.det_mul, g.det_eq_one, h.det_eq_one, one_mul]

/-- The inverse gauge transformation. -/
def invSL (g : GaugeTransformation I M (specialLinearMker n)) :
    GaugeTransformation I M (specialLinearMker n) :=
  ofDet (fun x => (g x).adjugate) g.contMDiff_adjugate
    fun x => by rw [Matrix.det_adjugate, g.det_eq_one, one_pow]

@[simp]
theorem mulSL_apply (g h : GaugeTransformation I M (specialLinearMker n)) (x : M) :
    g.mulSL h x = g x * h x := rfl

@[simp]
theorem invSL_apply (g : GaugeTransformation I M (specialLinearMker n)) (x : M) :
    g.invSL x = (g x).adjugate := rfl

/-- The form of degree one `dg`. -/
def differentialForm (g : GaugeTransformation I M (specialLinearMker n)) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  Manifold.extDeriv I fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (g y)

theorem isSmoothForm_differentialForm (g : GaugeTransformation I M (specialLinearMker n)) :
    Manifold.IsSmoothForm I g.differentialForm :=
  ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 g.smooth').extDeriv

theorem differentialForm_apply (g : GaugeTransformation I M (specialLinearMker n)) (x : M)
    (v : TangentSpace I x) :
    g.differentialForm x ![v] =
      NormedSpace.fromTangentSpace (g x)
        (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x v) :=
  Manifold.extDeriv_constOfIsEmpty_apply g.toFun x (g.smooth'.mdifferentiableAt (by simp)) v

/-- The derivative of `g⁻¹` is `-g⁻¹ dg g⁻¹`. -/
theorem differentialForm_invSL (g : GaugeTransformation I M (specialLinearMker n)) (x : M)
    (v : TangentSpace I x) :
    g.invSL.differentialForm x ![v] =
      -((g x).adjugate * g.differentialForm x ![v] * (g x).adjugate) := by
  have h := ((g.invSL.smooth'.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.mul'
    (g.smooth'.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt).mfderiv
  have he : g.invSL.toFun * g.toFun = fun _ => (1 : Matrix (Fin n) (Fin n) ℂ) :=
    funext fun y => g.adjugate_mul_self y
  rw [he, mfderiv_const] at h
  have h1 := congrArg (fun T : TangentSpace I x →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T v) h
  rw [differentialForm_apply, differentialForm_apply]
  generalize hP : NormedSpace.fromTangentSpace (g.invSL x)
    (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g.invSL x v) = P
  generalize hQ : NormedSpace.fromTangentSpace (g x)
    (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x v) = Q
  have h2 : (0 : Matrix (Fin n) (Fin n) ℂ) = (g x).adjugate * Q + P * g x := by
    rw [← hP, ← hQ]
    exact h1
  have h3 : P * g x = -((g x).adjugate * Q) := eq_neg_of_add_eq_zero_right h2.symm
  rw [← neg_mul, ← h3, mul_assoc, g.mul_adjugate_self, mul_one]

/-- The values of `g⁻¹ dg` have trace zero. -/
theorem trace_adjugate_mul_differentialForm (g : GaugeTransformation I M (specialLinearMker n))
    (x : M) (v : Fin 1 → TangentSpace I x) :
    ((g x).adjugate * g.differentialForm x v).trace = 0 := by
  rw [show v = ![v 0] by funext i; fin_cases i; rfl, differentialForm_apply]
  have hentry : ∀ i j, ContDiff ℝ 1 fun Y : Matrix (Fin n) (Fin n) ℂ => Y i j := fun i j =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff
  have hd : ContDiff ℝ 1 (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
    simp only [funext fun Y : Matrix (Fin n) (Fin n) ℂ => Matrix.det_apply' Y]
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hentry _ _)
  have h := ((hd.differentiable one_ne_zero) (g x)).hasFDerivAt.hasMFDerivAt.comp x
    (g.smooth'.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
  have he : Matrix.det ∘ g.toFun = fun _ => (1 : ℂ) := funext g.det_eq_one
  rw [he] at h
  have h1 := congrArg (fun T : TangentSpace I x →L[ℝ] ℂ => T (v 0))
    (mfderiv_const.symm.trans h.mfderiv)
  rw [← fderiv_det_mul (g.det_eq_one x), ← mul_assoc, g.mul_adjugate_self, one_mul]
  exact h1.symm

/-- The form `A g + dg`. -/
def actNumerator (g : GaugeTransformation I M (specialLinearMker n))
    (A : Connection I M (specialLinearMker n)) :
    (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  (fun x => ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).flip (g x))
      |>.compContinuousAlternatingMap (A x)) + g.differentialForm

theorem isSmoothForm_actNumerator (g : GaugeTransformation I M (specialLinearMker n))
    (A : Connection I M (specialLinearMker n)) :
    Manifold.IsSmoothForm I (g.actNumerator A) :=
  (Manifold.IsSmoothForm.bilinear_comp _ g.smooth' A.smooth').add g.isSmoothForm_differentialForm

/-- The connection `g⁻¹ A g + g⁻¹ dg`. -/
def act (g : GaugeTransformation I M (specialLinearMker n))
    (A : Connection I M (specialLinearMker n)) : Connection I M (specialLinearMker n) where
  toFun x := ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) (g x).adjugate)
    |>.compContinuousAlternatingMap (g.actNumerator A x)
  smooth' := Manifold.IsSmoothForm.bilinear_comp _ g.contMDiff_adjugate
    (g.isSmoothForm_actNumerator A)
  mem_lieAlgebra' x v := by
    rw [mem_lieAlgebra_mker_det_iff]
    show ((g x).adjugate * (A x v * g x + g.differentialForm x v)).trace = 0
    rw [mul_add, Matrix.trace_add, g.trace_adjugate_mul_differentialForm, add_zero,
      Matrix.trace_mul_comm, mul_assoc, g.mul_adjugate_self, mul_one, A.trace_eq_zero]

theorem act_apply (g : GaugeTransformation I M (specialLinearMker n))
    (A : Connection I M (specialLinearMker n)) (x : M) (v : TangentSpace I x) :
    g.act A x ![v] = (g x).adjugate * (A x ![v] * g x + g.differentialForm x ![v]) := rfl

theorem carries_act (g : GaugeTransformation I M (specialLinearMker n))
    (A : Connection I M (specialLinearMker n)) : g.Carries A (g.act A) := by
  intro x v
  rw [act_apply, inverse_eq_adjugate, differentialForm_apply, mul_add, mul_assoc]

theorem act_eq_of_carries {g : GaugeTransformation I M (specialLinearMker n)}
    {A A' : Connection I M (specialLinearMker n)} (h : g.Carries A A') :
    A'.toFun = (g.act A).toFun := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0] by funext i; fin_cases i; rfl]
  exact (h x (v 0)).trans (g.carries_act A x (v 0)).symm

/-- The connection `g⁻¹ dg`. -/
def maurerCartan (g : GaugeTransformation I M (specialLinearMker n)) :
    Connection I M (specialLinearMker n) :=
  g.act (Connection.trivial I M _)

theorem maurerCartan_apply (g : GaugeTransformation I M (specialLinearMker n)) (x : M)
    (v : TangentSpace I x) :
    g.maurerCartan x ![v] = (g x).adjugate * g.differentialForm x ![v] := by
  rw [maurerCartan, act_apply]
  simp [Connection.trivial]

/-- `g⁻¹` has the Maurer–Cartan form `-dg g⁻¹`. -/
theorem maurerCartan_invSL_apply (g : GaugeTransformation I M (specialLinearMker n)) (x : M)
    (v : TangentSpace I x) :
    g.invSL.maurerCartan x ![v] = -(g.differentialForm x ![v] * (g x).adjugate) := by
  rw [maurerCartan_apply, differentialForm_invSL, invSL_apply]
  have h : (g x).adjugate.adjugate * (g x).adjugate = 1 := g.invSL.adjugate_mul_self x
  rw [mul_neg, ← mul_assoc, ← mul_assoc, h, one_mul]

/-- The connection after a gauge transformation is the difference from the Maurer–Cartan form
of the inverse, conjugated. -/
theorem act_apply_eq_conj_sub (g : GaugeTransformation I M (specialLinearMker n))
    (A : Connection I M (specialLinearMker n)) (x : M) (v : TangentSpace I x) :
    g.act A x ![v] =
      (g x).adjugate * (A x ![v] - g.invSL.maurerCartan x ![v]) * g x := by
  rw [act_apply, maurerCartan_invSL_apply, sub_neg_eq_add, mul_assoc (g x).adjugate, add_mul,
    mul_assoc (g.differentialForm x ![v]), g.adjugate_mul_self, mul_one]

end GaugeTransformation

/-- A gauge transformation preserves flatness. -/
theorem Connection.IsFlat.act {A : Connection I M (specialLinearMker n)} (hA : A.IsFlat)
    (g : GaugeTransformation I M (specialLinearMker n)) : (g.act A).IsFlat := by
  intro x
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [show w = ![w 0, w 1] by funext i; fin_cases i <;> rfl]
  set u := w 0
  set v := w 1
  have hrem : Fin.removeNth (0 : Fin 2) ![u, v] = ![v] ∧
      Fin.removeNth (1 : Fin 2) ![u, v] = ![u] := by
    constructor <;> (funext j; fin_cases j; rfl)
  have hF := congrArg (fun T : TangentSpace I x [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
    T ![u, v]) (hA x)
  simp only [Connection.curvature, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one, ContinuousLinearMap.mul_apply',
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hF ⊢
  have hdd : Manifold.extDeriv I g.differentialForm = 0 :=
    Manifold.extDeriv_extDeriv ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 g.smooth')
  have hη : Manifold.extDeriv I (g.actNumerator A) x ![u, v] =
      A x ![v] * g.differentialForm x ![u] - A x ![u] * g.differentialForm x ![v] +
        Manifold.extDeriv I A.toFun x ![u, v] * g x := by
    rw [GaugeTransformation.actNumerator, Manifold.extDeriv_add
      (Manifold.IsSmoothForm.bilinear_comp _ g.smooth' A.smooth')
      g.isSmoothForm_differentialForm, hdd, add_zero,
      Manifold.extDeriv_bilinear_comp_apply _ (g.smooth'.mdifferentiableAt (by simp))
        (A.smooth'.differentiableWithinAt x), Fin.sum_univ_two, hrem.1, hrem.2,
      GaugeTransformation.differentialForm_apply, GaugeTransformation.differentialForm_apply]
    simp [sub_eq_add_neg]
  have hd : Manifold.extDeriv I (g.act A).toFun x ![u, v] =
      g.invSL.differentialForm x ![u] * g.actNumerator A x ![v] -
        g.invSL.differentialForm x ![v] * g.actNumerator A x ![u] +
        (g x).adjugate * Manifold.extDeriv I (g.actNumerator A) x ![u, v] := by
    show Manifold.extDeriv I (fun y => ((ContinuousLinearMap.mul ℝ _) (g.invSL y))
      |>.compContinuousAlternatingMap (g.actNumerator A y)) x ![u, v] = _
    rw [Manifold.extDeriv_bilinear_comp_apply _ (g.invSL.smooth'.mdifferentiableAt (by simp))
        ((g.isSmoothForm_actNumerator A).differentiableWithinAt x), Fin.sum_univ_two, hrem.1,
      hrem.2, GaugeTransformation.differentialForm_apply,
      GaugeTransformation.differentialForm_apply]
    simp [sub_eq_add_neg]
  have hN : ∀ t, g.actNumerator A x ![t] = A x ![t] * g x + g.differentialForm x ![t] :=
    fun t => rfl
  have hB : ∀ t, g.act A x ![t] = (g x).adjugate * (A x ![t] * g x + g.differentialForm x ![t]) :=
    fun t => rfl
  rw [hd, hη, g.differentialForm_invSL, g.differentialForm_invSL, hN, hN, hB, hB]
  have hF' := eq_neg_of_add_eq_zero_left hF
  rw [hF']
  have h1 := g.mul_adjugate_self x
  generalize (g x).adjugate = h at h1 ⊢
  generalize g.differentialForm x ![u] = P
  generalize g.differentialForm x ![v] = Q
  generalize A x ![u] = p
  generalize A x ![v] = q
  generalize g x = c at h1 ⊢
  have key : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      h * (X * c) * (h * Y) = h * (X * Y) := fun X Y => by
    rw [mul_assoc h (X * c), mul_assoc X, ← mul_assoc c h, h1, one_mul]
  calc _ = -(h * P * h * (q * c + Q)) + h * Q * h * (p * c + P) +
        (h * (q * P - p * Q) + h * (-(p * q - q * p) * c)) +
        (h * (p * c) * (h * (q * c + Q)) + h * P * h * (q * c + Q) -
          (h * (q * c) * (h * (p * c + P)) + h * Q * h * (p * c + P))) := by noncomm_ring
    _ = 0 := by rw [key, key]; noncomm_ring

theorem GaugeTransformation.isFlat_maurerCartan
    (g : GaugeTransformation I M (specialLinearMker n)) : g.maurerCartan.IsFlat := by
  refine Connection.IsFlat.act (fun x => ?_) g
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [show w = ![w 0, w 1] by funext i; fin_cases i <;> rfl]
  have h := Manifold.extDeriv_smul (I := I) (0 : ℝ) (Connection.trivial I M
    (specialLinearMker n)).toFun
  simp only [zero_smul] at h
  simp [Connection.curvature, Connection.trivial, Manifold.wedgeOne_apply_one, h]

/-- The two-form `trace (A ∧ C)`. -/
def Connection.pairForm (A C : Connection I M (specialLinearMker n)) :
    (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ :=
  Manifold.wedgeOne I (mulForm (traceCLM n)) A.toFun C.toFun

theorem Connection.pairForm_apply (A C : Connection I M (specialLinearMker n)) (x : M)
    (u v : TangentSpace I x) :
    A.pairForm C x ![u, v] = (A x ![u] * C x ![v]).trace - (A x ![v] * C x ![u]).trace := by
  rw [Connection.pairForm, Manifold.wedgeOne_apply_one]
  rfl

/-- **The transformation law of the cubic form.** For flat `A` and `C = g d(g⁻¹)`, the cubic form
of `g⁻¹ A g + g⁻¹ dg` is that of `A` plus that of `g⁻¹ dg` plus `3 d trace (A ∧ C)`. -/
theorem Connection.IsFlat.cubicFormOf_act {A : Connection I M (specialLinearMker n)}
    (hA : A.IsFlat) (g : GaugeTransformation I M (specialLinearMker n)) :
    (g.act A).cubicFormOf (traceCLM n) = A.cubicFormOf (traceCLM n) +
      g.maurerCartan.cubicFormOf (traceCLM n) +
        (3 : ℝ) • Manifold.extDeriv I (A.pairForm g.invSL.maurerCartan) := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [eq_vecCons_three v]
  set C := g.invSL.maurerCartan with hC
  have hC0 := g.invSL.isFlat_maurerCartan
  rw [← hC] at hC0
  have hd : ∀ (D : Connection I M (specialLinearMker n)), D.IsFlat → ∀ a b,
      Manifold.extDeriv I D.toFun x ![a, b] = -(D x ![a] * D x ![b] - D x ![b] * D x ![a]) := by
    intro D hD a b
    have h := congrArg (fun T : TangentSpace I x [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ =>
      T ![a, b]) (hD x)
    simp only [Connection.curvature, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      Manifold.wedgeOne_apply_one, ContinuousLinearMap.mul_apply',
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h
  have hθ : ∀ a, g.maurerCartan x ![a] = -((g x).adjugate * C x ![a] * g x) := fun a => by
    rw [GaugeTransformation.maurerCartan, g.act_apply_eq_conj_sub, ← hC]
    simp [Connection.trivial]
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, Connection.cubicFormOf_apply traceCLM_mul_comm,
    g.act_apply_eq_conj_sub, ← hC, hθ]
  rw [Connection.pairForm, Manifold.extDeriv_wedgeOne_apply_one _ A.smooth' C.smooth',
    hd A hA, hd A hA, hd A hA, hd C hC0, hd C hC0, hd C hC0]
  simp only [mulForm_apply]
  have h1 := g.mul_adjugate_self x
  generalize (g x).adjugate = h at h1 ⊢
  generalize g x = c at h1 ⊢
  have conj : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, h * X * c * (h * Y * c) = h * (X * Y) * c :=
    fun X Y => by
      rw [← mul_assoc, ← mul_assoc (h * X * c), mul_assoc (h * X), h1, mul_one, mul_assoc h X Y]
  have ct : ∀ X : Matrix (Fin n) (Fin n) ℂ, traceCLM n (h * X * c) = traceCLM n X := fun X => by
    rw [traceCLM_mul_comm, ← mul_assoc, h1, one_mul]
  have cyc : ∀ X Y Z : Matrix (Fin n) (Fin n) ℂ,
      traceCLM n (X * (Y * Z)) = traceCLM n (Y * (Z * X)) := fun X Y Z => by
    rw [traceCLM_mul_comm, mul_assoc]
  generalize A x ![v 0] = a₁
  generalize A x ![v 1] = a₂
  generalize A x ![v 2] = a₃
  generalize C x ![v 0] = c₁
  generalize C x ![v 1] = c₂
  generalize C x ![v 2] = c₃
  simp only [conj, ← mul_sub, ← sub_mul, mul_neg, neg_mul, neg_neg, map_neg, ct]
  simp only [mul_sub, sub_mul, map_sub, mul_assoc]
  have cyc' : ∀ X Y Z : Matrix (Fin n) (Fin n) ℂ,
      traceCLM n (X * (Y * Z)) = traceCLM n (Z * (X * Y)) := fun X Y Z => (cyc _ _ _).symm
  rw [cyc' a₂ a₃ c₁, cyc' a₃ a₂ c₁, cyc a₂ a₁ c₃, cyc a₃ a₁ c₂, cyc a₂ c₁ c₃, cyc' a₂ c₃ c₁,
    cyc a₃ c₁ c₂, cyc' a₃ c₂ c₁]
  module

end Gauge

end
