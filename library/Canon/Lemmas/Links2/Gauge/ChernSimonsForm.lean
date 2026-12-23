/-
The three-form of a trace functional and the Chern–Simons forms of the library.
-/
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Canon.Gauge.ChernSimons
import Canon.Geometry.Manifold.ChernSimons.Action
import Canon.Lemmas.Gauge.ChernSimons.Form
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Published2.ChernWeil

/-!
# The form of a trace functional is the Chern–Simons form

`Gauge.Connection.csFormOf` is the three-form `τ (A ∧ dA + κ A ∧ A ∧ A)` of a connection.  For
the trace and `κ = 2 / 3` it is the form whose integral is the functional `Gauge.chernSimons`
(`Published2.Links.Gauge.chernSimons_eq_integral_csFormOf`).  On a three-manifold it is the form
`ChernSimons.csForm` of the same connection, written in the generators of a real form
(`Published2.Links.Gauge.csFormOf_eq_csForm`), and every connection of matrices has generators in
which it can be written (`Published2.Links.Gauge.exists_gaugeField`).  So `ChernSimons.csForm` is
the form `Published2.ChernWeil.chernSimonsForm` of the trace of matrices
(`Published2.Links.Gauge.chernSimonsForm_eq_csForm`).
-/

open Set Filter
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace Published2.Links.Gauge

/-- The trace of a complex `n × n` matrix, as a continuous real-linear map. -/
abbrev traceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℝ ℂ)

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The Chern–Simons functional of a connection is the integral, divided by `8 π²`, of the form
`τ (A ∧ dA + κ A ∧ A ∧ A)` for the trace and `κ = 2 / 3`. -/
theorem chernSimons_eq_integral_csFormOf (o : Manifold.Orientation I M)
    (A : Gauge.Connection I M G) :
    Gauge.chernSimons o A =
      1 / (8 * Real.pi ^ 2) * Manifold.integral I o (A.csFormOf (traceCLM n) (2 / 3)) :=
  rfl

end Functional

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The one-form with vector values given by linear maps on the tangent spaces. -/
def oneForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (β : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] V) (x : M) :
    TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) V (0 : Fin 1) (β x)

/-- Near the coordinates of `x`, the derivative of the inverse of the chart at `x` is the change
of coordinates of tangent vectors. -/
theorem mfderiv_symm_eq (x : M) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x).target) :
    mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm z =
      tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm z)
        ((extChartAt (𝓡 3) x).symm z) := by
  have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) (M := M)
    (x₀ := x) (x := (extChartAt (𝓡 3) x).symm z)
    (by rw [← extChartAt_source (I := 𝓡 3)]; exact (extChartAt (𝓡 3) x).map_target hz)
  rw [(extChartAt (𝓡 3) x).right_inv hz, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact h

/-- The exterior derivatives of a one-form agree. -/
theorem extDeriv_oneForm (β : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (x : M)
    (v z : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) (oneForm β) x ![v, z] = ChernSimons.dForm β x v z := by
  have h : Manifold.formInChartB (𝓡 3) x (oneForm β) =ᶠ[𝓝 (extChartAt (𝓡 3) x x)]
      fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ι → ℝ)
        (0 : Fin 1) (β ((extChartAt (𝓡 3) x).symm y) ∘L
          mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) x] with y hy
    rw [mfderiv_symm_eq x hy]
    rfl
  unfold ChernSimons.dForm Manifold.extDeriv
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ, h.extDeriv_eq]
  rfl

/-- A one-form which is smooth as a map on the tangent bundle is a smooth form. -/
theorem isSmoothForm_oneForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] V}
    (hβ : ContMDiff (𝓡 3).tangent 𝓘(ℝ, V) ∞ fun v : TangentBundle (𝓡 3) M ↦ β v.1 v.2) :
    Manifold.IsSmoothForm (𝓡 3) (oneForm β) := by
  intro x₀
  have hT : IsOpen (extChartAt (𝓡 3) x₀).target := isOpen_extChartAt_target x₀
  have h1 : ContDiffOn ℝ ∞ (fun z ↦ β ((extChartAt (𝓡 3) x₀).symm z) ∘L
      tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
        ((extChartAt (𝓡 3) x₀).symm z)) (extChartAt (𝓡 3) x₀).target := by
    rw [contDiffOn_clm_apply]
    intro w
    have h0 : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun z : EuclideanSpace ℝ (Fin 3) ↦
        (⟨z, w⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have h2 := ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) x₀).contMDiffOn_tangentMapWithin
      (m := ∞) le_rfl hT.uniqueMDiffOn).comp h0.contMDiffOn fun z hz ↦ hz
    refine contMDiffOn_iff_contDiffOn.1 ((hβ.comp_contMDiffOn h2).congr fun z hz ↦ ?_)
    rw [← mfderiv_symm_eq x₀ hz, ← mfderivWithin_of_isOpen hT hz]
    rfl
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    (F := V) (0 : Fin 1)).contDiff.comp_contDiffOn h1

/-- A smooth one-form is smooth as a map on the tangent bundle. -/
theorem contMDiff_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] V} (hη : Manifold.IsSmoothForm (𝓡 3) η) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, V) ∞ fun v : TangentBundle (𝓡 3) M ↦ η v.1 ![v.2] := by
  intro v₀
  set e := trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) (M := M)) v₀.1 with he
  have hv₀ : v₀ ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have h1 : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun v : TangentBundle (𝓡 3) M ↦ (e v).2) v₀ :=
    contMDiffAt_snd.comp v₀ (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hv₀))
  have h2 : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun v : TangentBundle (𝓡 3) M ↦ extChartAt (𝓡 3) v₀.1 v.1) v₀ :=
    (contMDiffAt_extChartAt (x := v₀.1)).comp v₀ (Bundle.contMDiffAt_proj _)
  have h3 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) V (0 : Fin 1)).symm
        (Manifold.formInChartB (𝓡 3) v₀.1 η z)) (extChartAt (𝓡 3) v₀.1 v₀.1) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := V)
      (0 : Fin 1)).symm.contDiff.contDiffAt.comp _
        ((hη v₀.1).contDiffAt (extChartAt_target_mem_nhds v₀.1))
  refine ((h3.contMDiffAt.comp v₀ h2).clm_apply h1).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hv₀] with v hv
  have hx : v.1 ∈ (extChartAt (𝓡 3) v₀.1).source := by
    rwa [extChartAt_source, ← TangentBundle.trivializationAt_baseSet (I := 𝓡 3), ← he,
      ← e.mem_source]
  have hc : ∀ w : EuclideanSpace ℝ (Fin 3), tangentCoordChange (𝓡 3) v₀.1 v.1 v.1
      (tangentCoordChange (𝓡 3) v.1 v₀.1 v.1 w) = w := fun w ↦ by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source v.1, hx⟩, mem_extChartAt_source v.1⟩,
      tangentCoordChange_self (mem_extChartAt_source v.1)]
  have h4 : (e v).2 = tangentCoordChange (𝓡 3) v.1 v₀.1 v.1 v.2 := rfl
  show η v.1 ![v.2] =
    Manifold.formInChartB (𝓡 3) v₀.1 η (extChartAt (𝓡 3) v₀.1 v.1) fun _ ↦ (e v).2
  rw [Manifold.formInChart_apply, (extChartAt (𝓡 3) v₀.1).left_inv hx, h4]
  exact congrArg (η v.1) (funext fun i ↦ by fin_cases i; exact (hc v.2).symm)

section Generators

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (tr : ChernSimons.GaugeTrace 𝔤 ι)
  (ρ : 𝔤 →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ)

/-- The matrix `c Σ r_a ρ(T_a)` of real coefficients `r`, for a realisation `ρ` of the Lie algebra
by matrices and a complex number `c`. -/
def combination (c : ℂ) : (ι → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  ∑ a, (ContinuousLinearMap.proj a).smulRight (c • ρ (tr.basis a))

theorem combination_apply (c : ℂ) (r : ι → ℝ) :
    combination tr ρ c r = ∑ a, (c * r a) • ρ (tr.basis a) := by
  simp only [combination, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_comm, mul_smul, Complex.coe_smul]

/-- The connection form `Σ A^a ρ(T_a)` of a gauge field `A`. -/
theorem toFun_eq {A' : ChernSimons.GaugeField ι M}
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : ∀ x u, η x ![u] = ∑ a, A'.coeff x u a • ρ (tr.basis a)) :
    η = (fun x ↦ (combination tr ρ 1).compContinuousAlternatingMap (oneForm A'.re x)) +
      fun x ↦ (combination tr ρ Complex.I).compContinuousAlternatingMap (oneForm A'.im x) := by
  funext x
  refine ContinuousAlternatingMap.ext_fin_one fun u ↦ ?_
  refine (hη x u).trans ?_
  show _ = combination tr ρ 1 (A'.re x u) + combination tr ρ Complex.I (A'.im x u)
  rw [combination_apply, combination_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← add_smul, one_mul]
  rfl

/-- The connection form of a smooth gauge field is smooth. -/
theorem isSmoothForm_of_isSmooth {A' : ChernSimons.GaugeField ι M} (hA' : A'.IsSmooth)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : ∀ x u, η x ![u] = ∑ a, A'.coeff x u a • ρ (tr.basis a)) :
    Manifold.IsSmoothForm (𝓡 3) η := by
  rw [toFun_eq tr ρ hη]
  exact (Manifold.IsSmoothForm.clm_comp contMDiff_const
    (isSmoothForm_oneForm hA'.contMDiff_re)).add (Manifold.IsSmoothForm.clm_comp contMDiff_const
      (isSmoothForm_oneForm hA'.contMDiff_im))

/-- The exterior derivative of the connection form. -/
theorem extDeriv_eq {A' : ChernSimons.GaugeField ι M} (hA' : A'.IsSmooth)
    {A : Gauge.Connection (𝓡 3) M G}
    (hA : ∀ x u, A x ![u] = ∑ a, A'.coeff x u a • ρ (tr.basis a)) (x : M)
    (u v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) A.toFun x ![u, v] = ∑ a, (ChernSimons.dForm A'.re x u v a +
      Complex.I * ChernSimons.dForm A'.im x u v a : ℂ) • ρ (tr.basis a) := by
  have hre := isSmoothForm_oneForm hA'.contMDiff_re
  have him := isSmoothForm_oneForm hA'.contMDiff_im
  have h : ∀ (L : (ι → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
      {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (ι → ℝ)},
      Manifold.IsSmoothForm (𝓡 3) η →
        Manifold.IsSmoothForm (𝓡 3) fun x ↦ L.compContinuousAlternatingMap (η x) :=
    fun L _ hη ↦ Manifold.IsSmoothForm.clm_comp contMDiff_const hη
  rw [toFun_eq tr ρ hA, Manifold.extDeriv_add (h _ hre) (h _ him), Pi.add_apply,
    ContinuousAlternatingMap.add_apply, Manifold.extDeriv_comp_continuousLinearMap _ hre,
    Manifold.extDeriv_comp_continuousLinearMap _ him]
  show combination tr ρ 1 (Manifold.extDeriv (𝓡 3) (oneForm A'.re) x ![u, v]) +
    combination tr ρ Complex.I (Manifold.extDeriv (𝓡 3) (oneForm A'.im) x ![u, v]) = _
  rw [extDeriv_oneForm, extDeriv_oneForm, combination_apply, combination_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← add_smul, one_mul]

/-- The trace of the product of two combinations of the generators. -/
theorem trace_mul_sum (hρ : ∀ X Y, (tr.form X Y : ℂ) = (ρ X * ρ Y).trace) (x y : ι → ℂ) :
    ((∑ a, x a • ρ (tr.basis a)) * ∑ b, y b • ρ (tr.basis b)).trace =
      ∑ a, ∑ b, (tr.form (tr.basis a) (tr.basis b) : ℂ) * (x a * y b) := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_mul_smul_comm, Matrix.trace_smul, ← hρ, smul_eq_mul, mul_comm]

/-- The trace of the product of the commutator of two combinations of the generators and a third
one. -/
theorem trace_commutator_mul_sum (hρ : ∀ X Y, (tr.form X Y : ℂ) = (ρ X * ρ Y).trace)
    (x y z : ι → ℂ) :
    (((∑ a, x a • ρ (tr.basis a)) * (∑ b, y b • ρ (tr.basis b)) -
        (∑ b, y b • ρ (tr.basis b)) * ∑ a, x a • ρ (tr.basis a)) *
      ∑ c, z c • ρ (tr.basis c)).trace =
      ∑ a, ∑ b, ∑ c, (tr.form ⁅tr.basis a, tr.basis b⁆ (tr.basis c) : ℂ) * x a * y b * z c := by
  have h : (∑ a, x a • ρ (tr.basis a)) * (∑ b, y b • ρ (tr.basis b)) -
      (∑ b, y b • ρ (tr.basis b)) * ∑ a, x a • ρ (tr.basis a) =
      ∑ a, ∑ b, (x a * y b) • ρ ⁅tr.basis a, tr.basis b⁆ := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_sub, mul_comm (y b)]
  rw [h, Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [smul_mul_smul_comm, Matrix.trace_smul, ← hρ, smul_eq_mul]
  ring

/-- **The three-forms agree.**  Let a real form be realised by complex matrices whose trace is its
trace form.  For a connection given by a smooth gauge field in its generators, the form
`trace (A ∧ dA + 2/3 A ∧ A ∧ A)` is the Chern–Simons form of the gauge field. -/
theorem csFormOf_eq_csForm (hρ : ∀ X Y, (tr.form X Y : ℂ) = (ρ X * ρ Y).trace)
    {A' : ChernSimons.GaugeField ι M} (hA' : A'.IsSmooth) {A : Gauge.Connection (𝓡 3) M G}
    (hA : ∀ x u, A x ![u] = ∑ a, A'.coeff x u a • ρ (tr.basis a)) (x : M)
    (u v z : TangentSpace (𝓡 3) x) :
    A.csFormOf (traceCLM n) (2 / 3) x ![u, v, z] = ChernSimons.csForm tr A' x u v z := by
  have h3 : (A x ![u] * (A x ![v] * A x ![z] - A x ![z] * A x ![v])).trace =
      ((A x ![u] * A x ![v] - A x ![v] * A x ![u]) * A x ![z]).trace := by
    rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub, mul_assoc,
      ← mul_assoc (A x ![u]) (A x ![z]), Matrix.trace_mul_comm (A x ![u] * A x ![z]), mul_assoc]
  have h1 := A.csFormOf_apply (τ := traceCLM n) (fun X Y ↦ Matrix.trace_mul_comm X Y) (2 / 3)
    x u v z
  have h2 : A.csFormOf (traceCLM n) (2 / 3) x ![u, v, z] =
      (A x ![u] * Manifold.extDeriv (𝓡 3) A.toFun x ![v, z]).trace -
        (A x ![v] * Manifold.extDeriv (𝓡 3) A.toFun x ![u, z]).trace +
        (A x ![z] * Manifold.extDeriv (𝓡 3) A.toFun x ![u, v]).trace +
        2 * (A x ![u] * (A x ![v] * A x ![z] - A x ![z] * A x ![v])).trace := by
    rw [h1, map_add, map_sub]
    congr 1
    rw [Complex.real_smul]
    norm_num
  rw [h2, h3, extDeriv_eq tr ρ hA' hA, extDeriv_eq tr ρ hA' hA, extDeriv_eq tr ρ hA' hA, hA, hA, hA,
    trace_mul_sum tr ρ hρ, trace_mul_sum tr ρ hρ, trace_mul_sum tr ρ hρ,
    trace_commutator_mul_sum tr ρ hρ]
  unfold ChernSimons.csForm
  congr 1
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **The Chern–Simons form of the trace of matrices.**  The form `trace (A ∧ dA + ⅔ A ∧ A ∧ A)` of
the one-form `A = Σ A^a ρ(T_a)` with values in the algebra of matrices is the Chern–Simons form of
the gauge field with the coefficients `A^a`. -/
theorem chernSimonsForm_eq_csForm (hρ : ∀ X Y, (tr.form X Y : ℂ) = (ρ X * ρ Y).trace)
    {A' : ChernSimons.GaugeField ι M} (hA' : A'.IsSmooth)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : ∀ x u, η x ![u] = ∑ a, A'.coeff x u a • ρ (tr.basis a)) (x : M)
    (u v z : TangentSpace (𝓡 3) x) :
    ChernWeil.chernSimonsForm (𝓡 3) ⟨traceCLM n, Matrix.trace_mul_comm⟩ η x ![u, v, z] =
      ChernSimons.csForm tr A' x u v z :=
  csFormOf_eq_csForm (G := ⊤) tr ρ hρ hA'
    (A := ⟨η, isSmoothForm_of_isSmooth tr ρ hA' hη, fun _ _ _ ↦ trivial⟩) hη x u v z

end Generators

/-! ### Every connection is given by a gauge field -/

/-- The inclusion of the real matrices in the complex ones, as a map of Lie algebras. -/
abbrev ofRealMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ :=
  ((Algebra.ofId ℝ ℂ).mapMatrix (m := Fin n)).toLieHom

theorem ofRealMatrix_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ofRealMatrix n X i j = (X i j : ℂ) :=
  rfl

/-- The real matrices have generators that make the trace of a product the trace form of a real
form. -/
theorem exists_gaugeTrace (n : ℕ) : ∃ (m : ℕ)
    (tr : ChernSimons.GaugeTrace (Matrix (Fin n) (Fin n) ℝ) (Fin m)),
    ∀ X Y, (tr.form X Y : ℂ) = (ofRealMatrix n X * ofRealMatrix n Y).trace := by
  let B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    (LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).compr₂ (Matrix.traceLinearMap (Fin n) ℝ ℝ)
  have hB : ∀ X Y, B X Y = (X * Y).trace := fun _ _ ↦ rfl
  have hS : LinearMap.IsSymm B := ⟨fun X Y ↦ Matrix.trace_mul_comm X Y⟩
  have hN : LinearMap.SeparatingLeft B := fun X hX ↦
    Matrix.ext_iff_trace_mul_right.2 fun Y ↦ by rw [← hB, hX, zero_mul, Matrix.trace_zero]
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hS
  have h0 : ∀ a, B (v a) (v a) ≠ 0 := fun a ↦ hv.not_isOrtho_basis_self_of_separatingLeft hN a
  have hu : ∀ a, IsUnit (√|B (v a) (v a)|)⁻¹ := fun a ↦
    (inv_ne_zero (Real.sqrt_ne_zero'.2 (abs_pos.2 (h0 a)))).isUnit
  have hT : ∀ a b, B (v.isUnitSMul hu a) (v.isUnitSMul hu b) =
      (√|B (v a) (v a)|)⁻¹ * (√|B (v b) (v b)|)⁻¹ * B (v a) (v b) := fun a b ↦ by
    rw [Module.Basis.isUnitSMul_apply, Module.Basis.isUnitSMul_apply, map_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_assoc]
  have hform : ∀ X Y, (B X Y : ℂ) = (ofRealMatrix n X * ofRealMatrix n Y).trace := fun X Y ↦ by
    rw [hB, Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.mul_apply,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_mul _ _
  refine ⟨_, ⟨B, v.isUnitSMul hu, ⟨n, ofRealMatrix n, ?_, hform⟩, fun a ↦ ?_, fun a b hab ↦ ?_⟩,
    hform⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hli := Fintype.linearIndependent_iff.1 (v.isUnitSMul hu).linearIndependent
    have hre := hli (fun a ↦ (c a).re) (by
      ext i j
      have := congrArg Complex.re (congrFun (congrFun hc i) j)
      simpa [Matrix.sum_apply, ofRealMatrix_apply] using this)
    have him := hli (fun a ↦ (c a).im) (by
      ext i j
      have := congrArg Complex.im (congrFun (congrFun hc i) j)
      simpa [Matrix.sum_apply, ofRealMatrix_apply] using this)
    exact fun a ↦ Complex.ext (hre a) (him a)
  · rw [hT, ← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]
    rcases abs_choice (B (v a) (v a)) with h | h <;> rw [h]
    · exact Or.inl (inv_mul_cancel₀ (h0 a))
    · right
      rw [inv_neg, neg_mul, inv_mul_cancel₀ (h0 a)]
  · exact (hT a b).trans (by rw [show B (v a) (v b) = 0 from hv hab, mul_zero])
/-- **Every connection of matrices on a three-manifold is a gauge field.**  Its form
`trace (A ∧ dA + 2/3 A ∧ A ∧ A)` is the Chern–Simons form of a smooth gauge field in generators of
the real matrices. -/
theorem exists_gaugeField {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (A : Gauge.Connection (𝓡 3) M G) : ∃ (m : ℕ)
    (tr : ChernSimons.GaugeTrace (Matrix (Fin n) (Fin n) ℝ) (Fin m))
    (A' : ChernSimons.GaugeField (Fin m) M), A'.IsSmooth ∧
      (∀ x u, A x ![u] = ∑ a, A'.coeff x u a • (tr.basis a).map Complex.ofReal) ∧
      ∀ x u v z,
        A.csFormOf (traceCLM n) (2 / 3) x ![u, v, z] = ChernSimons.csForm tr A' x u v z := by
  obtain ⟨m, tr, htr⟩ := exists_gaugeTrace n
  let re : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := Complex.reLm.mapMatrix
  let im : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := Complex.imLm.mapMatrix
  let r : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap (tr.basis.equivFun.toLinearMap ∘ₗ re)
  let i : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin m → ℝ) :=
    LinearMap.toContinuousLinearMap (tr.basis.equivFun.toLinearMap ∘ₗ im)
  let A' : ChernSimons.GaugeField (Fin m) M :=
    { re := fun x ↦ r ∘L (ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm (A x)
      im := fun x ↦ i ∘L (ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)).symm (A x) }
  have hu : ∀ {x : M} (u : TangentSpace (𝓡 3) x), (fun _ : Fin 1 ↦ u) = ![u] := fun u ↦
    funext fun j ↦ by fin_cases j; rfl
  have hr : ∀ x u, A'.re x u = r (A x ![u]) := fun x u ↦ congrArg (fun w ↦ r (A x w)) (hu u)
  have hi : ∀ x u, A'.im x u = i (A x ![u]) := fun x u ↦ congrArg (fun w ↦ i (A x w)) (hu u)
  have hs : A'.IsSmooth :=
    ⟨(r.contMDiff.comp (contMDiff_apply A.smooth')).congr fun v ↦ hr v.1 v.2,
      (i.contMDiff.comp (contMDiff_apply A.smooth')).congr fun v ↦ hi v.1 v.2⟩
  have hA : ∀ x u, A x ![u] = ∑ a, A'.coeff x u a • ofRealMatrix n (tr.basis a) := fun x u ↦ by
    have h : ∀ (X : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n),
        ∑ a, (tr.basis.equivFun X a : ℂ) * (tr.basis a j k : ℂ) = (X j k : ℂ) := fun X j k ↦ by
      have h1 := congrFun (congrFun (tr.basis.sum_equivFun X) j) k
      rw [← h1, Matrix.sum_apply, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (Complex.ofReal_mul _ _).symm
    ext j k
    rw [Matrix.sum_apply, ← Complex.re_add_im (A x ![u] j k)]
    have h1 := h (re (A x ![u])) j k
    have h2 := h (im (A x ![u])) j k
    refine (congrArg₂ (fun p q : ℂ ↦ p + q * Complex.I) h1.symm h2.symm).trans ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.smul_apply, ChernSimons.GaugeField.coeff, hr, hi, ofRealMatrix_apply, smul_eq_mul]
    show _ = (((tr.basis.equivFun (re (A x ![u])) a : ℝ) : ℂ) + Complex.I *
      ((tr.basis.equivFun (im (A x ![u])) a : ℝ) : ℂ)) * _
    ring
  exact ⟨m, tr, A', hs, hA, fun x u v z ↦ csFormOf_eq_csForm tr (ofRealMatrix n) htr hs hA x u v z⟩

end Published2.Links.Gauge
