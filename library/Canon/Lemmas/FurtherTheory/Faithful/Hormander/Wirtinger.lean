import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The derivatives of type `(1, 0)` and `(0, 1)` along a vector

For a map `f` between complex vector spaces and a vector `e` these are
`∂ₑ f = (D f(e) - √-1 D f(√-1 e)) / 2` and `∂̄ₑ f = (D f(e) + √-1 D f(√-1 e)) / 2`. Both are of the
form `(D f(e) + c D f(√-1 e)) / 2`, and the rules of calculus are proved for any `c`.

## Main definitions

* `FurtherTheory.Faithful.dHol`, `FurtherTheory.Faithful.dBar`: the two derivatives.

## Main results

* `FurtherTheory.Faithful.wirtinger_comp`: the chain rule for holomorphic maps.
* `FurtherTheory.Faithful.wirtinger_comm`: the derivatives commute.
* `FurtherTheory.Faithful.dHol_eq_sum`, `FurtherTheory.Faithful.dBar_eq_sum`: coordinates.
* `FurtherTheory.Faithful.integral_mul_wirtinger`: integration by parts.
-/

open MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The derivative `(D f(e) + c D f(√-1 e)) / 2` of `f`. -/
def wirtinger (c : ℂ) (e : E) (f : E → F) (z : E) : F :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f z e + c • fderiv ℝ f z (Complex.I • e))

/-- The derivative `∂ₑ f` of type `(1, 0)` along the vector `e`. -/
abbrev dHol (e : E) (f : E → F) (z : E) : F := wirtinger (-Complex.I) e f z

/-- The derivative `∂̄ₑ f` of type `(0, 1)` along the vector `e`. -/
abbrev dBar (e : E) (f : E → F) (z : E) : F := wirtinger Complex.I e f z

variable {c c' : ℂ} {e e' : E} {f f' : E → F} {u u' : E → ℂ} {z : E}

/-- The derivatives of a smooth function are smooth. -/
theorem contDiffAt_wirtinger (hf : ContDiffAt ℝ ∞ f z) (c : ℂ) (e : E) :
    ContDiffAt ℝ ∞ (wirtinger c e f) z :=
  have h := fun v : E =>
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const (g := fun _ => v)
  ((h e).add ((h _).const_smul c)).const_smul (2 : ℂ)⁻¹

/-- Where two functions agree near a point, so do their derivatives. -/
theorem wirtinger_congr (h : f =ᶠ[nhds z] f') : wirtinger c e f z = wirtinger c e f' z := by
  rw [wirtinger, wirtinger, h.fderiv_eq]

/-- The derivatives vanish outside the support. -/
theorem tsupport_wirtinger_subset (c : ℂ) (e : E) (f : E → F) :
    tsupport (wirtinger c e f) ⊆ tsupport f :=
  closure_minimal (fun z hz => by_contra fun h => hz <| by
    rw [wirtinger_congr (f' := fun _ => 0) (notMem_tsupport_iff_eventuallyEq.1 h)]
    simp [wirtinger]) (isClosed_tsupport f)

/-- Conjugation exchanges the two types of derivative. -/
theorem wirtinger_conj (c : ℂ) (e : E) (u : E → ℂ) (z : E) :
    wirtinger c e (fun y => conj (u y)) z = conj (wirtinger (conj c) e u z) := by
  have h : fderiv ℝ (fun y => conj (u y)) z =
      Complex.conjCLE.toContinuousLinearMap ∘L fderiv ℝ u z := Complex.conjCLE.comp_fderiv
  simp only [wirtinger, h]
  simp [Complex.conj_ofNat]

/-- Complex linear maps commute with the derivatives. -/
theorem wirtinger_clm_comp (L : F →L[ℂ] G) (hf : DifferentiableAt ℝ f z) :
    wirtinger c e (fun y => L (f y)) z = L (wirtinger c e f z) := by
  have h : HasFDerivAt (fun y => L (f y)) ((L.restrictScalars ℝ) ∘L fderiv ℝ f z) z :=
    (L.restrictScalars ℝ).hasFDerivAt.comp z hf.hasFDerivAt
  simp only [wirtinger, h.fderiv]
  simp

/-- The derivative of a constant multiple. -/
theorem wirtinger_const_smul (a : ℂ) (hf : DifferentiableAt ℝ f z) :
    wirtinger c e (fun y => a • f y) z = a • wirtinger c e f z :=
  wirtinger_clm_comp (a • ContinuousLinearMap.id ℂ F) hf

/-- The chain rule for a holomorphic change of variables. -/
theorem wirtinger_comp {h : F → G} {τ : E → F} (hh : DifferentiableAt ℝ h (τ z))
    (hτ : DifferentiableAt ℂ τ z) (c : ℂ) (e : E) :
    wirtinger c e (fun y => h (τ y)) z = wirtinger c (fderiv ℂ τ z e) h (τ z) := by
  have h1 : fderiv ℝ (fun y => h (τ y)) z = (fderiv ℝ h (τ z)).comp (fderiv ℝ τ z) :=
    fderiv_comp z hh (hτ.restrictScalars ℝ)
  simp only [wirtinger, h1, ContinuousLinearMap.comp_apply, hτ.fderiv_restrictScalars ℝ,
    ContinuousLinearMap.coe_restrictScalars', map_smul]

/-- A holomorphic function has no derivative of type `(0, 1)`. -/
theorem dBar_eq_zero (hf : DifferentiableAt ℂ f z) (e : E) : dBar e f z = 0 := by
  rw [dBar, wirtinger, hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_smul, Complex.I_mul_I]
  simp

/-- The derivative of type `(0, 1)` commutes with a holomorphic family of linear maps. -/
theorem dBar_clm_apply {A : E → F →L[ℂ] G} (hA : DifferentiableAt ℂ A z)
    (hf : DifferentiableAt ℝ f z) (e : E) : dBar e (fun y => A y (f y)) z = A z (dBar e f z) := by
  have h := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := F) (F := G)).hasFDerivAt
    (A z, f z)).restrictScalars ℝ
  have h1 := h.comp z ((hA.hasFDerivAt.restrictScalars ℝ).prodMk hf.hasFDerivAt)
  have h2 : ∀ v, fderiv ℝ (fun y => A y (f y)) z v =
      A z (fderiv ℝ f z v) + fderiv ℂ A z v (f z) := fun v =>
    congrArg (fun T : E →L[ℝ] G => T v) h1.fderiv
  rw [dBar, wirtinger, h2, h2, (fderiv ℂ A z).map_smul, smul_apply, smul_add Complex.I,
    smul_smul Complex.I Complex.I, Complex.I_mul_I, dBar, wirtinger, (A z).map_smul, map_add,
    (A z).map_smul]
  module

/-- The derivative of type `(1, 0)` of a holomorphic function is its complex derivative. -/
theorem dHol_eq_fderiv (hf : DifferentiableAt ℂ f z) (e : E) : dHol e f z = fderiv ℂ f z e := by
  rw [dHol, wirtinger, hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_smul, neg_mul,
    Complex.I_mul_I]
  module

/-- The product rule. -/
theorem wirtinger_smul (hu : DifferentiableAt ℝ u z) (hf : DifferentiableAt ℝ f z) :
    wirtinger c e (fun y => u y • f y) z =
      wirtinger c e u z • f z + u z • wirtinger c e f z := by
  have h := hu.hasFDerivAt.fun_smul hf.hasFDerivAt
  simp only [wirtinger, h.fderiv, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  module

/-- The product rule for complex functions. -/
theorem wirtinger_mul (hu : DifferentiableAt ℝ u z) (hu' : DifferentiableAt ℝ u' z) :
    wirtinger c e (fun y => u y * u' y) z =
      wirtinger c e u z * u' z + u z * wirtinger c e u' z :=
  wirtinger_smul hu hu'

/-- The derivative of a sum. -/
theorem wirtinger_add (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ f' z) :
    wirtinger c e (fun y => f y + f' y) z = wirtinger c e f z + wirtinger c e f' z := by
  simp only [wirtinger, fderiv_fun_add hf hf', add_apply]
  module

/-- The derivative of a difference. -/
theorem wirtinger_sub (hf : DifferentiableAt ℝ f z) (hf' : DifferentiableAt ℝ f' z) :
    wirtinger c e (fun y => f y - f' y) z = wirtinger c e f z - wirtinger c e f' z := by
  simp only [wirtinger, fderiv_fun_sub hf hf', sub_apply]
  module

/-- The derivative of a finite sum. -/
theorem wirtinger_sum {ι : Type*} {s : Finset ι} {f : ι → E → F}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    wirtinger c e (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, wirtinger c e (f i) z := by
  simp only [wirtinger, fderiv_fun_sum hf, sum_apply, Finset.smul_sum,
    ← Finset.sum_add_distrib]

/-- All these derivatives commute on smooth functions. -/
theorem wirtinger_comm (hf : ContDiffAt ℝ ∞ f z) (c c' : ℂ) (e e' : E) :
    wirtinger c e (wirtinger c' e' f) z = wirtinger c' e' (wirtinger c e f) z := by
  have hd : ∀ v : E, DifferentiableAt ℝ (fun y => fderiv ℝ f y v) z := fun v =>
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      (g := fun _ => v)).differentiableAt (by simp)
  have hs : ∀ v w : E, fderiv ℝ (fun y => fderiv ℝ f y v) z w =
      fderiv ℝ (fun y => fderiv ℝ f y w) z v := fun v w => by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have h2 := hf.isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    rw [fderiv_clm_apply h1 (differentiableAt_const _),
      fderiv_clm_apply h1 (differentiableAt_const _)]
    simpa using h2 w v
  have key : ∀ (a : ℂ) (v w : E), fderiv ℝ (wirtinger a v f) z w =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fun y => fderiv ℝ f y v) z w +
        a • fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • v)) z w) := fun a v w => by
    have h : HasFDerivAt (wirtinger a v f) ((2 : ℂ)⁻¹ • (fderiv ℝ (fun y => fderiv ℝ f y v) z +
        a • fderiv ℝ (fun y => fderiv ℝ f y (Complex.I • v)) z)) z :=
      ((hd v).hasFDerivAt.fun_add ((hd _).hasFDerivAt.const_smul a)).const_smul (2 : ℂ)⁻¹
    rw [h.fderiv]
    rfl
  rw [wirtinger, wirtinger, key, key, key, key, hs e', hs e', hs (Complex.I • e'),
    hs (Complex.I • e')]
  module

/-- The real derivative along a complex multiple of a vector. -/
theorem fderiv_complex_smul (a : ℂ) (e : E) (f : E → F) (z : E) : fderiv ℝ f z (a • e) =
    (a.re : ℂ) • fderiv ℝ f z e + (a.im : ℂ) • fderiv ℝ f z (Complex.I • e) := by
  have h : a • e = a.re • e + a.im • Complex.I • e := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [h, map_add, map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]

/-- The derivative of type `(1, 0)` is complex linear in the vector. -/
theorem dHol_smul (a : ℂ) (e : E) (f : E → F) (z : E) : dHol (a • e) f z = a • dHol e f z := by
  have h : a • dHol e f z = ((a.re : ℂ) + (a.im : ℂ) * Complex.I) • dHol e f z := by
    rw [Complex.re_add_im]
  rw [h, dHol, dHol, wirtinger, wirtinger, smul_comm Complex.I a e, fderiv_complex_smul a,
    fderiv_complex_smul a, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul, map_neg]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]
  ring

/-- The derivative of type `(0, 1)` is conjugate linear in the vector. -/
theorem dBar_smul (a : ℂ) (e : E) (f : E → F) (z : E) :
    dBar (a • e) f z = conj a • dBar e f z := by
  have h : conj a • dBar e f z = ((a.re : ℂ) - (a.im : ℂ) * Complex.I) • dBar e f z := by
    rw [← Complex.re_add_im (conj a)]
    simp [sub_eq_add_neg]
  rw [h, dBar, dBar, wirtinger, wirtinger, smul_comm Complex.I a e, fderiv_complex_smul a,
    fderiv_complex_smul a, smul_smul Complex.I, Complex.I_mul_I, neg_one_smul, map_neg]
  match_scalars <;> ring_nf
  simp only [Complex.I_sq]
  ring

/-- The derivatives are additive in the vector. -/
theorem wirtinger_vector_sum {κ : Type*} (c : ℂ) (s : Finset κ) (e : κ → E) (f : E → F) (z : E) :
    wirtinger c (∑ i ∈ s, e i) f z = ∑ i ∈ s, wirtinger c (e i) f z := by
  simp only [wirtinger, Finset.smul_sum, map_sum, Finset.sum_add_distrib, smul_add]

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of type `(1, 0)` in coordinates. -/
theorem dHol_eq_sum (e : ι → ℂ) (f : (ι → ℂ) → F) (z : ι → ℂ) :
    dHol e f z = ∑ b, e b • dHol (Pi.single b 1) f z := by
  conv_lhs => rw [pi_eq_sum_univ' e, dHol, wirtinger_vector_sum]
  exact Finset.sum_congr rfl fun b _ => dHol_smul _ _ _ _

/-- The derivative of type `(0, 1)` in coordinates. -/
theorem dBar_eq_sum (e : ι → ℂ) (f : (ι → ℂ) → F) (z : ι → ℂ) :
    dBar e f z = ∑ b, conj (e b) • dBar (Pi.single b 1) f z := by
  conv_lhs => rw [pi_eq_sum_univ' e, dBar, wirtinger_vector_sum]
  exact Finset.sum_congr rfl fun b _ => dBar_smul _ _ _ _

end Coordinates

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

omit [NormedSpace ℂ E] in
/-- The product of a continuous function with compact support and a function that is continuous near
the support is integrable. -/
theorem integrable_mul_of_continuousAt [IsFiniteMeasureOnCompacts μ] (hu : Continuous u)
    (h : HasCompactSupport u) (hu' : ∀ z ∈ tsupport u, ContinuousAt u' z) :
    Integrable (fun z => u z * u' z) μ :=
  (continuous_of_tsupport fun z hz => hu.continuousAt.mul
    (hu' z (tsupport_mul_subset_left hz))).integrable_of_hasCompactSupport h.mul_right

/-- **Integration by parts**: for a smooth function `u` with compact support and a function that is
smooth near the support of `u`. -/
theorem integral_mul_wirtinger [FiniteDimensional ℂ E] [μ.IsAddHaarMeasure] (hu : ContDiff ℝ ∞ u)
    (h : HasCompactSupport u) (hu' : ∀ z ∈ tsupport u, ContDiffAt ℝ ∞ u' z) :
    ∫ z, u z * wirtinger c e u' z ∂μ = -∫ z, wirtinger c e u z * u' z ∂μ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hparts : ∀ v : E, Integrable (fun z => fderiv ℝ u z v * u' z) μ ∧
      Integrable (fun z => u z * fderiv ℝ u' z v) μ ∧
      ∫ z, u z * fderiv ℝ u' z v ∂μ = -∫ z, fderiv ℝ u z v * u' z ∂μ := fun v => by
    have h1 : Integrable (fun z => fderiv ℝ u z v * u' z) μ := integrable_mul_of_continuousAt μ
      ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const (g := fun _ => v)).continuous
      (h.fderiv_apply ℝ v) fun z hz => (hu' z (tsupport_fderiv_apply_subset ℝ v hz)).continuousAt
    have h2 : Integrable (fun z => u z * fderiv ℝ u' z v) μ :=
      integrable_mul_of_continuousAt μ hu.continuous h fun z hz =>
        (((hu' z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
          (g := fun _ => v)).continuousAt
    exact ⟨h1, h2, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2
      (integrable_mul_of_continuousAt μ hu.continuous h fun z hz => (hu' z hz).continuousAt)
      (fun x _ => hu.differentiable (by simp) x)
      fun x hx => (hu' x hx).differentiableAt (by simp)⟩
  have e1 : ∀ z, u z * wirtinger c e u' z =
      (2 : ℂ)⁻¹ * (u z * fderiv ℝ u' z e) +
        c / 2 * (u z * fderiv ℝ u' z (Complex.I • e)) := fun z => by
    simp only [wirtinger, smul_eq_mul]; ring
  have e2 : ∀ z, wirtinger c e u z * u' z =
      (2 : ℂ)⁻¹ * (fderiv ℝ u z e * u' z) +
        c / 2 * (fderiv ℝ u z (Complex.I • e) * u' z) := fun z => by
    simp only [wirtinger, smul_eq_mul]; ring
  simp only [e1, e2]
  rw [integral_add ((hparts e).2.1.const_mul _) ((hparts _).2.1.const_mul _),
    integral_add ((hparts e).1.const_mul _) ((hparts _).1.const_mul _)]
  simp only [integral_const_mul, (hparts _).2.2]
  ring

end FurtherTheory.Faithful
