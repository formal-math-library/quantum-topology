/-
Integration by parts against antisymmetric fields without divergence.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral

/-!
# Closed bivector fields

On an oriented Riemannian manifold of dimension `n` the closed forms of degree `n - 2` correspond to
the antisymmetric fields `β i j` without divergence.  The integral of the exterior product of such a
form with `⟪θ, d_A a⟫` is minus that with `⟪d_A θ ∧ a⟫`.

## Main definition

* `FurtherProofs.InstantonKnot.IsClosedBivector`: antisymmetric fields without divergence.

## Main results

* `FurtherProofs.InstantonKnot.IsClosedBivector.integral_covExtDeriv`: integration by parts.
* `FurtherProofs.InstantonKnot.IsClosedBivector.fderiv_integral`: the derivative of the integral
  of the pairing with a family of forms with two indices.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The antisymmetric field `β` is smooth with compact support and has no divergence. -/
structure IsClosedBivector (T : MetricFrame I M n)
    (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) : Prop where
  isSmooth : (MetricBundle.trivial T ℝ).forms.forms.IsSmooth β
  hasCompactSupport : HasCompactSupport β
  swap (x : M) (i j : Fin n) : β x j i = -β x i j
  divergence_eq_zero (x : M) : (MetricBundle.trivial T ℝ).forms.divergence β x = 0

/-- The commutator with a quaternion is skew. -/
theorem inner_lie_left (a b c : ℍ[ℝ]) : ⟪⁅a, b⁆, c⟫ = -⟪b, ⁅a, c⁆⟫ := by
  simp only [Ring.lie_def, Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_sub,
    Quaternion.re_star, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem inner_eq_sum_mul {n : ℕ} (b c : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) :
    ⟪b, c⟫ = ∑ i, ∑ j, b i j * c i j := by
  simp [PiLp.inner_apply, mul_comm]

namespace IsClosedBivector

variable {T : MetricFrame I M n} {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
  {F : QuaternionBundle T}

/-- Sums over both indices against an antisymmetric field. -/
theorem sum_mul_swap (hβ : IsClosedBivector T β) (x : M) (u : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, β x i j * u j i = -∑ i, ∑ j, β x i j * u i j := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib, ← neg_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hβ.swap]

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- The pairing with a smooth form is integrable. -/
theorem integrable (hβ : IsClosedBivector T β)
    {c : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    (hc : (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c) :
    Integrable (fun x => ∑ i, ∑ j, β x i j * c x i j) T.volume := by
  simpa only [inner_eq_sum_mul] using hβ.isSmooth.integrable_inner hβ.hasCompactSupport hc

/-- **The derivative of the pairing with a family of forms.** -/
theorem fderiv_integral {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} {p : P} (hβ : IsClosedBivector T β) (hU : IsOpen U)
    {c : P → M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    (hc : (MetricBundle.trivial T ℝ).forms.forms.IsSmoothFamily U c) (hp : p ∈ U) (v : P) :
    fderiv ℝ (fun q => ∫ x, ∑ i, ∑ j, β x i j * c q x i j ∂T.volume) p v =
      ∫ x, ∑ i, ∑ j, β x i j * fderiv ℝ (fun q => c q x i j) p v ∂T.volume := by
  have h := hc.fderiv_integral_inner hU hβ.isSmooth hβ.hasCompactSupport hp v
  have h2 (x : M) (i j : Fin n) :
      fderiv ℝ (fun q => c q x i j) p v = fderiv ℝ (fun q => c q x) p v i j :=
    congrArg (· v) ((PiLp.proj 2 (fun _ : Fin n => ℝ) j).hasFDerivAt.comp p
      ((PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) i).hasFDerivAt.comp p
        (((hc.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt
          (by simp)).hasFDerivAt)).fderiv
  simpa only [inner_eq_sum_mul, h2] using h

variable [SigmaCompactSpace M]

/-- The pairing with the covariant derivative of a one-form has integral zero. -/
theorem integral_gradient (hβ : IsClosedBivector T β) {c : M → PiLp 2 fun _ : Fin n => ℝ}
    (hc : (MetricBundle.trivial T ℝ).forms.IsSmooth c) :
    ∫ x, ∑ i, ∑ j, β x i j * (MetricBundle.trivial T ℝ).forms.deriv i c x j ∂T.volume = 0 := by
  have h := MetricBundle.integral_inner_divergence _ hc hβ.isSmooth (.inr hβ.hasCompactSupport)
  simp only [hβ.divergence_eq_zero, inner_zero_right, integral_zero] at h
  rw [zero_eq_neg] at h
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h
  simp [PiLp.inner_apply]

/-- **Integration by parts.** -/
theorem integral_covExtDeriv (hβ : IsClosedBivector T β) {θ : M → ℍ[ℝ]} (hθ : F.IsSmooth θ)
    {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.forms.IsSmooth a)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ∫ x, ∑ i, ∑ j, β x i j * (⟪θ x, F.covExtDeriv A a i j x⟫ + 2 * ⟪F.covForm A θ x i, a x j⟫)
      ∂T.volume = 0 := by
  have h := hβ.integral_gradient (F.isParallelPairing_innerForm.isSmooth hθ ha)
  refine Eq.trans ?_ (((integral_const_mul (2 : ℝ) _).trans (congrArg _ h)).trans (mul_zero _))
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 (i j : Fin n) : (MetricBundle.trivial T ℝ).forms.deriv i
      (fun y => innerForm n ℍ[ℝ] (θ y) (a y)) x j =
        ⟪F.deriv i θ x, a x j⟫ + ⟪θ x, F.forms.deriv i a x j⟫ := by
    rw [F.isParallelPairing_innerForm.deriv (hθ.isDiffAt x) (ha.isDiffAt x)]
    rfl
  have h2 := hβ.sum_mul_swap x fun i j => ⟪θ x, F.forms.deriv i a x j + ⁅A x i, a x j⁆⟫
  simp only [h1]
  have h3 (i j : Fin n) : β x i j * (⟪θ x, F.covExtDeriv A a i j x⟫ +
      2 * ⟪F.covForm A θ x i, a x j⟫) =
      2 * (β x i j * (⟪F.deriv i θ x, a x j⟫ + ⟪θ x, F.forms.deriv i a x j⟫)) -
      β x i j * ⟪θ x, F.forms.deriv i a x j + ⁅A x i, a x j⁆⟫ -
      β x i j * ⟪θ x, F.forms.deriv j a x i + ⁅A x j, a x i⁆⟫ := by
    have h4 := inner_lie_left (A x i) (θ x) (a x j)
    simp only [QuaternionBundle.covExtDeriv, QuaternionBundle.covForm_apply, MetricBundle.extDeriv,
      inner_sub_right, inner_add_right, inner_add_left, h4]
    ring
  simp only [h3, Finset.sum_sub_distrib, h2, ← Finset.mul_sum]
  ring

end IsClosedBivector

end FurtherProofs.InstantonKnot
