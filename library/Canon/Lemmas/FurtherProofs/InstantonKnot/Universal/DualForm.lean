/-
The antisymmetric fields which belong to closed one-forms on a three-manifold.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Bivector

/-!
# One-forms as bivector fields

On an oriented Riemannian three-manifold a one-form `η` is the same as an antisymmetric field with
two indices, whose pairing with a two-form is the exterior product of the two.  The field has no
divergence if the form is closed.

## Main definitions

* `FurtherProofs.InstantonKnot.dualForm`: the field of a form, at a point.
* `FurtherProofs.InstantonKnot.MetricFrame.formComponents`: the components of a one-form.

## Main results

* `FurtherProofs.InstantonKnot.sum_dualForm_mul`: the pairing with a form with two indices.
* `FurtherProofs.InstantonKnot.isClosedBivector_dualForm`: the field of a closed form.
* `FurtherProofs.InstantonKnot.isClosedBivector_angularForm`: the form of a map to the circle.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The antisymmetric form with two indices which belongs to a one-form in dimension three. -/
def dualForm : (PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ :=
  ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (curlForm (V := ℝ)))

theorem inner_dualForm (η : PiLp 2 fun _ : Fin 3 => ℝ)
    (c : PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ) : ⟪dualForm η, c⟫ = ⟪η, curlForm c⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The pairing with a form with two indices. -/
theorem sum_dualForm_mul (η : PiLp 2 fun _ : Fin 3 => ℝ) (c : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, dualForm η i j * c i j = ∑ k, η k * (c (k + 1) (k + 2) - c (k + 2) (k + 1)) := by
  have h := inner_dualForm η (WithLp.toLp 2 fun i => WithLp.toLp 2 (c i))
  rw [inner_eq_sum_mul] at h
  refine h.trans ?_
  simp [PiLp.inner_apply, mul_comm]

theorem dualForm_apply (η : PiLp 2 fun _ : Fin 3 => ℝ) (i j : Fin 3) :
    dualForm η i j = ∑ k, η k * ((if i = k + 1 ∧ j = k + 2 then 1 else 0) -
      if i = k + 2 ∧ j = k + 1 then 1 else 0) := by
  have h := sum_dualForm_mul η fun a b => if i = a ∧ j = b then 1 else 0
  simpa [ite_and] using h

theorem dualForm_swap (η : PiLp 2 fun _ : Fin 3 => ℝ) (i j : Fin 3) :
    dualForm η j i = -dualForm η i j := by
  rw [dualForm_apply, dualForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [show j = k + 1 ∧ i = k + 2 ↔ i = k + 2 ∧ j = k + 1 from and_comm,
    show j = k + 2 ∧ i = k + 1 ↔ i = k + 1 ∧ j = k + 2 from and_comm]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 3}

theorem isParallel_dualForm : IsParallel (MetricBundle.trivial T ℝ).forms
    (MetricBundle.trivial T ℝ).forms.forms dualForm.toLinearMap := by
  have h : IsParallel (MetricBundle.trivial T ℝ).forms.forms (MetricBundle.trivial T ℝ).forms
      (LinearMap.toContinuousLinearMap (curlForm (V := ℝ))).toLinearMap :=
    MetricBundle.isParallel_curlForm _
  exact h.adjoint

/-- **The field of a closed one-form has no divergence.** -/
theorem isClosedBivector_dualForm {η : M → PiLp 2 fun _ : Fin 3 => ℝ}
    (hη : (MetricBundle.trivial T ℝ).forms.IsSmooth η) (hc : HasCompactSupport η)
    (h0 : ∀ i j x, (MetricBundle.trivial T ℝ).extDeriv η i j x = 0) :
    IsClosedBivector T fun x => dualForm (η x) where
  isSmooth := isParallel_dualForm.isSmooth hη
  hasCompactSupport := hc.comp_left (map_zero _)
  swap x i j := dualForm_swap _ i j
  divergence_eq_zero x := by
    have h i := isParallel_dualForm.deriv (hη.isDiffAt x) i
    have h1 : (MetricBundle.trivial T ℝ).forms.divergence (fun x => dualForm (η x)) x =
        ∑ i, dualForm ((MetricBundle.trivial T ℝ).forms.deriv i η x) i :=
      Finset.sum_congr rfl fun i _ => congrArg (· i) (h i)
    rw [h1]
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    have h2 := h0 (j + 2) (j + 1) x
    rw [MetricBundle.extDeriv] at h2
    refine Eq.trans ?_ h2
    simp only [dualForm_apply, Fin.sum_univ_three]
    fin_cases j <;> simp <;> ring

/-- The components of a one-form in the frames. -/
def MetricFrame.formComponents (T : MetricFrame I M 3)
    (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) : PiLp 2 fun _ : Fin 3 => ℝ :=
  WithLp.toLp 2 fun i => η x fun _ => T.frame i x

/-- **The field of a map to the circle.** -/
theorem isClosedBivector_angularForm [CompactSpace M] [BoundarylessManifold I M] {θ : M → ℂ}
    (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1) :
    IsClosedBivector T fun x => dualForm (T.formComponents (angularForm I θ) x) := by
  have h x : ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g x ∧
      T.formComponents (angularForm I θ) =ᶠ[𝓝 x] (MetricBundle.trivial T ℝ).gradient g := by
    obtain ⟨g, V, hV, hx, hg, h⟩ := exists_isOpen_angularForm_eq_frameDeriv (e := T.frame) hθ h1 x
    refine ⟨g, hg x hx, Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy => ?_⟩
    ext i
    exact (h y hy i).trans (MetricBundle.deriv_trivial i g y).symm
  refine isClosedBivector_dualForm (MetricBundle.isSmooth_iff.2 fun x => ?_)
    (HasCompactSupport.of_compactSpace _) fun i j x => ?_
  · obtain ⟨g, hg, hx⟩ := h x
    exact (MetricBundle.IsSmoothAt.gradient (F := MetricBundle.trivial T ℝ) hg
      ).congr_of_eventuallyEq hx
  · obtain ⟨g, hg, hx⟩ := h x
    rw [MetricBundle.extDeriv, MetricBundle.deriv_congr_of_eventuallyEq hx,
      MetricBundle.deriv_congr_of_eventuallyEq hx]
    exact MetricBundle.extDeriv_gradient_trivial hg i j

end FurtherProofs.InstantonKnot
