/-
The deformation operator of the equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Values
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation.Basic

/-!
# The deformation operator

The deformation operator of a connection carries a one-form to its covariant divergence and to the
self-dual part of its covariant exterior derivative.  It is the derivative of the self-dual
curvature together with the gauge fixing.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.deformation`: the deformation operator.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelPairing.tensor`: parallel pairings of tensor products.
* `FurtherProofs.InstantonKnot.MetricBundle.isParallelSymbol_valueSymbol`: its symbol is parallel.
* `FurtherProofs.InstantonKnot.QuaternionBundle.deformation_eq`: the operator in terms of its
  symbol.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isParallelPairing_formBracket`: the bracket of
  forms is parallel.
* `FurtherProofs.InstantonKnot.QuaternionBundle.selfDualCurvature_add`: the self-dual curvature of
  a sum.
* `FurtherProofs.InstantonKnot.QuaternionBundle.deformation_covForm`: the operator in the
  direction of the gauge group.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n m : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}

/-- A parallel pairing acts on the components of the sections of a tensor product. -/
theorem IsParallelPairing.tensor (hB : IsParallelPairing F F' F'' B) (Q : MatrixBundle T m) :
    IsParallelPairing (F.tensor Q) F' (F''.tensor Q) (mapForm m ∘ₗ B.flip).flip where
  turn {k x} hk a q := by
    ext i : 1
    simp [MetricBundle.tensor_turn_apply, hB.turn hk]
  form {k x} hk i a q := by
    ext j : 1
    simp [MetricBundle.tensor_form_apply, hB.form hk]
    abel

end Tensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {x : M}

/-- The bracket of forms in terms of the symbol. -/
theorem formBracket_eq_sum (a b : PropertyP.FormSpace) : PropertyP.formBracket a b =
    ∑ k, valueSymbol ℍ[ℝ] k (WithLp.toLp 2 fun j => ⁅a k, b j⁆) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [valueSymbol_quaternion, WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · simp only [valueSymbol_quaternion, WithLp.ofLp_sum, Finset.sum_apply,
      PropertyP.deformationSymbol_apply_succ, PropertyP.formBracket_apply_succ, PropertyP.selfDual]
    simp [Finset.sum_add_distrib]

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A a b : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

omit [FiniteDimensional ℝ E] in
/-- The commutator is parallel. -/
theorem isParallelPairing_lie {n : ℕ} {T : MetricFrame I M n} (F : QuaternionBundle T) :
    IsParallelPairing F.toMetricBundle F.toMetricBundle F.toMetricBundle
      (LinearMap.mul ℝ ℍ[ℝ] - (LinearMap.mul ℝ ℍ[ℝ]).flip) where
  turn {k x} _ p q := F.turn_lie k x p q
  form {k x} hk i p q := by
    have h1 := F.isParallelPairing_mul.form hk i p q
    have h2 := F.isParallelPairing_mul.form hk i q p
    simp only [LinearMap.mul_apply'] at h1 h2
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, LinearMap.mul_apply', map_sub, h1, h2]
    abel

/-- **The bracket of forms is parallel.** -/
theorem isParallelPairing_formBracket (F : QuaternionBundle T) :
    IsParallelPairing F.forms F.forms F.values PropertyP.formBracket.toLinearMap₁₂ := by
  have h := (isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).comp_pairing
    F.isParallelPairing_lie.forms.flip.forms.flip
  have h1 : PropertyP.formBracket.toLinearMap₁₂ = (mapForm 4 ∘ₗ (mapForm 4 ∘ₗ
      (LinearMap.mul ℝ ℍ[ℝ] - (LinearMap.mul ℝ ℍ[ℝ]).flip)).flip).flip.compr₂
        (symbolMap (valueSymbol ℍ[ℝ]) : _ →ₗ[ℝ] _) := by
    refine LinearMap.ext₂ fun a b => ?_
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, formBracket_eq_sum,
      LinearMap.compr₂_apply, ContinuousLinearMap.coe_coe, symbolMap_apply]
    rfl
  rw [h1]
  exact h

variable (F) in
/-- The deformation operator of the connection `A` on the one-form `a`: the covariant divergence and
the self-dual part of the covariant exterior derivative. -/
def deformation (A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  WithLp.toLp 2 (Fin.cons (F.divergence a x + ∑ i, ⁅A x i, a x i⁆)
    fun i => PropertyP.selfDual (fun j k => F.covExtDeriv A a j k x) i)

theorem deformation_apply_zero (A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) :
    F.deformation A a x 0 = F.divergence a x + ∑ i, ⁅A x i, a x i⁆ := rfl

theorem deformation_apply_succ (A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) (i : Fin 3) :
    F.deformation A a x i.succ = PropertyP.selfDual (fun j k => F.covExtDeriv A a j k x) i := rfl

/-- **The deformation operator in terms of its symbol.** -/
theorem deformation_eq (A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) : F.deformation A a x =
    ∑ k, valueSymbol ℍ[ℝ] k (F.forms.deriv k a x) + PropertyP.formBracket (A x) (a x) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [valueSymbol_quaternion, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · simp only [valueSymbol_quaternion, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PropertyP.deformationSymbol_apply_succ, PropertyP.formBracket_apply_succ, PropertyP.selfDual,
      deformation_apply_succ, covExtDeriv, MetricBundle.extDeriv, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel

/-- The deformation operator carries smooth forms to smooth sections. -/
theorem isSmoothAt_deformation (hA : F.forms.IsSmoothAt A x) (ha : F.forms.IsSmoothAt a x) :
    F.values.IsSmoothAt (F.deformation A a) x := by
  have h1 := (isParallelSymbol_iff.1 F.isParallelSymbol_valueSymbol).isSmoothAt ha.gradient
  have h2 := F.isParallelPairing_formBracket.isSmoothAt hA ha
  have h3 : F.deformation A a = fun y => symbolMap (valueSymbol ℍ[ℝ]) (F.forms.gradient a y) +
      PropertyP.formBracket (A y) (a y) := by
    funext y
    rw [deformation_eq, symbolMap_apply]
    rfl
  rw [h3]
  exact h1.add h2

variable [BoundarylessManifold I M]

/-- **The self-dual curvature of the sum of a connection and a one-form.** -/
theorem selfDualCurvature_add (hA : F.forms.IsDiffAt A x) (ha : F.forms.IsDiffAt a x) (i : Fin 3) :
    F.selfDualCurvature (fun y => A y + a y) i x = F.selfDualCurvature A i x +
      F.deformation A a x i.succ + (1 / 2 : ℝ) • PropertyP.formBracket (a x) (a x) i.succ := by
  have h (p q : ℍ[ℝ]) : ⁅q, p⁆ = -⁅p, q⁆ := by
    rw [Ring.lie_def, Ring.lie_def, neg_sub]
  rw [deformation_apply_succ, PropertyP.formBracket_apply_succ]
  simp only [selfDualCurvature, PropertyP.selfDual, curvature_add hA ha]
  rw [h (a x 0), h (a x (i + 1).succ)]
  module

/-- **The linearised equation in the direction of the gauge group.** -/
theorem deformation_covForm {f : M → ℍ[ℝ]} (hA : F.forms.IsDiffAt A x) (hf : F.IsSmoothAt f x)
    (i : Fin 3) : F.deformation A (F.covForm A f) x i.succ = ⁅F.selfDualCurvature A i x, f x⁆ := by
  rw [deformation_apply_succ]
  simp only [selfDualCurvature, PropertyP.selfDual, covExtDeriv_covForm hA hf, Ring.lie_def]
  noncomm_ring

end QuaternionBundle

end FurtherProofs.InstantonKnot
