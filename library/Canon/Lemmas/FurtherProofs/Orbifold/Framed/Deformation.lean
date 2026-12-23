/-
The deformation operator of the equation of anti-self-duality over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Values
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol

/-!
# The deformation operator over orbifolds

The deformation operator of a connection carries a one-form to its covariant divergence and to the
self-dual part of its covariant exterior derivative.  It is the derivative of the self-dual
curvature together with the gauge fixing.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.deformation`: the deformation operator.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isParallelSymbol_valueSymbol`: its symbol is parallel.
* `FurtherProofs.Orbifold.QuaternionBundle.deformation_eq`: the operator in terms of its symbol.
* `FurtherProofs.Orbifold.QuaternionBundle.isParallelPairing_formBracket`: the bracket of forms is
  parallel.
* `FurtherProofs.Orbifold.QuaternionBundle.selfDualCurvature_add`: the self-dual curvature of a
  sum.
* `FurtherProofs.Orbifold.QuaternionBundle.deformation_covForm`: the operator in the direction of
  the gauge group.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (mapForm symbolMap symbolMap_apply valueSymbol
  valueSymbol_quaternion)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- A parallel pairing acts on the components of the sections of a tensor product. -/
theorem IsParallelPairing.tensor {n m : ℕ} {T : MetricFrame I X n} {V V' V'' : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
    [FiniteDimensional ℝ V''] {F : MetricBundle T V} {F' : MetricBundle T V'}
    {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (Q : MatrixBundle T m) :
    IsParallelPairing (F.tensor Q) F' (F''.tensor Q) (mapForm m ∘ₗ B.flip).flip :=
  InstantonKnot.IsParallelPairing.tensor hB Q.cover

variable {T : MetricFrame I X 4} {x : X}

/-- **The symbol of the deformation operator is parallel.** -/
theorem MetricBundle.isParallelSymbol_valueSymbol {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    IsParallelSymbol F.forms F.values (valueSymbol V) :=
  F.cover.isParallelSymbol_valueSymbol

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

/-- The commutator is parallel. -/
theorem isParallelPairing_lie {n : ℕ} {T : MetricFrame I X n} (F : QuaternionBundle T) :
    IsParallelPairing F.toMetricBundle F.toMetricBundle F.toMetricBundle
      (LinearMap.mul ℝ ℍ[ℝ] - (LinearMap.mul ℝ ℍ[ℝ]).flip) :=
  F.onCover.isParallelPairing_lie

/-- **The bracket of forms is parallel.** -/
theorem isParallelPairing_formBracket (F : QuaternionBundle T) :
    IsParallelPairing F.forms F.forms F.values PropertyP.formBracket.toLinearMap₁₂ :=
  F.onCover.isParallelPairing_formBracket

variable (F) in
/-- The deformation operator of the connection `A` on the one-form `a`: the covariant divergence and
the self-dual part of the covariant exterior derivative. -/
def deformation (A a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : X) : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  WithLp.toLp 2 (Fin.cons (F.divergence a x + ∑ i, ⁅A x i, a x i⁆)
    fun i => PropertyP.selfDual (fun j k => F.covExtDeriv A a j k x) i)

theorem deformation_apply_zero (A a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : X) :
    F.deformation A a x 0 = F.divergence a x + ∑ i, ⁅A x i, a x i⁆ := rfl

theorem deformation_apply_succ (A a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : X) (i : Fin 3) :
    F.deformation A a x i.succ = PropertyP.selfDual (fun j k => F.covExtDeriv A a j k x) i := rfl

/-- **The deformation operator in terms of its symbol.** -/
theorem deformation_eq (A a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : X) : F.deformation A a x =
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

variable [I.Boundaryless]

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
theorem deformation_covForm {f : X → ℍ[ℝ]} (hA : F.forms.IsDiffAt A x) (hf : F.IsSmoothAt f x)
    (i : Fin 3) : F.deformation A (F.covForm A f) x i.succ = ⁅F.selfDualCurvature A i x, f x⁆ := by
  rw [deformation_apply_succ]
  simp only [selfDualCurvature, PropertyP.selfDual, covExtDeriv_covForm hA hf, Ring.lie_def]
  noncomm_ring

end QuaternionBundle

end FurtherProofs.Orbifold
