/-
Families of metrics and perturbations on a four-orbifold with a bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family

/-!
# Families of metrics and perturbations over orbifolds

In a family only a compact part of the four-orbifold changes with the parameters.  A limit of
solutions for parameters which converge is treated like a limit of solutions for one of them: the
equation differs by a small multiple of the curvature and a small multiple of a bounded term.

## Main definitions

* `FurtherProofs.Orbifold.Family F Λ`: families with parameters in `Λ`.
* `FurtherProofs.Orbifold.Family.term`: the perturbation for one parameter.

## Main results

* `FurtherProofs.Orbifold.Family.term_gaugeTransform`: the term at a gauge transform.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}

/-- A smooth family of Riemannian metrics and of perturbations of the equation of
anti-self-duality, with parameters in `Λ`. -/
structure Family (F : QuaternionBundle T) (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] where
  /-- The metrics. -/
  metric : Λ → T.Stretch
  isSmoothFamily_metric : MetricFrame.IsSmoothFamily metric
  /-- The part of the orbifold which changes with the parameters. -/
  core : Set M
  isCompact_core : IsCompact core
  metric_eq_one (l : Λ) {x : M} : x ∉ core → (metric l).toFun x = 1
  /-- The perturbation which does not change. -/
  fixedTerm : Perturbation F
  /-- The indices of the perturbations whose coefficients change. -/
  Index : Type
  [fintype : Fintype Index]
  /-- These perturbations. -/
  localTerm : Index → Perturbation F
  hasCompactDomain (m : Index) : (localTerm m).HasCompactDomain
  support_subset (m : Index) : (localTerm m).support ⊆ core
  /-- Their coefficients. -/
  coefficient : Index → Λ → ℝ
  contDiff_coefficient (m : Index) : ContDiff ℝ ∞ (coefficient m)

namespace Family

variable {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  (P : Family F Λ) (l : Λ) {A : M → FormSpace}

instance : Fintype P.Index := P.fintype

/-- The term added to the self-dual curvature for the parameter `l`. -/
def term (A : M → FormSpace) (x : M) : FormSpace :=
  P.fixedTerm.toFun A x + ∑ m, P.coefficient m l • (P.localTerm m).toFun A x

/-- Off a compact set the term is the same for all parameters. -/
theorem term_eq_of_notMem {x : M} (hx : x ∉ P.core) : P.term l A x = P.fixedTerm.toFun A x := by
  rw [term, Finset.sum_eq_zero fun m _ => ?_, add_zero]
  rw [(P.localTerm m).eq_zero fun h => hx (P.support_subset m h), smul_zero]

variable {P l} in
/-- **The term at a gauge transform.** -/
theorem term_gaugeTransform [I.Boundaryless] [T2Space M] {u : M → ℍ[ℝ]}
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) (x : M) (i : Fin 4) :
    P.term l (F.gaugeTransform u A) x i = (u x)⁻¹ * P.term l A x i * u x := by
  simp only [term, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, mul_add,
    add_mul, Perturbation.toFun_gaugeTransform hA hu, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]

end Family

end FurtherProofs.Orbifold
