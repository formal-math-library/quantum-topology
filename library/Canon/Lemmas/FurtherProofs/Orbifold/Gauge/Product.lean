/-
Products of sections of bundles of quaternion algebras over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Product
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv

/-!
# Sections of bundles of quaternion algebras over orbifolds

Products and conjugates of sections are taken point by point.  They are smooth for smooth sections,
and the covariant derivative satisfies the Leibniz rule.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.deriv_mul`: the Leibniz rule.
* `FurtherProofs.Orbifold.QuaternionBundle.re_deriv`: derivatives and real parts.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} (Q : QuaternionBundle T) {f g : X → ℍ[ℝ]}
  {x : X} {i : Fin n}

theorem isParallelPairing_mul : IsParallelPairing Q.toMetricBundle Q.toMetricBundle
    Q.toMetricBundle (LinearMap.mul ℝ ℍ[ℝ]) := Q.onCover.isParallelPairing_mul

theorem isParallel_star : IsParallel Q.toMetricBundle Q.toMetricBundle
    { toFun := star, map_add' := star_add, map_smul' := Quaternion.star_smul } :=
  Q.onCover.isParallel_star

/-- The real part of a section. -/
theorem isParallel_re : IsParallel Q.toMetricBundle (MetricBundle.trivial T ℝ)
    ((innerₗ ℍ[ℝ]) 1) := Q.onCover.isParallel_re

variable {Q}

theorem isSmooth_one : Q.IsSmooth fun _ => 1 :=
  InstantonKnot.QuaternionBundle.isSmooth_one (Q := Q.onCover)

theorem deriv_one : Q.deriv i (fun _ => 1) x = 0 :=
  InstantonKnot.QuaternionBundle.deriv_one (Q := Q.onCover)

theorem isSmooth_mul (hf : Q.IsSmooth f) (hg : Q.IsSmooth g) : Q.IsSmooth fun x => f x * g x :=
  Q.isParallelPairing_mul.isSmooth hf hg

theorem isDiffAt_mul (hf : Q.IsDiffAt f x) (hg : Q.IsDiffAt g x) :
    Q.IsDiffAt (fun x => f x * g x) x := Q.isParallelPairing_mul.isDiffAt hf hg

/-- **The Leibniz rule for products.** -/
theorem deriv_mul (hf : Q.IsDiffAt f x) (hg : Q.IsDiffAt g x) :
    Q.deriv i (fun y => f y * g y) x = Q.deriv i f x * g x + f x * Q.deriv i g x :=
  Q.isParallelPairing_mul.deriv hf hg i

theorem isSmooth_star (hf : Q.IsSmooth f) : Q.IsSmooth fun x => star (f x) :=
  Q.isParallel_star.isSmooth hf

theorem isDiffAt_star (hf : Q.IsDiffAt f x) : Q.IsDiffAt (fun x => star (f x)) x :=
  Q.isParallel_star.isDiffAt hf

theorem deriv_star (hf : Q.IsDiffAt f x) :
    Q.deriv i (fun y => star (f y)) x = star (Q.deriv i f x) := Q.isParallel_star.deriv hf i

theorem re_deriv (hf : Q.IsDiffAt f x) :
    (Q.deriv i f x).re = T.frameDeriv i (fun y => (f y).re) x := by
  have h := Q.isParallel_re.deriv hf i
  rw [MetricBundle.deriv_trivial] at h
  simpa [Quaternion.inner_def] using h.symm

/-- The derivative of an imaginary section is imaginary. -/
theorem re_deriv_eq_zero (hf : Q.IsDiffAt f x) (h0 : ∀ x, (f x).re = 0) :
    (Q.deriv i f x).re = 0 := by
  rw [re_deriv hf, funext h0]
  exact frameDeriv_fun_const _ _ _ _

end FurtherProofs.Orbifold.QuaternionBundle
