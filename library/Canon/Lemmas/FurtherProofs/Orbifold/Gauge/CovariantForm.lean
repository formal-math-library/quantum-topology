/-
The covariant exterior derivative of one-forms over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test

/-!
# The covariant exterior derivative over orbifolds

The exterior derivative of a one-form with respect to a connection.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.covExtDeriv`: the covariant exterior derivative.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.covForm_proj`,
  `FurtherProofs.Orbifold.QuaternionBundle.covExtDeriv_proj`: the covariant derivatives on the
  manifold over the orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.isDiffAt_covForm`: the covariant derivative of a smooth
  section is differentiable.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : X → ℍ[ℝ]} {x : X}

variable (F) in
/-- The covariant exterior derivative `d_A a` on the vectors `i` and `j` of the frame. -/
def covExtDeriv (A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i j : Fin n) (x : X) : ℍ[ℝ] :=
  F.extDeriv a i j x + ⁅A x i, a x j⁆ - ⁅A x j, a x i⁆

theorem covExtDeriv_zero (a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i j : Fin n) (x : X) :
    F.covExtDeriv 0 a i j x = F.extDeriv a i j x := by
  simp [covExtDeriv, Ring.lie_def]

/-- The covariant exterior derivative is that on the manifold, at the chosen point. -/
theorem covExtDeriv_eq (A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i j : Fin n) (x : X) :
    F.covExtDeriv A a i j x = F.onCover.covExtDeriv (A ∘ proj) (a ∘ proj) i j (lift x) := by
  rw [covExtDeriv, InstantonKnot.QuaternionBundle.covExtDeriv, Function.comp_apply,
    Function.comp_apply, proj_lift]
  rfl

variable [I.Boundaryless]

/-- **The covariant derivative on the manifold over the orbifold.** -/
theorem covForm_proj {y : Cover I X} (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (hf : F.IsDiffAt f (proj y)) :
    F.covForm A f (proj y) = F.onCover.covForm (A ∘ proj) (f ∘ proj) y :=
  PiLp.ext fun i => congrArg (· + ⁅A (proj y) i, f (proj y)⁆) (hf.deriv_proj i).symm

/-- **The covariant exterior derivative on the manifold over the orbifold.** -/
theorem covExtDeriv_proj {y : Cover I X} (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (ha : F.forms.IsDiffAt a (proj y)) (i j : Fin n) :
    F.covExtDeriv A a i j (proj y) = F.onCover.covExtDeriv (A ∘ proj) (a ∘ proj) i j y :=
  congrArg (fun p => p + ⁅A (proj y) i, a (proj y) j⁆ - ⁅A (proj y) j, a (proj y) i⁆)
    (congrArg₂ (fun p q : PiLp 2 fun _ : Fin n => ℍ[ℝ] => p j - q i) (ha.deriv_proj i)
      (ha.deriv_proj j)).symm

/-- The covariant derivative of a smooth section is differentiable. -/
theorem isDiffAt_covForm (hA : F.forms.IsDiffAt A x) (hf : F.IsSmoothAt f x) :
    F.forms.IsDiffAt (F.covForm A f) x := by
  have h := hf.gradient.isDiffAt.add ((F.isParallelPairing_mul.flip.forms.isDiffAt hf.isDiffAt
    hA).sub (F.isParallelPairing_mul.forms.isDiffAt hf.isDiffAt hA))
  exact h.congr_of_eventuallyEq (.of_forall fun _ => rfl)

end FurtherProofs.Orbifold.QuaternionBundle
