/-
The trivial bundle of quaternion algebras over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree

/-!
# The trivial bundle of quaternion algebras

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.trivial`: the trivial bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.agreesAlong_trivial`: trivial bundles agree along maps
  which keep the orientation.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

/-- The trivial bundle. -/
def trivial (T : MetricFrame I X n) : QuaternionBundle T where
  toMetricBundle := .trivial T ℍ[ℝ]
  turn_mul _ _ _ _ := rfl
  form_mul _ _ _ p q := by simp

/-- **Trivial bundles** agree along maps which lift and keep the orientation. -/
theorem agreesAlong_trivial {T : MetricFrame I X n} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
    {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} (h : T'.IsPositive T j) :
    (trivial T').AgreesAlong (trivial T).toMetricBundle j := by
  refine ⟨h, fun x hx => ?_⟩
  obtain ⟨e, he, -⟩ := h x hx
  exact ⟨e, fun _ => .refl ℝ _, he, fun _ _ _ _ _ _ => (contMDiffAt_const (c :=
    ContinuousLinearMap.id ℝ ℍ[ℝ])).congr_of_eventuallyEq (.of_forall fun _ => rfl), fun _ _ => rfl⟩

end FurtherProofs.Orbifold.QuaternionBundle
