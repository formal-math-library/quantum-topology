/-
Two Lagrangian lines of the torus.
-/
import Canon.Lemmas.Manifold.TorusFirstCohomology

/-!
# Two lines in the cohomology of the torus

* `Manifold.FlatTorus.span_windingClassOne_ne`: the two winding classes of the torus span two
  different lines.
-/

open AlgebraicTopology

namespace Manifold.FlatTorus

/-- The two winding classes of the torus span different lines of its first real cohomology. -/
theorem span_windingClassOne_ne :
    Submodule.span ℝ {windingClassOne ℝ} ≠ Submodule.span ℝ {windingClassTwo ℝ} := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1
    (h ▸ Submodule.mem_span_singleton_self (windingClassOne ℝ))
  have h1 := congrArg (periodOne ℝ) ha
  rw [map_smul, periodOne_windingClassTwo, periodOne_windingClassOne, smul_zero] at h1
  exact zero_ne_one h1

end Manifold.FlatTorus
