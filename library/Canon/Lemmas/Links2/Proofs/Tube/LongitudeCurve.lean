/-
The longitude of an oriented tube through a corner of the triangle, as a closed curve.
-/
import Canon.Bridge.Proofs.Manifold.LinkingForm.Values
import Canon.Lemmas.Links2.Proofs.Tube.OrientedCore

/-!
# The longitude of an oriented tube as a closed curve

## Main result

* `Published2.Links.Tube.longitudeCurve_eq_parallelCurve`: the longitude that the proofs use is the
  official parallel of the core at the point `i` of the unit circle.
-/

open scoped Manifold ContDiff

namespace Published2.Links.Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Set M} {τ : Circle × ℂ → M}

/-- The longitude `z ↦ τ (z, i)` of an oriented tube is the official parallel of its core at the
point `i` on the boundary of the closed solid torus inside, for all oriented tubes. -/
theorem longitudeCurve_eq_parallelCurve (hτ : Canon.IsOrientedTube o.toOther K τ) :
    hτ.longitudeCurve = PushOff.parallelCurve (closedTube hτ) ⟨Complex.I, by simp⟩ :=
  rfl

end Published2.Links.Tube
