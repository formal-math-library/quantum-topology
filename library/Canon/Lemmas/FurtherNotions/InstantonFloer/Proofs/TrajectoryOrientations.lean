/-
The orientations along a trajectory of index one and their signs.
-/
import Canon.Lemmas.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.FurtherNotions.InstantonFloer.PathOrientations
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectorySigns

/-!
# Orientations along trajectories of index one

An orientation along a trajectory of index one from `x` to `y` takes the orientation of `x` to that
of `y` times a sign, and the two orientations have different signs. This is the identification of
the orientations along the trajectory with the bijections between the orientations of the two ends.

* `InstantonFloer.Admissible.OrientationData.exists_equiv_gluesWithSign`
-/

open scoped Manifold ContDiff
open InstantonWeb

namespace InstantonFloer.Admissible.OrientationData

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w}

/-- **The isomorphism** `Λ(x, y) = Λ(x) Λ(y)` at a trajectory of index one: the orientations along
it correspond to the signs by which they take the orientation of `x` to that of `y`. -/
theorem exists_equiv_gluesWithSign (d : OrientationData a) {x y : a.CriticalClass}
    {B : ℝ → FrameOneForm a.atlas} (hB : B ∈ d.trajectories x y 1) :
    ∃ s : d.PathOrientation x B ≃ ℤˣ, ∀ p σ, d.GluesWithSign x y p σ ↔ σ = s p :=
  have := a.t2Space
  have := a.compactSpace
  have ⟨e⟩ := Closed.nonempty_orientedFrame_of_compactSpace o
  have ⟨_, hσ, _⟩ := d.existsUnique_sign x y e ⟨B, hB, rfl⟩
  have ⟨_, _, _, hp⟩ := hσ B ⟨0, by simp⟩
  exists_sign_pathOrientation hp

end InstantonFloer.Admissible.OrientationData
