/-
Coordinates on spaces of maps of the half plane by values at finitely many points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Slices

/-!
# Coordinates given by values

The discs of one kind near a regular disc are given by as many numbers as their family has
dimensions, and these numbers are functions of the values at finitely many points of the half
plane.

## Main definitions

* `KnotContact.Gluing.HasCoordinates A u n`: the maps in `A` near `u` have `n` coordinates.
-/

open Set Filter Topology UpperHalfPlane
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

/-- The maps in `A` near `u` are the maps `g y` for small `y`, which depend smoothly on `y` and on the
point, and `y` is a smooth function of the values at finitely many points. -/
def HasCoordinates (A : Set HalfMap) (u : HalfMap) (n : ℕ) : Prop :=
  ∃ (g : (Fin n → ℝ) → HalfMap) (p : ℕ) (z : Fin p → ℍ) (f : (Fin p → Phase) → Fin n → ℝ),
    g 0 = u ∧ (∀ᶠ y in 𝓝 0, g y ∈ A) ∧
    (∃ V ∈ 𝓝 0, ContDiffOn ℝ 1 (fun q : (Fin n → ℝ) × ℂ => (g q.1).toComplex q.2)
      (V ×ˢ {w | 0 < w.im})) ∧
    ContDiffAt ℝ 1 f (fun i => u (z i)) ∧ (∀ᶠ y in 𝓝 0, f (fun i => g y (z i)) = y) ∧
    ∀ᶠ v in 𝓝[A] u, v = g (f fun i => v (z i))

end KnotContact.Gluing

end
