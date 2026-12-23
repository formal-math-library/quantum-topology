/-
The discs of a setting with given ends as maps of the open half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapSpace

/-!
# Discs of a setting as maps

In the setting of compactness the ends of discs are cylinders with names.  The discs for one target with
given names at their ends are a set of maps of the open half plane.

## Main definitions

* `KnotContact.Compactness.cylinderMaps T L R V c e`: these maps.
* `KnotContact.Compactness.IsConfined 𝒯 L R V`: discs near the ball of radius `R` are in it.
-/

open UpperHalfPlane

noncomputable section

namespace KnotContact.Compactness

/-- The discs for the target `T` that tend to translates of the cylinders `c` at infinity and `e i` at
the finite punctures, as maps of the open half plane. -/
def cylinderMaps (T : Target) (L : Set Phase) (R : ℝ) {ι : Type*} (V : Cylinders ι) {k : ℕ} (c : ι)
    (e : Fin k → ι) : Set HalfMap :=
  {v | ∃ b u, StrictMono b ∧ IsEndDisc T L R V b c e u ∧ ∀ z : ℍ, v z = u z}

/-- Discs whose points have a distance of at most `R + 1` from the origin of three-space have a distance
of at most `R`. -/
def IsConfined (𝒯 : Set Target) (L : Set Phase) (R : ℝ) {ι : Type*} (V : Cylinders ι) : Prop :=
  ∀ T ∈ 𝒯, ∀ (Z : Finset ℝ) (c : ι) (e : ℝ → ι) (w : ℂ → Phase),
    HasCylinderEnds T L (R + 1) V Z c e w → ∀ z ∈ upperHalf, (∀ a ∈ Z, z ≠ (a : ℂ)) → ‖(w z).1‖ ≤ R

end KnotContact.Compactness

end
