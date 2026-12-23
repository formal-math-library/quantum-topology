/-
Holomorphic maps near a given map of the half plane with moving punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Equation
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Motion
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Bordered

/-!
# Curves near a map

A map of the half plane that is nearly holomorphic has holomorphic maps near it, with punctures near
its own.  They are pairs of a section along the map, which decays at the punctures, and of the
parameters of a motion of the domain.  The equation for such pairs, linearised at the map, is an
operator on the marked half plane with the motions as added unknowns.

## Main definitions

* `KnotContact.Gluing.defect N J X u`: how far a map is from being holomorphic.
* `KnotContact.Gluing.linearised N J X w u m f`: the linearised equation with its border.
* `KnotContact.Gluing.IsNearby N J X w u m ρ v q`: the pairs.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open ScaledHalfPlane (BorderedOperator area jet scale)

variable {U Q : Type*} [DecidableEq U] (N : Phase → Phase) (J : Phase → Phase →L[ℝ] Phase)
  (X : Finset ℂ) (w : ℂ → ℝ) (u : ℂ → Phase) (m : Motion U)

/-- How far the map `u` is from being holomorphic, at the scale. -/
def defect (z : ℂ) : Vec :=
  lowTerm N J (u z) (scale X z • fderivWithin ℝ u upperHalf z 1)
    (scale X z • fderivWithin ℝ u upperHalf z Complex.I) Complex.I 0

/-- The equation of pairs of a section along `u` and of a motion, linearised at zero, with the added
equations `f`. -/
def linearised (f : Q → ℂ →₀ (Vec →L[ℝ] ℝ)) : BorderedOperator 3 U Q where
  marks := X
  weight := w
  boundary s := boundarySpace N J (u s)
  term := linearTerm N J u
  vector j z := (Complex.I * (m.part z (Pi.single j 1)).1 - (m.part z (Pi.single j 1)).2) •
    (complexFrame J (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I)
  form := f

/-- The section `v` and the motion with the parameters `q`, both of size at most `ρ`, give a
holomorphic map after the motion. -/
structure IsNearby (ρ : ℝ) (v : ℂ → Vec) (q : U → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ v (upperHalf \ X)
  boundary : ∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ boundarySpace N J (u s)
  memLp : MemLp (jet X v) 4 (area X w)
  norm_le : ∀ z ∈ upperHalf \ X, ‖v z‖ ≤ ρ
  norm_part_le : ∀ z, ‖m.part z q‖ ≤ ρ
  equation : ∀ z ∈ upperHalf \ X,
    fderivWithin ℝ (fun y => nearby N J (u y) (v y)) upperHalf z 1 +
      turn J (nearby N J (u z) (v z)) (slope (m.map q) z)
        (fderivWithin ℝ (fun y => nearby N J (u y) (v y)) upperHalf z Complex.I) = 0

end KnotContact.Gluing

end
