/-
The cohomology of two subsets with the dots of conditions.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Cohomology
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Condition

/-!
# Floer cohomology with dots

Conditions of codimension two on the points of a manifold give operators on the Floer complex of two
subsets, for almost all of their values.  The cohomology with these operators as dots is a space
with dots, and the dots do not depend on the values.

## Main definitions

* `SeidelSmith.HasDots F J Tα Tβ deg h V`: `V` is the cohomology with the dots of the conditions.

## Main results

* `SeidelSmith.HasDots.isSame`: the cohomology is unique.
-/

open Set HeegaardFloer MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

/-- The space `V` is the cohomology of the two subsets, graded by `deg`, for every system of
orientations.  Its first dots are those of the conditions `h`, for almost all of their values, and
the other ones are zero. -/
structure HasDots (F : Type) [Field F] (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ : Set X)
    (deg : X → ℤ) (h : Fin m → PointCondition d X) (V : DottedSpace F) : Prop where
  nonempty : Nonempty (CoherentOrientation {J} Tα Tβ)
  exists_isClassMap : ∀ o : CoherentOrientation {J} Tα Tβ, ∃ q,
    V.IsClassMap (fun k => Finsupp.supported F F {x : ↥(Tα ∩ Tβ) | deg x = k})
      (signedDifferential F o J) q ∧
      ∀ k : Fin m, ∀ᵐ c : ℂ, V.IsDot (signedDifferential F o J) q k ((h k).dot F o J c)
  dot_eq_zero : ∀ p ≥ m, V.dot p = 0

/-- The cohomology with dots is unique. -/
theorem HasDots.isSame {F : Type} [Field F] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {deg : X → ℤ}
    {h : Fin m → PointCondition d X} {V W : DottedSpace F} (hV : HasDots F J Tα Tβ deg h V)
    (hW : HasDots F J Tα Tβ deg h W) : V.IsSame W 0 := by
  obtain ⟨o⟩ := hV.nonempty
  obtain ⟨q, hq, hqX⟩ := hV.exists_isClassMap o
  obtain ⟨q', hq', hqX'⟩ := hW.exists_isClassMap o
  refine hq.isSame hq' (.refl F _) (fun _ => rfl) (fun k z hz => by simpa using hz) fun p => ?_
  by_cases hp : p < m
  · obtain ⟨c, h1, h2⟩ := ((hqX ⟨p, hp⟩).and (hqX' ⟨p, hp⟩)).exists
    exact ⟨_, _, h1, h2, fun z _ => by simp⟩
  · exact ⟨0, 0, fun z _ => by simp [hV.dot_eq_zero p (not_lt.1 hp)],
      fun z _ => by simp [hW.dot_eq_zero p (not_lt.1 hp)], fun z _ => by simp⟩

end SeidelSmith
