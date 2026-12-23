/-
Numbers of trajectories of the perturbed Chern-Simons function over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Number
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SliceClock
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Numbers of trajectories

The trajectories of the perturbed Chern-Simons function between two critical classes are counted
with signs.  A trajectory may be moved in time, so it is counted when a clock shows a given time.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.IsIndicator S Z`: functions which tell the critical classes
  apart.
* `FurtherProofs.Orbifold.SliceDatum.HasNumber o s t f n`: the number of the trajectories at which
  a function vanishes.
* `FurtherProofs.Orbifold.SliceDatum.IsCount o n`: the numbers of trajectories.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- The function of the slice term `S` is one near the classes in `Z` and zero near all others. -/
def IsIndicator (S : SliceTerm N.bundle) (Z : Set N.CriticalClass) : Prop :=
  ∃ δ > 0, ∀ A, N.bundle.IsConnection A → ∀ s, N.IsNear δ A s → S.function A = Z.indicator 1 s

theorem IsClock.isIndicator {S : SliceTerm N.bundle} {t : N.CriticalClass} (h : N.IsClock S t) :
    IsIndicator S {t}ᶜ := by
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun A hA s hs => ?_⟩
  by_cases hst : s = t
  · exact ((h A hA).1 (hst ▸ hs)).trans (indicator_of_notMem (s := {t}ᶜ) (not_not.2 hst) 1).symm
  · exact ((h A hA).2 s hst hs).trans (indicator_of_mem (s := {t}ᶜ) hst 1).symm

/-- The trajectories from `s` to `t` at which the function `f` vanishes are regular, and their
number is `n`. -/
def HasNumber (o : N.Signs) (s t : N.CriticalClass) (f : (ℝ × N.Slice → FormSpace) → ℝ) (n : ℤ) :
    Prop :=
  let P := (N.family Unit).problem fun _ A => f A
  let K := {z : Unit × (ℝ × N.Slice → FormSpace) | z.2 ∈ N.cylinder.withLimits (limits s t)}
  P.IsRegularTo K 0 ∧ P.number K (o (limits s t)).sgn = n

/-- With the signs `o` the number of trajectories from `s` to `t` is `n s t`.  A trajectory may be
moved in time.  It is counted when its clock shows `c`.  This is near the time `R` at which it
leaves or enters `Z`, as the window is large and `c` is near its size `ρ`. -/
structure IsCount (o : N.Signs) (n : N.CriticalClass → N.CriticalClass → ℤ) : Prop where
  outgoing {S : SliceTerm N.bundle} {Z : Set N.CriticalClass} : IsIndicator S Z →
    ∀ᶠ ρ : ℝ in atTop, ∀ c ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t,
      HasNumber o s t (fun A => N.cylinder.clock (k := .inr 0) S ρ R A - c)
        ((Z.indicator 1 s - Z.indicator 1 t) * n s t)
  incoming {S : SliceTerm N.bundle} {Z : Set N.CriticalClass} : IsIndicator S Z →
    ∀ᶠ ρ : ℝ in atTop, ∀ c ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t,
      HasNumber o s t (fun A => N.cylinder.clock (k := .inl 0) S ρ R A - c)
        ((Z.indicator 1 s - Z.indicator 1 t) * n s t)

end FurtherProofs.Orbifold.SliceDatum
