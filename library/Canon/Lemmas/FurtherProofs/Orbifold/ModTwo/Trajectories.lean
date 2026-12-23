/-
Numbers of trajectories modulo two over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Trajectories
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Level

/-!
# Numbers of trajectories modulo two

The trajectories of the perturbed Chern-Simons function between two critical classes are counted
modulo two.  So no orientations are needed.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.HasNumberModTwo s t f n`: the number of the trajectories at
  which a function vanishes.
* `FurtherProofs.Orbifold.SliceDatum.IsCountModTwo n`: the numbers of trajectories.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- The trajectories from `s` to `t` at which the function `f` vanishes are regular, and their
number is `n` modulo two. -/
def HasNumberModTwo (s t : N.CriticalClass) (f : (ℝ × N.Slice → FormSpace) → ℝ) (n : ZMod 2) :
    Prop :=
  let P := (N.family Unit).problem fun _ A => f A
  let K := {z : Unit × (ℝ × N.Slice → FormSpace) | z.2 ∈ N.cylinder.withLimits (limits s t)}
  P.IsRegularTo K 0 ∧ P.parity K = n

/-- The number of trajectories from `s` to `t` is `n s t` modulo two.  A trajectory may be moved in
time.  It is counted when its clock shows `c`.  This is near the time `R` at which it leaves or
enters `Z`, as the window is large and `c` is near its size `ρ`. -/
structure IsCountModTwo (n : N.CriticalClass → N.CriticalClass → ZMod 2) : Prop where
  outgoing {S : SliceTerm N.bundle} {Z : Set N.CriticalClass} : IsIndicator S Z →
    ∀ᶠ ρ : ℝ in atTop, ∀ c ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t,
      HasNumberModTwo s t (fun A => N.cylinder.clock (k := .inr 0) S ρ R A - c)
        ((Z.indicator 1 s - Z.indicator 1 t) * n s t)
  incoming {S : SliceTerm N.bundle} {Z : Set N.CriticalClass} : IsIndicator S Z →
    ∀ᶠ ρ : ℝ in atTop, ∀ c ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t,
      HasNumberModTwo s t (fun A => N.cylinder.clock (k := .inl 0) S ρ R A - c)
        ((Z.indicator 1 s - Z.indicator 1 t) * n s t)

end FurtherProofs.Orbifold.SliceDatum
