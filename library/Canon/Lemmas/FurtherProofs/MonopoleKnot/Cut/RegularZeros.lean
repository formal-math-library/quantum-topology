/-
Regular zeros of sections over the monopoles of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.NeckSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SignSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.ZeroPair

/-!
# Regular zeros of sections

Two sections `F` and `G` of a line bundle over the fields of a four-manifold with ends give
conditions on monopoles with one more parameter.  If the solutions are regular, then `F` has regular
zeros on the moduli spaces of dimension at most two, and `G` does not vanish there.  The zeros on
the moduli spaces of dimension two are counted with signs.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.constant P Λ`: the equations `P` with parameters
  on which they do not depend.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularZeros P W F G`: the zeros are regular.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.SignSystem.zeroNumber`: their number.
-/

open scoped Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ}

/-- The equations with parameters on which they do not depend. -/
def Family.constant (P : S.Family Unit) (Λ : Type*) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] :
    S.Family Λ :=
  P.comp (f := fun _ => ()) contDiff_const

/-- The zeros of `F` on the monopoles of dimension at most two are regular, and `G` does not vanish
there. -/
def Family.HasRegularZeros (P : S.Family Unit) (W : S.Ends N ε) (F G : (M → PairSpace) → ℂ) :
    Prop :=
  (P.constant (Unit × ℝ)).IsRegularOver W (fun l v => zeroPair (F v) (G v) l.2) {l | |l.2| < 1} 0

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- The number of monopoles of dimension two with the limits `x` on which `F` vanishes. -/
def Ends.SignSystem.zeroNumber {W : S.Ends N ε} {r : κ → ℕ}
    {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs} (τ : W.SignSystem r d o₀)
    {P : S.Family Unit} (hP : P.IsOver W) (F G : (M → PairSpace) → ℂ)
    (x : ∀ k, (N k).CriticalClass) : ℤ :=
  ((P.constant (Unit × ℝ)).problem fun l v => zeroPair (F v) (G v) l.2).number
    {z | z.2 ∈ withLimits W.toEnd x ∧ |z.1.2| < 1}
      (τ.signs (P := P.constant (Unit × ℝ)) (hP.comp contDiff_const).isCylindrical x).sgn

end FurtherProofs.MonopoleKnot.SpincBundle
