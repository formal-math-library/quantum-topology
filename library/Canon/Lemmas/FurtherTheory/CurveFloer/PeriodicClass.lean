/-
The block of bigons of a class with a common period.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.PeriodicBlock
import Canon.Lemmas.FurtherTheory.CurveFloer.FiniteClass
import Canon.Lemmas.FurtherTheory.CurveFloer.PeriodicCrossings

/-!
# Classes with a common period

If the shifts that fix a label are the multiples of one shift with both coordinates non-zero, the
crossings with this label form a periodic meander in the chart in which the first lift is the axis.
So the block of the class has twice as much homology as the transport along that shift has fixed
vectors.

## Main results

* `FurtherTheory.CurveFloer.LiftedPair.finrank_homology_classMatrix_of_fixer_eq_zmultiples`
-/

open Module
open BorderedFloer BorderedFloer.CurveFloer BorderedFloer.CurveFloer.LiftedPair
open BorderedFloer.CurvePairing (homology)

noncomputable section

namespace FurtherTheory.CurveFloer.LiftedPair

variable {c c' : DecoratedCurve} {L : LiftedPair c.curve c'.curve}
  [Fintype (intersectionParameters c.curve c'.curve)]

open Classical in
/-- **A class with a common period** has twice as much homology as the transport along the period
has fixed vectors. -/
theorem finrank_homology_classMatrix_of_fixer_eq_zmultiples (htr : IsTransverse c.curve c'.curve)
    (h₁ : Function.Injective L.lift₁) (h₂ : Function.Injective L.lift₂) {g : FreeGroup (Fin 2)}
    {a : ℤ × ℤ} (ha₁ : 0 < a.1) (ha₂ : a.2 ≠ 0) (hg : L.fixer g = AddSubgroup.zmultiples a)
    (hne : (L.liftCrossings g).Nonempty) :
    finrank (ZMod 2) (homology (L.classMatrix g).vecMulLinear) =
      2 * finrank (ZMod 2) (LinearMap.ker (1 + transport c c' a).vecMulLinear) := by
  obtain ⟨p, w, z, hw, hz, hb⟩ := exists_periodicWalk c.isImmersed.2.1 c'.isImmersed.2.1
    c.isImmersed.2.2 c'.isImmersed.2.2 htr h₁ h₂
    (ne_one_of_injective L.isEquivariantCurve_lift₁ h₁) ha₁ ha₂
    (hg ▸ AddSubgroup.mem_zmultiples a) hne
  exact finrank_homology_classMatrix_of_walk (fun e => ha₂ (by rw [e]; rfl)) hg hw z hz hb

end FurtherTheory.CurveFloer.LiftedPair
