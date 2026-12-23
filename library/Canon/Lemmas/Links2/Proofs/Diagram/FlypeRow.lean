import Canon.Bridge.Proofs.Diagram.FlypeRow
import Canon.Lemmas.Links2.Proofs.Diagram.TangleSum
import Canon.Lemmas.Links2.Proofs.VirtualTangle.Rational

/-!
# The diagram before a flype

Before a flype the proofs have the closure of a tangle, a crossing and a tangle in a row,
`Canon.FlypeRow.before`.  It is the official numerator closure of the sum of the three tangle
diagrams, for all planar codes of tangles.

## Main results

* `Published2.Links.TangleSum.isIso_before`: the two closures agree.
* `Published2.Links.TangleSum.exists_iso_before`: all planar codes of tangles are covered.
-/

open Canon
open Canon.UnorientedVirtualTangleDiagram hiding rationalTangle
open Diagram (numerator rationalTangle tangleSum)

namespace Published2.Links.TangleSum

variable {A C : UnorientedVirtualTangleDiagram 4}

/-- The tangle of one crossing is the rational tangle `1` or `-1`. -/
theorem isIso_singleCrossing (p : Bool) :
    (singleCrossing p).IsIso (rationalTangle [if p then 1 else -1]).toUnoriented := by
  cases p
  · exact ⟨rfl, Equiv.refl _, fun _ => false, by decide⟩
  · exact ⟨rfl, Equiv.refl _, fun _ => true, by decide⟩

/-- **The diagram before a flype** of the proofs is the official numerator closure of the sum of
the two tangles with a crossing between them. -/
theorem isIso_before {S T : TangleB.PD 2 2} (hA : A.IsIso S.toUnoriented)
    (hC : C.IsIso T.toUnoriented) (p : Bool) :
    (FlypeRow.before A C p).IsIso
      (numerator (tangleSum (tangleSum S (rationalTangle [if p then 1 else -1])) T)).toUnoriented :=
  Diagram.isIso_numeratorClosure_toUnoriented
    (isIso_sum_tangleSum (isIso_sum_tangleSum hA (isIso_singleCrossing p)) hC)

/-- Planar codes `A` and `C` are those of plane tangle diagrams, and the code before the flype is
that of the official diagram. -/
theorem exists_iso_before (hA : A.IsPlanar) (hC : C.IsPlanar) (p : Bool) :
    ∃ (S T : TangleB.PD 2 2) (h : (FlypeRow.before A C p).IsPlanar),
      S.toUnoriented = A ∧ T.toUnoriented = C ∧ (Diagram.PD.ofUnoriented _ h).Iso
        (numerator (tangleSum (tangleSum S (rationalTangle [if p then 1 else -1])) T)) := by
  have hS := VirtualTangle.toUnoriented_ofUnoriented (a := 2) (b := 2) A hA
  have hT := VirtualTangle.toUnoriented_ofUnoriented (a := 2) (b := 2) C hC
  have hiso := isIso_before (A := A) (C := C) (by rw [hS]; exact isIso_refl A)
    (by rw [hT]; exact isIso_refl C) p
  have hplanar := hiso.isPlanar_iff.2 (Diagram.PD.isPlanar_toUnoriented _)
  exact ⟨_, _, hplanar, hS, hT, (hiso.iso_ofUnoriented hplanar
    (Diagram.PD.isPlanar_toUnoriented _)).trans (Diagram.PD.iso_ofUnoriented_toUnoriented _)⟩

end Published2.Links.TangleSum
