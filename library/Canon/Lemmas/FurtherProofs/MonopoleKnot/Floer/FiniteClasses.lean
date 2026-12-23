/-
Regular data of monopole Floer theory have finitely many classes of critical points.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.System
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular

/-!
# Classes of critical points

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.finite_criticalClass`: there are finitely many
  classes.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **There are finitely many classes of critical points.** -/
theorem SliceDatum.IsRegular.finite_criticalClass {D : SliceDatum} (hD : D.IsRegular) :
    Finite D.CriticalClass := by
  obtain ⟨S, hS⟩ := hD.isMorse.exists_isStationarySystem D.contMDiff_field D.field_ne_zero D.isTame
  have := hS.finite.to_subtype
  choose x hx using fun a : D.CriticalClass => a.exists_isRepresentedBy
  choose s hs _ using fun a =>
    hS.existsUnique (x a) (mem_univ _) (hx a).isMonopole.toIsStationary
  refine .of_injective (fun a => (⟨s a, (hs a).1⟩ : S)) fun a b h => ?_
  obtain ⟨_, hg, ha⟩ := (hs a).2
  obtain ⟨_, hg', hb⟩ := (hs b).2
  have h1 := (hx b).gaugeField hg'
  rw [hb, ← show s a = s b from congrArg Subtype.val h, ← ha] at h1
  exact ((hx a).gaugeField hg).eq h1

end FurtherProofs.MonopoleKnot
