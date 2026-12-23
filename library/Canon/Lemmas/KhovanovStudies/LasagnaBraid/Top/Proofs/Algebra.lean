/-
Foam algebras factor through the symmetric groups, given the birth-death homotopy.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.SweepWindows
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Top.Proofs.Factors
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Top.Proofs.SweepData

/-!
# The braids of foam algebras from the homotopy of a birth and a death

The windows at the contacts of a sweep exist, so the braids of the cables of a foam algebra act
through the symmetric groups once the maps of a birth and of a death, joined by twin maps, agree
up to homotopy with those of the switched pair.

## Main result

* `KhovanovStudies.LasagnaBraid.factorsThroughSymmetricGroups_of_birthDeath`: **the factorisation.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot
open FloerLinks FloerLinks.Sweep FloerLinks.LocalMaps
open Lasagna Lasagna.CableBraid FurtherProofs.LasagnaBraid
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- **The braids of the cables of a foam algebra act through the symmetric groups**, given the
homotopy of the maps of a birth and of a death joined by twin maps. -/
theorem factorsThroughSymmetricGroups_of_birthDeath {N : ℕ} (hN : 2 ≤ N)
    (halg : ∀ {n : ℕ} {L₀ L₁ L₂ L₃ R₀ R₁ R₂ R₃ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
      (a : SameLink.Drawing L₀) (ha : Draws a.diagram R₀ a.chart) (b : SameLink.Drawing L₁)
      (x y : Fin b.diagram.numCrossings) (hb : Draws (switchAt b.diagram {x, y}) R₁ b.chart)
      (U : Set (ℝ × ℝ)) (F : GradedChainMap N a.diagram b.diagram 0)
      (G : GradedChainMap N a.diagram (switchAt b.diagram {x, y}) 0)
      (a' : SameLink.Drawing L₂) (x' y' : Fin a'.diagram.numCrossings)
      (ha' : Draws (switchAt a'.diagram {x', y'}) R₂ a'.chart) (b' : SameLink.Drawing L₃)
      (hb' : Draws b'.diagram R₃ b'.chart) (U' : Set (ℝ × ℝ))
      (F' : GradedChainMap N a'.diagram b'.diagram 0)
      (G' : GradedChainMap N (switchAt a'.diagram {x', y'}) b'.diagram 0)
      (hi lo : Fin n) (forth : Bool)
      (H : GradedChainMap N b.diagram a'.diagram 0)
      (H' : GradedChainMap N (switchAt b.diagram {x, y}) (switchAt a'.diagram {x', y'}) 0),
      IsBirthData N a ha b x y hb U F G hi lo forth →
      IsDeathData N a' x' y' ha' b' hb' U' F' G' hi lo (!forth) → hi ≠ lo →
      IsPairCarried N b.diagram a'.diagram x y x' y' H H' →
      IsPowerNormal 0 H → IsPowerNormal 0 H' → CarriesDots N b a' H →
      CarriesDots N (switchedDrawing b {x, y} hb) (switchedDrawing a' {x', y'} ha') H' →
      FoamKom.IsHomotopic (FoamKom.compose (FoamKom.compose F H) F')
        (FoamKom.compose (FoamKom.compose G H') G'))
    {A : Theory.{0} ℂ N} (hA : IsFoamKhRAlgebra A) {m : ℕ}
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) : A.FactorsThroughSymmetricGroups T k :=
  factorsThroughSymmetricGroups_of_sweeps hN
    (fun {_ _} _ _ {_ _ _ _ _ _ _ _ _ _} _ _ hdir _ _ hfine =>
      exists_oneMap_of_windows N ℂ halg hN hfine hdir (exists_sweepWindows hN hfine hdir))
    hA T k

end KhovanovStudies.LasagnaBraid

end
