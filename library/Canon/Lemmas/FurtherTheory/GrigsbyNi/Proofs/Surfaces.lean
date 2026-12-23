/-
Lemmas only: a copy of the development in GrigsbyNi/Assembly/Proofs/Surfaces
over the quick check of stars.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CanSplit
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Proofs.ChainsCovered
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Collared
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Combine
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Exact
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CanPlace
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Modelled
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabIsProduct
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.SplitZone
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.Knot
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.LinkStart
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Linking
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Main
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Twists
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Word
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GoalM
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthTwist
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedPage
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.Seifert
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.Push

/-!
# Braid detection from surfaces of twisted closures

Rank one of closing data gives a word whose twists at the cut strands present the twisted closures
with their axis.  Its codes have top dimension one, so one class of marks.  If pieces can be
collared, twisted closures have surfaces that read the double grading, and their bounds
grow by at most `n - 1` for each step of the class.  So some twist and its opposite have small
bounds, and rank one detects braids.

## Main results

* `FurtherTheory.GrigsbyNi.braidDetection_of_collared`
-/

noncomputable section

open Set Metric Module Knot Diagram KhovanovB Canon Canon.Sutured Manifold3.DoubleSum
open Grid.BraidGrid FloerLinks.Detection FloerLinks.GrigsbyNi.Twisting
open scoped Manifold ContDiff Real

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.GrigsbyNi

/-- **Rank one detects braids**, granted that pieces can be collared. -/
theorem braidDetection_of_collared
    (hcollar : Lattice.CanBeCollared)
    {n c : ℕ} (T : BalancedTangle n c) (hT : T.IsUpwardOriented) (hP : T.HasMatchedEnds) :
    (∃ A : AnnularPD, T.IsClosureDiagram A) ∧
      ∀ A : AnnularPD, T.IsClosureDiagram A →
        finrank (ZMod 2) (tangleSKh (ZMod 2) n A) = 1 →
          ∃ B : BalancedTangle n c, B.IsBraid ∧ T.IsotopicRelBoundary B := by
  have hplace : Lattice.CanBePlaced := Lattice.canBePlaced
  have hsplit : Lattice.CanBeSplit := Lattice.canBeSplit Lattice.childrenModelled
    Lattice.slabIsProduct (Lattice.splitZoneEntered Lattice.childrenModelled)
  refine braidDetection_of_bounds (fun {n} hn D hrank => ?_) T hT hP
  obtain ⟨m, hnm, w, f, L₀, C, K, hL₀, hC, hK, -, hiso, hu⟩ := exists_braidForm D hrank
  refine exists_bounds_of_twists D.strandFamily hn hnm (w := w) (fun N => ?_)
    (fun u h => (hu u h).1) (fun u h => ?_)
    (Bd := fun L a => ∃ (T : Tube L) (E : Piece SphereThree) (φ : SphereThree → ℂ),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        IsLinkExterior L T.circleTube E φ ∧ EulerBound (sheet E.height φ) a)
    (fun N r L hL => ?_) (fun N r L hL a ha P => ?_)
    (exists_surface_growth (isRisingFamily_strandFamily D) hn)
  · obtain ⟨C', K', L', h⟩ := Twisting.exists_twistedPush hnm hn hC hK hL₀ hiso N
    exact ⟨f, C', K', L', h⟩
  · obtain ⟨-, S, hS, hb, htop⟩ := hu u h
    exact Braided.hasOneMarkClass_of_topDim_eq_one hS hb hn htop
  · obtain ⟨P, T, E, φ, a, h₁, h₂, h₃, h₄⟩ := exists_exterior_of_starts hcollar hplace hsplit
      hasKnotStarts hasLinkStarts FurtherTheory.GrigsbyNi.sampledChainsCover L (two_le_numCycles_add_one _ hn)
      hL.not_isSplit (hL.exists_sphereLinkingNumber_ne_zero hn)
    exact ⟨P, a, ⟨T, E, φ, h₁, h₂, h₃⟩, h₄⟩
  · obtain ⟨T, E, φ, h₁, h₂, h₃⟩ := ha
    exact doubleGrading_le_of_eulerBound (Lattice.passesToParents hcollar hplace hsplit)
      Lattice.finishedRegionsExact Lattice.finishedRegionsPersist FurtherTheory.GrigsbyNi.sampledChainsCover
      (two_le_numCycles_add_one _ hn) hL.not_isSplit T h₁ h₂ h₃ P

end FurtherTheory.GrigsbyNi

end
