/-
The image of the cycle under the first band is no boundary.
-/
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Knot.BallSurface.Proofs.Khovanov.PartCode
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.DiscCycle

/-!
# The image of the cycle is no boundary

After the band move `b` the diagram is that of an unlink.  Seven bigons are cancelled one after
the other inside the cube, and the image of the cycle becomes one state in the part with three
crossings left, in which no state lies below it.

## Main results

* `FurtherProofs.HaydenSundberg.discImage_notMem_range`.
-/

noncomputable section

open Canon Canon.LinkHomology
open FarFloer.HaydenSundberg
open Knot.HaydenSundberg (knotCode)

namespace FurtherProofs.HaydenSundberg

/-- The diagram after the first band. -/
private abbrev discSaddled : LinkDiagram := discDiagram.saddle (discBand 0)

/-- The integers modulo two as a quotient of the Gaussian integers. -/
private def modTwo : GaussianInt →+* ZMod 2 :=
  Zsqrtd.lift ⟨1, by decide⟩

/-- The diagram after the first band is planar. -/
private theorem isPlanar_discSaddled : discSaddled.IsPlanar :=
  LinkDiagram.isPlanar_saddle (Diagram.PD.toLinkDiagram_isPlanar knotCode.1 knotCode.2)
    (discBand 0)

/-- A crossing of the diagram. -/
private abbrev crossing (c : ℕ) (h : c < 17 := by decide) : Fin discSaddled.numCrossings :=
  ⟨c, h⟩

set_option maxRecDepth 100000 in
/-- **The image of the cycle under the first band is no boundary.** -/
theorem discImage_notMem_range :
    codeChain GaussianInt (discDiagram.saddle (discBand 0)).toUnorientedDiagram discCycle ∉
      LinearMap.range (khovanovDifferential GaussianInt (discDiagram.saddle (discBand 0))) :=
  fun h => by
  have hE := readsEdges_discEdges' 0
  have hD := isPlanar_discSaddled
  have h₀ : IsPartBoundary GaussianInt discSaddled.toUnorientedDiagram (maskSet _ 0) (maskSet _ 0)
      (codeChain GaussianInt discSaddled.toUnorientedDiagram discCycle) := by
    have e : maskSet discSaddled.numCrossings 0 = ∅ := by
      ext i
      simp [mem_maskSet]
    rw [e]
    exact isPartBoundary_empty h
  have h₁ : IsPartBoundary GaussianInt discSaddled.toUnorientedDiagram (maskSet _ 32776)
      (maskSet _ 32768) (codeChain GaussianInt discSaddled.toUnorientedDiagram
        [((106916, 0), -1)]) :=
    isPartBoundary_of_cancelStep hE hD (crossing 3) (crossing 15) 0 (by decide) (by decide)
      (U := [((74148, 124515522497539534848), -1)]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h₀
  have h₂ : IsPartBoundary GaussianInt discSaddled.toUnorientedDiagram (maskSet _ 34952)
      (maskSet _ 32896) (codeChain GaussianInt discSaddled.toUnorientedDiagram
        [((106916, 0), -1)]) :=
    isPartBoundary_of_cancelStep hE hD (crossing 11) (crossing 7) 0 (by decide) (by decide)
      (U := []) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h₁
  have h₃ : IsPartBoundary GaussianInt discSaddled.toUnorientedDiagram (maskSet _ 104584)
      (maskSet _ 98432) (codeChain GaussianInt discSaddled.toUnorientedDiagram
        [((106916, 0), -1)]) :=
    isPartBoundary_of_cancelStep hE hD (crossing 12) (crossing 16) 0 (by decide) (by decide)
      (U := []) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h₂
  have h₄ : IsPartBoundary GaussianInt discSaddled.toUnorientedDiagram (maskSet _ 104652)
      (maskSet _ 98436) (codeChain GaussianInt discSaddled.toUnorientedDiagram
        [((106916, 0), -1)]) :=
    isPartBoundary_of_cancelStep hE hD (crossing 6) (crossing 2) 0 (by decide) (by decide)
      (U := []) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h₃
  have h₅ : IsPartBoundary GaussianInt discSaddled.toUnorientedDiagram (maskSet _ 104909)
      (maskSet _ 98437) (codeChain GaussianInt discSaddled.toUnorientedDiagram
        [((106661, 0), -1)]) :=
    isPartBoundary_of_cancelStep hE hD (crossing 8) (crossing 0) 2 (by decide) (by decide)
      (U := [((106660, 0), 1)]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h₄
  have h₆ : IsPartBoundary GaussianInt discSaddled.toUnorientedDiagram (maskSet _ 121325)
      (maskSet _ 114821) (codeChain GaussianInt discSaddled.toUnorientedDiagram
        [((123013, 0), 1)]) :=
    isPartBoundary_of_cancelStep hE hD (crossing 5) (crossing 14) 0 (by decide) (by decide)
      (U := [((106629, 0), -1)]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h₅
  have h₇ : IsPartBoundary GaussianInt discSaddled.toUnorientedDiagram (maskSet _ 130541)
      (maskSet _ 123013) (codeChain GaussianInt discSaddled.toUnorientedDiagram
        [((123013, 0), 1)]) :=
    isPartBoundary_of_cancelStep hE hD (crossing 10) (crossing 13) 0 (by decide) (by decide)
      (U := []) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) h₆
  exact not_isPartBoundary_of_partFunctional hE modTwo (F := [(123013, [0])]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h₇

end FurtherProofs.HaydenSundberg

end
