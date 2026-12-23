/-
The core loops of bands: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.Twist
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CyclicLoop
import Canon.Published2.DehnTwist.CoreLoop

/-!
# Core loops of bands

The core of an annular band as a loop is `Canon.IsAnnularBand.coreLoop` in the proofs, for open
bands, and `Published2.DehnTwist.AnnularBand.coreLoop` in the library, for closed ones.

## Main results

* `Published2.Links.DehnTwist.coreLoop_middleBand`: the loop of an open band is that of its closed
  part.
* `Published2.Links.DehnTwist.coreLoop_openBand`: the loop of a closed band is that of the open band
  inside it.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.DehnTwist

open Published2.DehnTwist (AnnularBand)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- The core of the closed part of an open band, in the coordinates of the band. -/
theorem core_middleBand {e : ℝ × ℝ → S} (he : Canon.IsAnnularBand (𝓡 2) e) (x : ℝ) :
    (middleBand he).core (Circle.exp (2 * Real.pi * x)) = e (x, 0) := by
  refine (middleBand_apply he x ⟨1 / 2, by norm_num, by norm_num⟩).trans (congrArg e ?_)
  norm_num

/-- **The core loop of an open band.**  For every open band the loop round its core in the sense of
the proofs is the official core loop of its closed part. -/
theorem coreLoop_middleBand {e : ℝ × ℝ → S} (he : Canon.IsAnnularBand (𝓡 2) e) :
    (middleBand he).coreLoop = he.coreLoop.cast (by simpa using core_middleBand he 0)
      (by simpa using core_middleBand he 0) := by
  ext t
  exact core_middleBand he t

/-- **The core loop of a closed band.**  For every official annular band the official core loop is
the loop round the core, in the sense of the proofs, of the open band inside it. -/
theorem coreLoop_openBand (b : AnnularBand (𝓡 2) S) :
    (isAnnularBand_openBand b).coreLoop = b.coreLoop.cast (by simpa using openBand_zero b 0)
      (by simpa using openBand_zero b 0) := by
  ext t
  exact openBand_zero b t

end Published2.Links.DehnTwist
