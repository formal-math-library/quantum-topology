/-
Layered presentations of knots and links.
-/
import Canon.Lemmas.FloerLinks.Detection.Layers.Proofs.KnotSurface
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.CanCollar
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.ChainsCovered
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.CanPlace
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Modelled
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabIsProduct
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.SplitZone
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.Knot
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.LinkStart

/-!
# Layered presentations

Sheets can be placed, regions can be collared, the children of a split are modelled, slabs are
products, split zones are entered, sampled starts exist and sampled chains have covering paths.
So all knots and all links that are not split have layered presentations, and for a knot
the surface of the first level gives one whose double grading is at least twice the genus.

## Main results

* `FloerLinks.Detection.nonempty_layeredPresentation`: the hypothesis `hlayer` of
  `FloerLinks.Detection.twistedNonvanishing_of_layeredPresentation`.
* `FloerLinks.Detection.exists_layeredPresentation_genus`: the hypothesis `hknot` of
  `FloerLinks.Detection.detects_trivialLink_of_layered`.
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- **Knots and links that are not split have layered presentations.** -/
theorem nonempty_layeredPresentation {l : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (h : l = 1 ∨ 2 ≤ l ∧ ¬ IsSplit L) : Nonempty (LayeredPresentation L) :=
  nonempty_layeredPresentation_of_starts Lattice.canBeCollared_closed Lattice.canBePlaced
    (Lattice.canBeSplit Lattice.childrenModelled Lattice.slabIsProduct
      (Lattice.splitZoneEntered Lattice.childrenModelled))
    hasKnotStarts hasLinkStarts Lattice.sampledChainsCover L h

/-- **Every knot has a layered presentation whose double grading is at least twice its genus.** -/
theorem exists_layeredPresentation_genus
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ P : LayeredPresentation K, 2 * (Knot.genus K : ℤ) ≤ P.doubleGrading := by
  obtain ⟨K', hiso', C, lo, hi, S, next, hS, hchain, L₀, hiso, hclass⟩ :=
    exists_hasSampledChain Lattice.canBeCollared_closed Lattice.canBePlaced
      (Lattice.canBeSplit Lattice.childrenModelled Lattice.slabIsProduct
        (Lattice.splitZoneEntered Lattice.childrenModelled))
      hasKnotStarts hasLinkStarts K (.inl rfl)
  exact exists_layeredPresentation_two_mul_genus_le
    (Lattice.sampledChainsCover L₀ C.squares lo hi (fun t => (t : Grid.Cubical.Square))
      ⟨S, next, fun t => C.orientation t, fun t => C.level t⟩ hchain hS hclass)
    (hiso.trans hiso')

end FloerLinks.Detection

end
