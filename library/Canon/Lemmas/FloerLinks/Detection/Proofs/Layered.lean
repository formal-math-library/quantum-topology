/-
Layered presentations of knots and links, from the open ends of the lattice construction.
-/
import Canon.Bridge.Proofs.Knot.Genus
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.LinkEnd
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Collared
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Combine
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Covering
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Exact
import Canon.Lemmas.FloerLinks.Detection.SplitOfFree
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.ThickSurface

/-!
# Layered presentations of knots and of links that are not split

A layered presentation moves along isotopies of the link.  Every knot has a thick surface.
Granted that pieces can be collared and their sheets placed and split, that knots and links that
are not split have pieces with sampled starts and that sampled chains have covering paths, all
these links have layered presentations.

## Main definitions

* `FloerLinks.Detection.HasKnotStarts`, `FloerLinks.Detection.HasLinkStarts`

## Main results

* `FloerLinks.Detection.nonempty_layeredPresentation_of_isotopicB`
* `FloerLinks.Detection.exists_hasSampledChain`: granted collars, placed and split sheets and
  sampled starts, every knot and every link that is not split is isotopic to one with a sampled
  chain.
* `FloerLinks.Detection.nonempty_layeredPresentation_of_starts`: the hypothesis `hlayer` of
  `FloerLinks.Detection.twistedNonvanishing_of_layeredPresentation`.
-/

open Set Metric Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open FloerLinks.Lattice (CanBeCollared CanBePlaced CanBeSplit HasSampledStart HasSampledChain
  SampledChainsCover)

variable {l : ℕ}

/-- Layered presentations move along isotopies of links. -/
theorem nonempty_layeredPresentation_of_isotopicB
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (P : LayeredPresentation L) (h : L.IsotopicB L') : Nonempty (LayeredPresentation L') := by
  exact ⟨{ P with presents := P.presents.of_isotopic h }⟩

/-- For a thick surface of a knot of space some taut piece with connected edge, a suture and
nothing to fill has a sampled start for the knot. -/
def HasKnotStarts : Prop :=
  ∀ (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (height sign : EuclideanSpace ℝ (Fin 3) → ℝ),
    IsThickSurface ⟨k.toPeriodOne, rfl⟩ height sign →
    ∃ P : Piece SphereThree, P.IsTaut ∧ IsConnected P.edge ∧ P.sutures.Nonempty ∧
      P.filled = ∅ ∧ HasSampledStart k.toSphere P

/-- A link of at least two components that is not split has a taut first piece with a sampled
start, into which discs retreat. -/
def HasLinkStarts : Prop :=
  ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
    2 ≤ n → ¬ IsSplit L → ∃ P₀ : Piece SphereThree, P₀.IsTaut ∧ P₀.HasEdgeSutures ∧
      P₀.filled = ∅ ∧ P₀.sutures.Nonempty ∧ P₀.side ⊆ (L.complement : Set SphereThree) ∧
      Canon.Chartwise.DiscsRetreat (L.complement : Set SphereThree) P₀.side ∧
      HasSampledStart L P₀

variable (hcollar : CanBeCollared) (hplace : CanBePlaced) (hsplit : CanBeSplit)
  (hknot : HasKnotStarts) (hlink : HasLinkStarts)

include hcollar hplace hsplit hknot hlink

/-- **Knots and links that are not split are isotopic to ones with sampled chains**, granted
collars, placed and split sheets and sampled starts. -/
theorem exists_hasSampledChain (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (h : l = 1 ∨ 2 ≤ l ∧ ¬ IsSplit L) :
    ∃ L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
      L'.IsotopicB L ∧ HasSampledChain L' := by
  have hpass := Lattice.passesToParents hcollar hplace hsplit
  have hkeep := Lattice.finishedRegionsPersist
  have hexact := Lattice.finishedRegionsExact
  rcases h with rfl | ⟨hl, hs⟩
  · obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
    have hg : k.toPeriodOne.HasSeifertGenus (Knot.genus k) :=
      (Knot.Link.hasSeifertGenus_toPeriodOne_iff k).2 rfl
    obtain ⟨F, hF⟩ := hg.1
    obtain ⟨height, sign, hT⟩ := exists_isThickSurface (K := ⟨k.toPeriodOne, rfl⟩) F hg hF
    obtain ⟨P, ht, hE, hne, hf, hstart⟩ := hknot k height sign hT
    exact ⟨k.toSphere, hk.symm,
      Lattice.hasSampledChain_of_hierarchy hpass hexact hkeep ht hE hne hf hstart⟩
  · obtain ⟨P₀, ht, hE, hf, hne, hsub, hr, hstart⟩ := hlink l L hl hs
    exact ⟨L, Knot.Link.IsotopicB.refl L,
      Lattice.hasSampledChain_of_not_split hpass hexact hkeep (zero_lt_two.trans_le hl) hs ht hE
        hf hne hsub hr hstart⟩

/-- **Knots and links that are not split have layered presentations**, granted covering
paths of sampled chains. -/
theorem nonempty_layeredPresentation_of_starts
    (hcover : SampledChainsCover)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)
    (h : l = 1 ∨ 2 ≤ l ∧ ¬ IsSplit L) : Nonempty (LayeredPresentation L) := by
  obtain ⟨L', hiso, hchain⟩ := exists_hasSampledChain hcollar hplace hsplit hknot hlink L h
  obtain ⟨P⟩ := Lattice.nonempty_layeredPresentation_of_hasSampledChain hcover hchain
  exact nonempty_layeredPresentation_of_isotopicB P hiso

end FloerLinks.Detection
