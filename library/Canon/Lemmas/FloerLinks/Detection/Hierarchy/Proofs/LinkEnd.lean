/-
A link that is not split has a sampled chain, granted the step, the start and exact regions.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.Completion
import Canon.Lemmas.FloerLinks.Detection.Proofs.Irreducible
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.KnotEnd
import Canon.Lemmas.Alexander.LinkAbelianization

/-!
# The lattice end of the hierarchy for links

In the complement of a link that is not split spheres bound balls, so a taut first piece there,
into which discs retreat, has lattice completions once they pass to parents.  A sampled start of
it then gives a sampled chain of the link.

## Main results

* `FloerLinks.Lattice.hasCompletion_of_not_split`
* `FloerLinks.Lattice.hasSampledChain_of_not_split`: the link end.
-/

noncomputable section

open Set Metric Canon Canon.Sutured Grid.Cubical
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The first piece of a link that is not split has lattice completions**, granted that they
pass to parents. -/
theorem hasCompletion_of_not_split (hpass : PassesToParents) (hn : 0 < n)
    (hs : ¬ ∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      K.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink) {P₀ : Piece SphereThree}
    (h₀ : P₀.IsTaut) (hE₀ : P₀.HasEdgeSutures) (hf₀ : P₀.filled = ∅) (hne : P₀.sutures.Nonempty)
    (hsub : P₀.side ⊆ (K.complement : Set SphereThree))
    (hr : Chartwise.DiscsRetreat (K.complement : Set SphereThree) P₀.side) : HasCompletion P₀ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have := K.pathConnectedSpace_complement_sphere
  have hc : IsConnected (K.complement : Set SphereThree) :=
    isConnected_iff_connectedSpace.2 inferInstance
  exact hasCompletion_of_linkHierarchy hpass K.complement.isOpen hc
    (Detection.spheresBoundBalls_complement_of_not_split hn hs) h₀ hE₀ hf₀
    (hne.mono fun _ hx => hx.1) hsub hr

/-- **The link end**: the first piece of a link that is not split, granted completions passing
to parents, exact and persisting finished regions and a sampled start of it, gives a sampled
chain of the link. -/
theorem hasSampledChain_of_not_split (hpass : PassesToParents) (hexact : FinishedRegionsExact)
    (hkeep : FinishedRegionsPersist) (hn : 0 < n)
    (hs : ¬ ∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      K.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink) {P₀ : Piece SphereThree}
    (h₀ : P₀.IsTaut) (hE₀ : P₀.HasEdgeSutures) (hf₀ : P₀.filled = ∅) (hne : P₀.sutures.Nonempty)
    (hsub : P₀.side ⊆ (K.complement : Set SphereThree))
    (hr : Chartwise.DiscsRetreat (K.complement : Set SphereThree) P₀.side)
    (hstart : HasSampledStart K P₀) : HasSampledChain K :=
  hasSampledChain_of_hasCompletion hexact hkeep
    (hasCompletion_of_not_split hpass hn hs h₀ hE₀ hf₀ hne hsub hr) hstart

end FloerLinks.Lattice

end
