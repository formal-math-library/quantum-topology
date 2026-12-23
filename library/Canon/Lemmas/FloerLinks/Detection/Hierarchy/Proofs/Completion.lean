/-
Lattice completions along the hierarchy of a piece in a link complement.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.LinkHierarchy
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model

/-!
# Lattice completions with several edge components

Granted that lattice completions pass to parents, a taut piece in a link complement has them.

## Main results

* `FloerLinks.Lattice.hasCompletion_of_linkHierarchy`
-/

open Set Canon Canon.Sutured

namespace FloerLinks.Lattice

/-- **Lattice completions along the hierarchy in a link complement**, granted that they pass to
parents: a taut piece with sutures on every component of its edge and none to fill has them, in a
connected open part of the sphere in which spheres bound balls and from which discs retreat into
it. -/
theorem hasCompletion_of_linkHierarchy (h : PassesToParents) {W : Set SphereThree} (hW : IsOpen W)
    (hWc : IsConnected W) (hB : Chartwise.SpheresBoundBalls W) {P₀ : Piece SphereThree}
    (h₀ : P₀.IsTaut) (hE₀ : P₀.HasEdgeSutures) (hf₀ : P₀.filled = ∅) (hne : P₀.edge.Nonempty)
    (hsub : P₀.side ⊆ W) (hr : Chartwise.DiscsRetreat W P₀.side) : HasCompletion P₀ :=
  h.collar P₀ h₀ hE₀ hf₀ fun P₁ hP₁ =>
    Detection.property_of_linkHierarchy hW hWc hB (hP₁.isTaut h₀) (hP₁.hasEdgeSutures hE₀)
      (hP₁.2.1.trans hf₀) (by rwa [hP₁.edge_eq]) (by rwa [hP₁.side_eq]) (by rwa [hP₁.side_eq])
      (fun P φ ε ht hE hf hs hm hrim hε hC => h.step P φ ε ht hE hf hs hm hrim hε hC)
      fun _ ht he hs => (hasCompletion_of_ball ht he hs).collared

end FloerLinks.Lattice
