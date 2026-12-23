/-
The grading of the presentation that covering paths give a sampled chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Covering

/-!
# The grading of a covered chain

Refinements, moves and pushes keep the count of the first level of a sampled chain.  So, granted
covering paths, a link with a sampled chain of count `c` in its class has a layered presentation
with double grading the number of its components less `c`.

## Main results

* `FloerLinks.GrigsbyNi.exists_layeredPresentation_of_sampledChain`
-/

open Metric Grid.Cubical
open scoped Manifold
open FloerLinks.Detection FloerLinks.Lattice

namespace FloerLinks.GrigsbyNi

/-- **The count of a sampled chain is the grading**, granted covering paths. -/
theorem exists_layeredPresentation_of_sampledChain (hcover : SampledChainsCover) {l : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    {ι : Type} [Fintype ι] {lo hi : Vertex} {sq : ι → Square} {a : TongueState ι}
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (hS : a.S.Nonempty)
    (hK : IsCurveOf K a.S a.next) {c : ℚ} (hc : firstLevelCount a.S sq a.lev = c) :
    ∃ P : LayeredPresentation K, 2 * (P.doubleGrading : ℚ) = 2 * l - 2 * c := by
  obtain ⟨L, hiso, hclass⟩ := hK
  obtain ⟨ι', _, lo', hi', sq', a', b, path, hL, ha, hne, hp, hall, hacyclic, hmeet, hcount⟩ :=
    hcover L ι lo hi sq a h hS hclass
  obtain ⟨P, hP⟩ :=
    ha.exists_layeredPresentation_of_covering hL hne hp hall hacyclic hmeet
  refine ⟨{ P with presents := P.presents.of_isotopic hiso }, ?_⟩
  rw [← hc, ← hcount]
  exact hP

end FloerLinks.GrigsbyNi
