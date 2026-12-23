/-
Lemmas only: the two signs of a sampled start bound the double grading of the link.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.Bound
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.CoveredGrading
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.HierarchyCount
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.NegatedStart

/-!
# The two halves of a start

A sampled start on a signed interface gives, through the hierarchy and the covering paths, a
layered presentation of the link whose grading is read off the count of its positive squares.
The start with the signs negated gives one of the reversed link with the count of the negative
squares.  So when the two counts add up to twice an integer `χ` with `-χ ≤ a`, the double grading
of every layered presentation of the link is at most `a` plus the number of components.

## Main results

* `FloerLinks.GrigsbyNi.exists_layeredPresentation_of_sampledStart`
* `FloerLinks.GrigsbyNi.doubleGrading_le_of_sampledStart`
-/

noncomputable section

open Set Metric Canon Canon.Sutured Grid Grid.Cubical
open scoped Manifold ContDiff
open FloerLinks.Detection FloerLinks.Lattice

namespace FloerLinks.GrigsbyNi

variable {l : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
  {N : ℕ} {c₀ : Vertex} {W : Piece SphereThree} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- **A sampled start gives a presentation with its count**, granted completions of its piece
and covering paths. -/
theorem exists_layeredPresentation_of_sampledStart (hexact : FinishedRegionsExact)
    (hkeep : FinishedRegionsPersist) (hcover : SampledChainsCover) {L : Layout}
    (hs : IsSampledStart N L c₀ W) (hW : HasCompletion W) (hcurve : IsCurve S next)
    (hb : ∀ u v, ∑ s ∈ L.squares.filter (fun s => L.level s = 0),
      (L.orientation s : ℤ) * s.boundary u v = curveChain S next u v)
    (hK : IsCurveOf K S next) :
    ∃ Q : LayeredPresentation K, (2 * Q.doubleGrading : ℚ) = 2 * l -
      2 * firstLevelCount S (fun t : L.squares => (t : Square)) (fun t => L.level t) := by
  obtain ⟨L', lo, hi, S', next', hne, hchain, hof, hcount⟩ :=
    hs.exists_isSampledChain_count hexact hkeep hW hcurve hb hK
  exact exists_layeredPresentation_of_sampledChain hcover
    (a := ⟨S', next', fun t : L'.squares => L'.orientation t, fun t => L'.level t⟩)
    hchain hne hof hcount

/-- **The two signs of a start bound the grading**: for a link that is not split, granted the
lattice hierarchy and covering paths, a sampled start on a signed interface whose two counts add
up to `2 χ` with `-χ ≤ a` bounds the double grading of every layered presentation by `a + l`. -/
theorem doubleGrading_le_of_sampledStart (hpass : PassesToParents)
    (hexact : FinishedRegionsExact) (hkeep : FinishedRegionsPersist)
    (hcover : SampledChainsCover) (hl : 0 < l)
    (hsplit : ¬ ∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
      K.IsotopicB L₀.toSphere ∧ L₀.IsSplitLink)
    (h₀ : W.IsTaut) (hE₀ : W.HasEdgeSutures) (hf₀ : W.filled = ∅) (hne : W.sutures.Nonempty)
    (hsub : W.side ⊆ (K.complement : Set SphereThree))
    (hr : Chartwise.DiscsRetreat (K.complement : Set SphereThree) W.side)
    {P : Finset Vertex} {σ : Square → Bool} (h : IsTwoSided P) (hσ : IsLayeredSign P σ)
    (hmixed : ∀ s ∈ outerFaces P, ∃ t ∈ outerFaces P, σ t ≠ σ s ∧ EdgeChained P s t)
    (hc₀ : c₀ ∉ P) (hstart : IsSampledStart N (signedLayout P σ) c₀ W)
    (hcurve : IsCurve S next)
    (hb : ∀ u v, ∑ s ∈ (signedLayout P σ).squares.filter
        (fun s => (signedLayout P σ).level s = 0),
      ((signedLayout P σ).orientation s : ℤ) * s.boundary u v = curveChain S next u v)
    (hK : IsCurveOf K S next) {χ : ℤ} {a : ℕ}
    (hsum : firstLevelCount S (fun t : (signedLayout P σ).squares => (t : Square))
        (fun t => (signedLayout P σ).level t) +
      firstLevelCount S (fun t : (signedLayout P fun s => !σ s).squares => (t : Square))
        (fun t => (signedLayout P fun s => !σ s).level t) = 2 * χ)
    (hχ : -χ ≤ a) (Q : LayeredPresentation K) : Q.doubleGrading ≤ a + l := by
  obtain ⟨hstart', hcurve', hb', hK', -⟩ :=
    h.hasSampledStart_not hσ hmixed hc₀ hstart hcurve hb hK
  have hEn : W.neg.HasEdgeSutures := by
    unfold Piece.HasEdgeSutures
    rw [Piece.sutures_neg]
    exact hE₀
  refine Q.doubleGrading_le_of_halves hsum hχ
    (exists_layeredPresentation_of_sampledStart hexact hkeep hcover hstart
      (hasCompletion_of_not_split hpass hl hsplit h₀ hE₀ hf₀ hne hsub hr) hcurve hb hK)
    (exists_layeredPresentation_of_sampledStart hexact hkeep hcover hstart'
      (hasCompletion_of_not_split hpass hl hsplit h₀.neg hEn hf₀
        (by rwa [Piece.sutures_neg]) hsub hr) hcurve' hb' hK')

end FloerLinks.GrigsbyNi

end
