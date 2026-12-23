/-
Lemmas only: reversing every component of a link keeps the top total Alexander grading.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.TopGrading
import Canon.Lemmas.Grid.ComponentEquiv
import Canon.Lemmas.Grid.SymmetryHomology
import Canon.Lemmas.GridConcordance.Symmetry.Presentation

/-!
# Reversal and the top total grading

The transpose of a diagram of a link is one of the link with every component reversed
(`GridConcordance.presents_transpose`), and it has the same tilde homology in every
bidegree.  So the reversed link has the same top, and its layered presentations the same double
grading.

## Main results

* `Grid.Diagram.next_exchange`: the diagram with the decorations exchanged runs backwards.
* `Grid.Diagram.IsTopTotalGrading.transpose`: the transpose has the same top.
* `Grid.Diagram.IsTopTotalGrading.of_presents_reverse`: so has every diagram of the reverse.
* `FloerLinks.Detection.LayeredPresentation.doubleGrading_reverse`
-/

open scoped Manifold ContDiff
open Metric

namespace Grid.Diagram

variable {n : ℕ} {G E : Diagram n}

/-- With the decorations exchanged the link runs backwards through the columns. -/
theorem next_exchange (hO : E.O = G.X) (hX : E.X = G.O) : E.next = G.next⁻¹ := by
  rw [next, next, hO, hX, mul_inv_rev, inv_inv]

/-- **The diagram with the decorations exchanged presents the reversed link**, with the same
marked columns. -/
theorem PresentsAt.exchange {l : ℕ} {marked : Fin l → Fin n}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (h : G.PresentsAt marked K) (hO : E.O = G.X) (hX : E.X = G.O) :
    E.PresentsAt marked K.reverse := by
  obtain ⟨O, X, hOX⟩ := E
  subst hO hX
  exact GridConcordance.presentsAt_swapMarks h

/-- **The transpose has the same top.** -/
theorem IsTopTotalGrading.transpose {k : Type*} [CommRing k] {S : SignAssignment n} {g : ℤ}
    (h : G.IsTopTotalGrading k S.sign Finset.univ g) (S' : SignAssignment n) :
    G.transpose.IsTopTotalGrading k S'.sign Finset.univ g := by
  obtain ⟨ε, hε⟩ := G.exists_equiv_component_transpose
  have key : ∀ d (s : G.transpose.Component → ℚ),
      Nonempty (G.gridHomology k S.sign Finset.univ d (fun c => s (ε c)) ≃ₗ[k]
        G.transpose.gridHomology k S'.sign Finset.univ d s) := fun d s => by
    have := nonempty_gridHomology_linearEquiv_of_inv k (G := G) (G' := G.transpose) rfl rfl S S'
      Finset.univ d (s := fun c => s (ε c)) (s' := s) fun i => congrArg s (hε i).symm
    rwa [Finset.map_univ_equiv] at this
  obtain ⟨h, d, s, hs, hne⟩ := h
  refine ⟨fun d' s' hlt => ?_, d, fun c => s (ε.symm c), ?_, ?_⟩
  · obtain ⟨f⟩ := key d' s'
    have := h d' (fun c => s' (ε c)) (hlt.trans_eq (ε.sum_comp s').symm)
    exact f.symm.toEquiv.subsingleton
  · rw [← hs]
    exact ε.symm.sum_comp s
  · obtain ⟨f⟩ := key d fun c => s (ε.symm c)
    rw [show (fun c => s (ε.symm (ε c))) = s from funext fun c => by rw [ε.symm_apply_apply]] at f
    exact f.symm.toEquiv.nontrivial

/-- **Reversing every component keeps the top.** -/
theorem IsTopTotalGrading.of_presents_reverse {l m : ℕ} {G' : Diagram m} {k : Type*} [CommRing k]
    {g : ℤ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}
    (hG : G.Presents L) (hG' : G'.Presents L.reverse) {S : SignAssignment n}
    (h : G.IsTopTotalGrading k S.sign Finset.univ g) (S' : SignAssignment m) :
    G'.IsTopTotalGrading k S'.sign Finset.univ g :=
  IsTopTotalGrading.of_presents (GridConcordance.presents_transpose hG) hG' (h.transpose S) S'

end Grid.Diagram

namespace FloerLinks.Detection

open Grid Grid.Diagram

variable {l : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- **Layered presentations of a link and of its reverse have one double grading.** -/
theorem LayeredPresentation.doubleGrading_reverse (P : LayeredPresentation L)
    (P' : LayeredPresentation L.reverse) : P'.doubleGrading = P.doubleGrading := by
  obtain ⟨g, hg, htop⟩ := P.exists_isTopTotalGrading ℚ
  obtain ⟨g', hg', htop'⟩ := P'.exists_isTopTotalGrading ℚ
  obtain ⟨S⟩ := nonempty_signAssignment P.size
  obtain ⟨S'⟩ := nonempty_signAssignment P'.size
  rw [hg, hg', ((htop P.diagram P.presents S).of_presents_reverse P.presents P'.presents S').unique
    (htop' P'.diagram P'.presents S')]

end FloerLinks.Detection
