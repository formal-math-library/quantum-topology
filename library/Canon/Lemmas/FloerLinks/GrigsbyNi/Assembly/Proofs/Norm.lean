/-
Lemmas only: the least Euler bound of a link reads the greatest total Alexander grading.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Engine.TopGrading

/-!
# The least bound and the top grading

Let a bound of a link be a number such that every layered presentation has double grading at most
the bound plus the number of components, and let some presentation attain one.  Then the least
bound plus the number of components is twice the greatest total Alexander grading on every
diagram of the link.

## Main results

* `FloerLinks.GrigsbyNi.exists_least_bound`
-/

noncomputable section

open Set Metric FloerLinks.Detection
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

/-- **The least bound reads the top grading.**  If every bound dominates the double gradings less
the number of components and some presentation dominates a bound, the least bound is one and is
twice the top total grading less the number of components on every diagram. -/
theorem exists_least_bound {l : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {Bd : ℕ → Prop}
    (hE2 : ∃ (P : LayeredPresentation L) (m : ℕ), Bd m ∧ (m : ℤ) ≤ P.doubleGrading - l)
    (hM : ∀ a, Bd a → ∀ P : LayeredPresentation L, P.doubleGrading ≤ a + l) :
    ∃ x : ℕ, Bd x ∧ (∀ a, Bd a → x ≤ a) ∧
      ∀ {m : ℕ} (G : Grid.Diagram m), G.Presents L → ∀ (k : Type) [Field k]
        (S : Grid.SignAssignment m),
        ∃ g, G.IsTopTotalGrading k S.sign Finset.univ g ∧ 2 * g = (x : ℤ) + l := by
  obtain ⟨P, m, hm, hle⟩ := hE2
  have hP : P.doubleGrading = (m : ℤ) + l := le_antisymm (hM m hm P) (by linarith)
  refine ⟨m, hm, fun a ha => by have := hM a ha P; omega, fun G hG k _ S => ?_⟩
  obtain ⟨g, hg, htop⟩ := P.exists_isTopTotalGrading k
  exact ⟨g, htop G hG S, hg.symm.trans hP⟩

end FloerLinks.GrigsbyNi

end
