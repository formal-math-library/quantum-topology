/-
Lemmas only: small Euler bounds of opposite twists from the least bounds and the tops of grids.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Assembly.Proofs.Norm
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthBack

/-!
# Bounds of opposite twists

For each twist and direction of the axis the twisted closure has a least bound, twice the top of
every grid of it less the number of components, and the bound grows by at most `n - 1` for each
step of the class.  Whatever these two facts force for numbers of that kind therefore holds of the
bounds of the twisted closures.

## Main results

* `FloerLinks.GrigsbyNi.exists_bounds_of_tops`
-/

noncomputable section

open Set Metric FloerLinks.Detection Braid.ClosedBraid
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

/-- **Bounds of opposite twists.**  `hA` is the count on the grids of the twisted closures. -/
theorem exists_bounds_of_tops {n : ℕ} (E : Knot.StrandFamily n)
    {Bd : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (numCycles E.next + 1) →
      ℕ → Prop}
    (hex : ∀ (N : ℤ) (r : Bool), ∃ L, IsTwistedClosure E N r L)
    (hE2 : ∀ (N : ℤ) (r : Bool) (L), IsTwistedClosure E N r L →
      ∃ (P : LayeredPresentation L) (m : ℕ),
        Bd L m ∧ (m : ℤ) ≤ P.doubleGrading - (numCycles E.next + 1 : ℕ))
    (hM : ∀ (N : ℤ) (r : Bool) (L), IsTwistedClosure E N r L → ∀ a, Bd L a →
      ∀ P : LayeredPresentation L, P.doubleGrading ≤ a + (numCycles E.next + 1 : ℕ))
    (hgrow : ∀ (N N' : ℤ) (r r' : Bool) (L L'), IsTwistedClosure E N r L →
      IsTwistedClosure E N' r' L' → ∀ a : ℕ, Bd L a → Bd L'
        (a + ((n : ℤ) * N' + (bif r' then -1 else 1) -
          ((n : ℤ) * N + (bif r then -1 else 1))).natAbs * (n - 1)))
    (hA : ∀ x : ℤ → Bool → ℕ,
      (∀ (N N' : ℤ) (r r' : Bool), x N' r' ≤ x N r + ((n : ℤ) * N' + (bif r' then -1 else 1) -
          ((n : ℤ) * N + (bif r then -1 else 1))).natAbs * (n - 1)) →
      (∀ (N : ℤ) (r : Bool) {m : ℕ} (G : Grid.Diagram m),
        (∃ L, IsTwistedClosure E N r L ∧ G.Presents L) →
        ∀ (k : Type) [Field k] (S : Grid.SignAssignment m),
          ∃ g, G.IsTopTotalGrading k S.sign Finset.univ g ∧
            2 * g = (x N r : ℤ) + (numCycles E.next + 1 : ℕ)) →
      ∃ N : ℕ, (x N false : ℤ) + x (-(N : ℤ)) true ≤ 2 * ((N * n + 1 : ℕ) : ℤ) * ((n : ℤ) - 1)) :
    ∃ N a b : ℕ, (∀ L, IsTwistedClosure E N false L → Bd L a) ∧
      (∀ L, IsTwistedClosure E (-(N : ℤ)) true L → Bd L b) ∧
      (a : ℤ) + b ≤ 2 * ((N * n + 1 : ℕ) : ℤ) * ((n : ℤ) - 1) := by
  choose L hL using hex
  choose x hx hmin htop using fun (N : ℤ) (r : Bool) =>
    exists_least_bound (hE2 N r _ (hL N r)) (hM N r _ (hL N r))
  obtain ⟨N, hN⟩ := hA x
    (fun N N' r r' => hmin N' r' _ (hgrow N N' r r' _ _ (hL N r) (hL N' r') _ (hx N r)))
    (fun N r m G hG k _ S => by
      obtain ⟨L', hL', hG⟩ := hG
      obtain rfl := hL'.eq (hL N r)
      exact htop N r G hG k S)
  exact ⟨N, x N false, x (-(N : ℤ)) true,
    fun L' hL' => by rw [hL'.eq (hL _ _)]; exact hx _ _,
    fun L' hL' => by rw [hL'.eq (hL _ _)]; exact hx _ _, hN⟩

end FloerLinks.GrigsbyNi

end
