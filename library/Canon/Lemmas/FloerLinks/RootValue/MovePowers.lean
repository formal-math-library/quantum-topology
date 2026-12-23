/-
Every map of a Reidemeister move is balanced.
-/
import Canon.Lemmas.FloerLinks.RootValue.DiscBoundary
import Canon.Lemmas.FloerLinks.RootValue.MoveBalanced
import Canon.Lemmas.FloerLinks.RootValue.ThirdMoveRank
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces

/-!
# Root powers of all moves

The three strips of a normalised third move leave no circuit in either oriented resolution inside
the disc, so both sides are ranked and the map of any move carries the monochrome functional and
cycle by one power of the value of a sphere.

## Main results

* `FloerLinks.RootValue.exists_isRootBalanced_of_thirdShape`: normalised maps of third moves.
* `FloerLinks.RootValue.exists_isRootBalanced_of_isReidemeisterMap`: all moves.
-/

open GlFoam FoamCat

namespace FloerLinks.RootValue

open TangleMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- **A normalised map between diagrams of the shape of a third move is balanced.** -/
theorem exists_isRootBalanced_of_thirdShape {m : ℕ} (hA : AgreeOutside D D' U m)
    (hs : IsMoveShape D U m 3 3) (hs' : IsMoveShape D' U m 3 3)
    {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' 0}
    (hf : IsLocalMapWith U m tf f) (hn : IsNormalized U m True f) : ∃ q, IsRootBalanced q f := by
  obtain ⟨T, W, hT, hW, -⟩ := exists_foam_of_isNormalized hn
  exact exists_isRootBalanced_of_ranked hA
    (fun r => isRankedInside_of_thirdMove hA.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.2.1 hs
      (fun e => exists_linked_bottom_of_through hA.1 hW hT
        (thickness_orientedState hA.2.2.2.1) e) r)
    (fun r => isRankedInside_of_thirdMove hA.1 hA.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.2.1 hs'
      (fun e => exists_linked_top_of_through hA.1 hW hT
        (thickness_orientedState hA.2.2.2.2.1) e) r) hf hn

/-- **The map of a Reidemeister move is balanced.** -/
theorem exists_isRootBalanced_of_isReidemeisterMap {f : GradedChainMap N D D' 0}
    (h : IsReidemeisterMap U f) : ∃ q, IsRootBalanced q f := by
  obtain ⟨m, a, k, k', g, tf, tg, hA, hk, hs, hs', hf, hg, hfg, -, hdir⟩ := h.exists_pieces
  have hn : IsNormalized U m (a = 3) f ∨ IsNormalized U m (a = 3) g := hdir.imp (·.2) (·.2)
  have key : k = 0 ∨ k' = 0 ∨ a = 3 ∧ k = 3 ∧ k' = 3 := by
    obtain h | h | h | h | h := hk <;> omega
  rcases key with rfl | rfl | ⟨rfl, rfl, rfl⟩
  · exact (exists_isRootBalanced_of_crossingless hA hs hf hg hfg hn).1
  · exact (exists_isRootBalanced_of_crossingless hA.symm hs' hg hf hfg.symm hn.symm).2
  · rw [show ((3 : ℕ) = 3) = True from eq_self 3] at hn
    rcases hn with hn | hn
    · exact exists_isRootBalanced_of_thirdShape hA hs hs' hf hn
    · obtain ⟨q, hq⟩ := exists_isRootBalanced_of_thirdShape hA.symm hs' hs hg hn
      exact ⟨-q, hq.inverse hfg.symm⟩

end FloerLinks.RootValue
