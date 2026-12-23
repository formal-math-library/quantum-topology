/-
Rank one of a closure gives rank one codes of the word and of all its twists at the slots.
-/
import Canon.Khovanov.TangleHomology
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.WordAppend
import Canon.Lemmas.Khovanov.AnnularBraidInvariance

/-!
# From a diagram to the codes of a word

If a link is annularly isotopic to the pushed closed braid of a word `w` at `n` slots, the
dimension of `SKh` in degree `n` of each of its diagrams is the top dimension of a code of `w`,
and so of a code of every word got from `w` by adding letters below `n`.

## Main results

* `FloerLinks.GrigsbyNi.Braided.exists_isWordCode_finrank_tangleSKh`
-/

open Grid.BraidGrid Set Function Diagram KhovanovB Module
open scoped Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braided

open Seam Braid Braid.ClosedBraid FloerLinks.GrigsbyNi FloerLinks.GrigsbyNi.Braiding

variable {m n l : ℕ} {w v : List (Fin (m - 1) × Bool)} {f : Fin l → Fin m}
  {C K L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}

/-- If every component of a closed braid passes a slot, every cycle of its word does. -/
theorem hasMeetings_of_isClosedBraidFrom (hC : IsClosedBraidFrom w f C)
    (hmeet : ∀ i, ∃ k : Fin m, (k : ℕ) < n ∧ (strandPerm w).SameCycle (f i) k) :
    HasMeetings w n := by
  intro k
  obtain ⟨i, hi, -⟩ := hC.1 k
  obtain ⟨k', hk', hc⟩ := hmeet i
  exact ⟨k', hk', hi.symm.trans hc⟩

/-- **Codes with the dimension of a closure.**  The top dimension of a code of `w ++ v` is the
dimension of `SKh` in degree `n` of a diagram of the closure. -/
theorem exists_isWordCode_finrank_tangleSKh (hn : n ≤ m) (hC : IsClosedBraidFrom w f C)
    (hmeet : ∀ i, ∃ k : Fin m, (k : ℕ) < n ∧ (strandPerm w).SameCycle (f i) k)
    (hK : ∀ i t, K i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t)) (hLK : L.AnnularIsotopic K)
    {A : AnnularPD} {o : A.toPD.Orientation} (hA : A.IsDiagramOf o L)
    (hv : ∀ a ∈ v, a.1.val + 1 < n) :
    ∃ S : StrandCode n (w ++ v).length, IsWordCode (w ++ v) hn S ∧ S.IsBounded ∧
      ∀ (R : Type) [Field R], S.topDim R = finrank R (tangleSKh R n A) := by
  obtain ⟨S, hS, -, A', o', hA', hdim⟩ := exists_presents_wordCode hn hC hmeet hK
  obtain ⟨S', hS', hbd', htop⟩ :=
    exists_isWordCode_append hS (hasMeetings_of_isClosedBraidFrom hC hmeet) hv
  refine ⟨S', hS', hbd', fun R _ => ?_⟩
  obtain ⟨e⟩ := nonempty_skhWeightPiece_linearEquiv_of_annularIsotopic (R := R) hLK hA
    (hA' K (hLK.symm.trans hLK)) (n : ℤ)
  rw [htop R, ← hdim R]
  exact e.finrank_eq.symm

end FloerLinks.GrigsbyNi.Braided
