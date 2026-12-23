/-
Lemmas only: the braided form of closing data of rank one.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.CutComponents
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.RankTransfer
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.Main
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.Closed

/-!
# The braided form of closing data of rank one

The closed strands of closing data of rank one are annularly isotopic to the pushed closed braid
of a word all of whose components pass a cut strand.  For every word on the cut strands appended
the components of the designed grid still do, and a code of the longer word has top dimension one.

## Main results

* `FloerLinks.GrigsbyNi.exists_braidForm`
-/

noncomputable section

open Set Module Function Knot Braid.ClosedBraid Grid.BraidGrid Diagram KhovanovB
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- **The braided form of closing data of rank one.** -/
theorem exists_braidForm {n : ℕ} (D : ClosingData n)
    (hrank : ∀ {m : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      L.carrier = closureMap '' D.strandFamily.carrier 0 →
      ∃ (A : AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L ∧
        finrank ℚ (skhWeightPiece ℚ A n) = 1) :
    ∃ (m : ℕ) (hnm : n ≤ m) (w : List (Fin (m - 1) × Bool))
      (f : Fin (Braid.ClosedBraid.numCycles D.strandFamily.next) → Fin m)
      (L C K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3))
        (Braid.ClosedBraid.numCycles D.strandFamily.next)),
      Seam.IsTubeLift L (fun j t => D.strandFamily.curve 0 (cycleMin D.strandFamily.next j)
        ((Function.minimalPeriod D.strandFamily.next (cycleMin D.strandFamily.next j) : ℝ) /
          (2 * π) * t)) ∧
      Braid.IsClosedBraidFrom w f C ∧
      (∀ i t, K i t = Braiding.pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t)) ∧ K.IsAnnular ∧
      L.AnnularIsotopic K ∧
      ∀ u : List (Fin (m - 1) × Bool), (∀ a ∈ u, a.1.val + 1 < n) →
        (∀ c, ∃ k : Fin m, (k : ℕ) < n ∧ (diagram (w ++ u) (crossings (w ++ u))).comp c =
          (diagram (w ++ u) (crossings (w ++ u))).comp (colIdx (w ++ u) (.left k))) ∧
        ∃ S : Seam.StrandCode n (w ++ u).length,
          Braided.IsWordCode (w ++ u) hnm S ∧ S.IsBounded ∧ S.topDim ℚ = 1 := by
  obtain ⟨L, hL, hcar⟩ := Twisting.exists_closedLift D.strandFamily
  obtain ⟨m, hnm, w, f, C, K, hC, hK, hKa, hiso, hmeet⟩ :=
    Braiding.exists_closedBraid_of_closedStrands D (L := L) fun a t => hL.apply_eq a t
  obtain ⟨A, o, hA, h1⟩ := hrank L hcar
  refine ⟨m, hnm, w, f, L, C, K, hL, hC, hK, hKa, hiso, fun u hu => ⟨fun c =>
    ((Braided.hasMeetings_of_isClosedBraidFrom hC hmeet).append hu).exists_comp_left c, ?_⟩⟩
  obtain ⟨S, hS, hb, htop⟩ :=
    Braided.exists_isWordCode_finrank_tangleSKh hnm hC hmeet hK hiso hA hu
  exact ⟨S, hS, hb, (htop ℚ).trans h1⟩

end FloerLinks.GrigsbyNi

end
