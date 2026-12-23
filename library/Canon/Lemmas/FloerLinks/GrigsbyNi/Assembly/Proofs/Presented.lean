/-
Lemmas only: the grid with the axis presents the twisted closure of the strands.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.Presents
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.Sphere

/-!
# Grids of twisted closures

If the closed strands turned `N` times are annularly isotopic to the pushed closed braid of a word,
the grid of the word with the axis presents the twisted closure with twist `N`; the axis runs
forwards in both or backwards in both.

## Main results

* `FloerLinks.GrigsbyNi.exists_isTwistedClosure_presents`
-/

noncomputable section

open Set Metric Function Knot Braid.ClosedBraid Grid Grid.BraidGrid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- **The grid with the axis presents the twisted closure.** -/
theorem exists_isTwistedClosure_presents {n m : ℕ} (E : StrandFamily n) (N : ℤ) (rev : Bool)
    (hn : 0 < n) (hnm : n ≤ m) {w : List (Fin (m - 1) × Bool)}
    {f : Fin (Braid.ClosedBraid.numCycles E.next) → Fin m}
    {C K L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Braid.ClosedBraid.numCycles E.next)}
    (hC : Braid.IsClosedBraidFrom w f C)
    (hK : ∀ i t, K i t = Braiding.pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t))
    (hL : Seam.IsTubeLift L fun j t => Seam.turn N (E.curve 0 (cycleMin E.next j)
      ((Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) / (2 * π) * t)))
    (hiso : L.AnnularIsotopic K) :
    ∃ L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Braid.ClosedBraid.numCycles E.next + 1),
      IsTwistedClosure E N rev L' ∧ (axisDiagram w hnm (crossings w) (!rev)).Presents L' := by
  obtain ⟨J, hJ, hG⟩ := exists_presents_axisDiagram hn hnm hC hK hL.isAnnular hiso (!rev)
  have hJ' : IsJoin (Twisting.revAxis rev) L J :=
    ⟨fun t => by rw [hJ.1 t]; cases rev <;> rfl, hJ.2⟩
  obtain ⟨L', hL', hJL⟩ := Twisting.exists_isTwistedClosure E N rev hL hJ'
  exact ⟨L', hL', hG.of_isotopic hJL⟩

end FloerLinks.GrigsbyNi

end
