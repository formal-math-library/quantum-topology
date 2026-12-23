/-
The Jones polynomial and the signature alone do not determine the rational Khovanov homology of
alternating links.
-/
import Canon.Khovanov.QuasiAlternating.Proofs
import Canon.Knot.Menasco.Proofs.NonSplit
import Canon.Lemmas.Braid.ColourLinking
import Canon.Lemmas.LinkPoly.JonesBraidEval

/-!
# Alternating links with one Jones polynomial and one signature

The closures of the braid `σ₁² σ₂⁻¹ σ₁² σ₂⁻³` and of its mirror image are non-split alternating
links of three components with the same Jones polynomial and the signature `0`.  The linking numbers
of the first are `1, 1, -2` and those of the second `-1, -1, 2`, so that Lee's generators lie in
different degrees and the rational Khovanov homology is different.

## Main result

* `KhovanovB.not_forall_finrank_homology_eq_of_jones_eq`
-/

open scoped Manifold
open Braid Diagram

namespace KhovanovB

/-- The word `σ₁² σ₂⁻¹ σ₁² σ₂⁻³`, for `true`, and its mirror image, for `false`. -/
def twinWord (b : Bool) : List (Fin (3 - 1) × Bool) :=
  [(0, b), (0, b), (1, !b), (0, b), (0, b), (1, !b), (1, !b), (1, !b)]

/-- The closures of the two words have the same Jones polynomial. -/
theorem jones_twinWord :
    LinkPoly.jones (closureDiagram (twinWord true)) (closureOrientation (twinWord true)) =
      LinkPoly.jones (closureDiagram (twinWord false)) (closureOrientation (twinWord false)) := by
  have hc : JonesEval.coeffs (2 + 1) (JonesEval.letters (twinWord true)) =
      JonesEval.coeffs (2 + 1) (JonesEval.letters (twinWord false)) := by decide +kernel
  have hs : JonesEval.degShift 2 (JonesEval.letters (twinWord true)) =
      JonesEval.degShift 2 (JonesEval.letters (twinWord false)) := by decide +kernel
  rw [jones_closureDiagram_eq 2, jones_closureDiagram_eq 2, hc, hs]

/-- The closure of each of the two words is a non-split alternating link of signature `0`, and its
linking numbers are read off the word. -/
theorem exists_link_twinWord (b : Bool) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3,
      (closureDiagram (twinWord b)).IsDiagramOf (closureOrientation (twinWord b)) L ∧
        ¬L.IsSplitLink ∧ L.IsAlternating ∧ Knot.IsSignature L 0 ∧
          ∀ S : Finset (Fin 3), 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, L.linkingNumber i j =
            ∑ i ∈ S, ∑ j ∈ Sᶜ, colourCrossings i.val j.val id
              ((twinWord b).map fun x => (x.1.val, x.2)) := by
  have h1 : strandPerm (twinWord b) = 1 := by cases b <;> decide +kernel
  have hf : ∀ k : Fin 3, ∃! c : Fin 3, (strandPerm (twinWord b)).SameCycle (id c) k := by
    simp [h1]
  have hL := ClosedBraid.isClosedBraidFrom_closedBraid _ _ hf
  set L := ClosedBraid.closedBraid _ _ hf
  have hD := IsClosedBraid.isDiagramOf ⟨_, hL⟩
  have halt : (closureDiagram (twinWord b)).IsAlternating := by cases b <;> decide +kernel
  have hc : (closureDiagram (twinWord b)).IsConnected := by cases b <;> decide +kernel
  refine ⟨L, hD, Knot.not_isSplitLink_of_isConnected_of_isReduced_of_isAlternating_proved L _ _ hD
    hc (by cases b <;> decide +kernel) halt, ⟨_, _, hD, halt⟩, ?_, fun S => ?_⟩
  · have h0 := Goeritz.oneCircleSum_ne_zero_of_isAlternating halt hc
    obtain ⟨s, hs⟩ := exists_isSignature three_pos hD h0
    have e := two_mul_eq_of_isSignature three_pos hs hD h0
    have e1 := cornerSig_sub_numCrossings_of_isAlternating halt hc
    rw [show (closureDiagram (twinWord b)).writhe (closureOrientation (twinWord b)) = 0 by
      cases b <;> decide +kernel] at e
    rw [show (closureDiagram (twinWord b)).numCircles (fun _ => false) = 5 by
      cases b <;> decide +kernel, show ((closureDiagram (twinWord b)).numCrossings : ℤ) = 8 by
        cases b <;> decide +kernel] at e1
    obtain rfl : s = 0 := by push_cast at e1; omega
    exact hs
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    refine hL.two_mul_linkingNumber (col := id) (fun k l => ?_) fun h => ?_
    · simp [h1, Fin.ext_iff]
    · exact Finset.mem_compl.1 hj (h ▸ hi)

/-- The dimensions of the rational homology of the closures of the two words on the lower diagonal
in degree `4` and on the upper one in degree `5`: Lee's generators have the degrees `4, 4, -2, -2,
-2, -2, 0, 0` for the first word and the opposite ones for the second. -/
theorem two_mul_finrank_sub_twinWord {b : Bool}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3}
    (hL : (closureDiagram (twinWord b)).IsDiagramOf (closureOrientation (twinWord b)) L)
    (hs : ¬L.IsSplitLink) (ha : L.IsAlternating) (h0 : Knot.IsSignature L 0)
    (hl : ∀ S : Finset (Fin 3), 2 * ∑ i ∈ S, ∑ j ∈ Sᶜ, L.linkingNumber i j =
      ∑ i ∈ S, ∑ j ∈ Sᶜ, colourCrossings i.val j.val id
        ((twinWord b).map fun x => (x.1.val, x.2))) :
    2 * ((Module.finrank ℚ (homology ℚ (closureDiagram (twinWord b))
        (closureOrientation (twinWord b)) 4 7) : ℤ) -
      Module.finrank ℚ (homology ℚ (closureDiagram (twinWord b))
        (closureOrientation (twinWord b)) 5 11)) = if b then 2 else 0 := by
  obtain ⟨p⟩ := nonempty_edge_of_pos (D := closureDiagram (twinWord b))
    (by cases b <;> decide +kernel)
  obtain ⟨h1, h2⟩ := thin_of_nonSplit_alternating ℚ three_pos hs ha hL
  have hp := (closureDiagram (twinWord b)).isPlanar
  have e := two_mul_finrank_homology_sub p hp (closureOrientation (twinWord b))
    (subsingleton_homology_of_thin _ h2 (two_mul_eq_of_isSignature three_pos h0 hL h1)) 4
  rw [card_alternating_height_eq hp hL, card_alternating_height_eq hp hL] at e
  simp only [hl] at e
  refine e.trans ?_
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  cases b <;> decide +kernel

/-- **The Jones polynomial and the signature alone do not determine the rational Khovanov homology
of non-split alternating links**: the statement without a condition on the linking
numbers is false. -/
theorem not_forall_finrank_homology_eq_of_jones_eq :
    ¬∀ (n n' : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
        (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'), 0 < n → 0 < n' →
        ¬L.IsSplitLink → ¬L'.IsSplitLink → L.IsAlternating → L'.IsAlternating →
          ∀ (D : PD) (o : D.Orientation) (D' : PD) (o' : D'.Orientation),
            D.IsDiagramOf o L → D'.IsDiagramOf o' L' →
            LinkPoly.jones D o = LinkPoly.jones D' o' →
            ∀ s, Knot.IsSignature L s → Knot.IsSignature L' s →
              ∀ i j : ℤ, Module.finrank ℚ (homology ℚ D o i j) =
                Module.finrank ℚ (homology ℚ D' o' i j) := by
  intro h
  obtain ⟨L, hD, hs, ha, h0, hl⟩ := exists_link_twinWord true
  obtain ⟨L', hD', hs', ha', h0', hl'⟩ := exists_link_twinWord false
  have key := h 3 3 L L' three_pos three_pos hs hs' ha ha' _ _ _ _ hD hD' jones_twinWord 0 h0 h0'
  have e := two_mul_finrank_sub_twinWord hD hs ha h0 hl
  rw [key, key, two_mul_finrank_sub_twinWord hD' hs' ha' h0' hl'] at e
  simp at e

end KhovanovB
