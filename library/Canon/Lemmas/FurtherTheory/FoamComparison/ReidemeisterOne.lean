/-
The first Reidemeister move for coloured homology.
-/
import Canon.Lemmas.FurtherTheory.FoamComparison.Curl
import Canon.Lemmas.FurtherTheory.FoamComparison.Forward
import Canon.Lemmas.FurtherTheory.FoamComparison.Shift

/-!
# The first Reidemeister move

The complex of foams of a diagram with a curl is that of the diagram without it in other degrees,
and Wu's normalisation of a crossing of two strands of the same colour takes these degrees away.
So a curl does not change the coloured homology.

* `FurtherTheory.FoamComparison.nonempty_colouredKRHomology_curl`: **invariance**.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat
  FoamCat.ColouredKR Diagram.Layered

noncomputable section

namespace FurtherTheory.FoamComparison

variable {n : ℕ}

/-- The degrees of the turn of a forward strand are those that a crossing of the strand with
itself has in coloured homology. -/
theorem diagramConstants_curl {x : Strand n} (hx : x.forward = true) (over : Bool)
    (p q : List (Strand n)) :
    (diagramConstants n ((curl x over).map (Layer.whisker p q))).1 = turnDegree x (!over) ∧
      (diagramConstants n ((curl x over).map (Layer.whisker p q))).2.1 =
        turnQuantum x (!over) := by
  obtain ⟨c, hc0, hcn, f⟩ := x
  obtain rfl : f = true := hx
  have h₁ : min (c : ℤ) ((n - c : ℕ) : ℤ) + ((c + c - n : ℕ) : ℤ) = c := by omega
  have h₂ : (c : ℤ) * (n + 1 - c) = c * ((n - c : ℕ) : ℤ) + c := by
    rw [Nat.cast_sub hcn.le]
    ring
  cases over <;>
    simp [diagramConstants, curl, Layer.whisker, layerConstants, Piece.cup, Piece.cap, Piece.cross,
      turnDegree, turnQuantum, turnSign, crossingShift, strandCrossingSign, Strand.label,
      Strand.reverse, commonColour] <;>
    constructor <;> linarith

/-- **The first Reidemeister move.**  A curl on a forward strand does not change the coloured
homology of a diagram with forward crossings. -/
theorem nonempty_colouredKRHomology_curl {k : Type} [Field k] [CharZero k] (hn : 2 ≤ n)
    {D D' : LinkDiagram n} (hfor : ∀ l ∈ D.1, IsForwardLayer l) {A C : List (LinkLayer n)}
    {x : Strand n} (hx : x.forward = true) {over : Bool} {p q : List (Strand n)}
    (hD : D.1 = A ++ C) (hD' : D'.1 = A ++ (curl x over).map (Layer.whisker p q) ++ C)
    (i j : ℤ) :
    Nonempty ((colouredKRHomology k D' 0 i j × colouredKRHomology k D' 1 i j) ≃ₗ[k]
      colouredKRHomology k D 0 i j × colouredKRHomology k D 1 i j) := by
  have hfor' : ∀ l ∈ D'.1, IsForwardLayer l := by
    intro l hl
    rw [hD', List.append_assoc, List.mem_append, List.mem_append] at hl
    rcases hl with hl | hl | hl
    · exact hfor l (by rw [hD]; exact List.mem_append_left _ hl)
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      simp only [curl, List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl | rfl
      exacts [trivial, ⟨hx, hx⟩, trivial]
    · exact hfor l (by rw [hD]; exact List.mem_append_right _ hl)
  obtain ⟨s₀, h₀⟩ := exists_dualFoamHomology_equiv_of_forward (k := k) hn D hfor
  obtain ⟨s₁, h₁⟩ := exists_dualFoamHomology_equiv_of_forward (k := k) hn D' hfor'
  obtain ⟨s₂, h₂⟩ := exists_stage_fitsStage D'.1
  obtain ⟨s, hs₀, hs₁, hs₂⟩ : ∃ s, s₀ ≤ s ∧ s₁ ≤ s ∧ s₂ ≤ s - 1 :=
    ⟨max s₀ (max s₁ (s₂ + 1)), by omega, by omega, by omega⟩
  have hΦ := (respectsRelations : RespectsRelations k n (2 * s)).isFoamation
  obtain ⟨e⟩ := hΦ.nonempty_directComplex_killedDiagram D
  have e₁ := nonempty_directComplex_curl hΦ hD hD' (h₂ _ hs₂)
  rw [← ladderComplex_eq_directComplex hΦ D.2 fun l hl _ _ _ => (hfor l hl).forward] at e
  rw [← ladderComplex_eq_directComplex hΦ D'.2 fun l hl _ _ _ => (hfor' l hl).forward] at e₁
  obtain ⟨hc₁, hc₂⟩ := diagramConstants_curl hx over p q
  set a := turnDegree x (!over)
  set t := turnQuantum x (!over)
  obtain ⟨f⟩ := nonempty_dualFoamHomology_shift hΦ isBounded_stageWeight_empty
    (by rw [eraseZeros_labels_stageWeight_empty (by omega)]
        exact hasScalarEnd_replicate (one_le_two.trans hn) s)
    not_isBounded_act_stageWeight_empty (ladderComplex hΦ D.1 D.2) (ladderComplex hΦ D'.1 D'.2)
    (killedDiagram k s D) (-a) t e e₁.some
    (i - (diagramConstants n D'.1).1) (j - (diagramConstants n D'.1).2.1)
  obtain ⟨g⟩ := h₀ s hs₀ _ hΦ (i - (diagramConstants n D'.1).1 - -a)
    (j - (diagramConstants n D'.1).2.1 + t)
  obtain ⟨g'⟩ := h₁ s hs₁ _ hΦ (i - (diagramConstants n D'.1).1)
    (j - (diagramConstants n D'.1).2.1)
  have hc : diagramConstants n D'.1 = diagramConstants n D.1 +
      diagramConstants n ((curl x over).map (Layer.whisker p q)) := by
    rw [hD', hD]
    simp only [diagramConstants, List.map_append, List.sum_append]
    abel
  rw [sub_add_cancel, sub_add_cancel] at g'
  rw [show i - (diagramConstants n D'.1).1 - -a + (diagramConstants n D.1).1 = i by
      rw [hc, Prod.fst_add, hc₁]; ring,
    show j - (diagramConstants n D'.1).2.1 + t + (diagramConstants n D.1).2.1 = j by
      rw [hc, Prod.snd_add, Prod.fst_add, hc₂]; ring] at g
  exact ⟨g'.symm.trans (f.trans g)⟩

end FurtherTheory.FoamComparison

end
