/-
The second and third Reidemeister moves for coloured homology.
-/
import Canon.Lemmas.FurtherTheory.FoamComparison.Forward
import Canon.Lemmas.FoamCategories.Comparison.ForwardCrossings
import Canon.Lemmas.FoamCategories.Invariance.Braid
import Canon.Lemmas.FoamCategories.Invariance.BraidMove
import Canon.Lemmas.FoamCategories.Invariance.InverseMove

/-!
# The second and third Reidemeister moves

The complexes of foams of two diagrams that differ by a second or third Reidemeister move are
homotopy equivalent, and the moves do not change the shifts of the crossings.  So for forward
strands of all colours they do not change the coloured homology.

* `FurtherTheory.FoamComparison.nonempty_colouredKRHomology_inverse`: **the second move**.
* `FurtherTheory.FoamComparison.nonempty_colouredKRHomology_braid`: **the third move**.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat
  FoamCat.ColouredKR Diagram.Layered

noncomputable section

namespace FurtherTheory.FoamComparison

variable {n : ℕ}

/-- A part of a diagram can be replaced by one with the same complex of foams. -/
theorem nonempty_directComplex_of_move {k : Type u} [Field k] {s : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n)} (hΦ : IsFoamation n Φ)
    {D D' : LinkDiagram n} {A C M M' : List (LinkLayer n)} (hD : D.1 = A ++ M ++ C)
    (hD' : D'.1 = A ++ M' ++ C)
    (hM : ∀ (w w' : List (Strand n)) (h : IsTanglePath w M w') (h' : IsTanglePath w M' w'),
      Even w.length → Nonempty (HomotopyEquiv
        (pathComplex (fun u => completedObj Φ (stageWeight s u))
          (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h).1
        (pathComplex (fun u => completedObj Φ (stageWeight s u))
          (layerComplex Φ hΦ.additive hΦ.rickardBounded) _ w w' h').1)) :
    Nonempty (HomotopyEquiv (directComplex hΦ D.1 D.2).1 (directComplex hΦ D'.1 D'.2).1) := by
  obtain ⟨ls, h⟩ := D
  obtain ⟨ls', h'⟩ := D'
  subst hD hD'
  exact nonempty_pathComplex_congr (fun u => completedObj Φ (stageWeight s u))
    (layerComplex Φ hΦ.additive hΦ.rickardBounded) h h' fun w w' hA g g' =>
      hM w w' g g' ((IsTanglePath.even_length_iff hA).1 (by simp))

variable {k : Type} [Field k] [CharZero k]

/-- Diagrams with forward crossings and the same constants have the same homology if they have the
same complex of foams at all large stages. -/
theorem nonempty_colouredKRHomology_of_directComplex (hn : 2 ≤ n) {D D' : LinkDiagram n}
    (hD : ∀ l ∈ D.1, IsForwardLayer l) (hD' : ∀ l ∈ D'.1, IsForwardLayer l)
    (hc : diagramConstants n D.1 = diagramConstants n D'.1) (s₀ : ℕ)
    (h : ∀ s, s₀ ≤ s → ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n))
      (hΦ : IsFoamation n Φ), Nonempty (HomotopyEquiv (directComplex hΦ D.1 D.2).1
        (directComplex hΦ D'.1 D'.2).1)) (i j : ℤ) :
    Nonempty ((colouredKRHomology k D 0 i j × colouredKRHomology k D 1 i j) ≃ₗ[k]
      colouredKRHomology k D' 0 i j × colouredKRHomology k D' 1 i j) := by
  obtain ⟨s₁, h₁⟩ := exists_dualFoamHomology_equiv_of_forward (k := k) hn D hD
  obtain ⟨s₂, h₂⟩ := exists_dualFoamHomology_equiv_of_forward (k := k) hn D' hD'
  obtain ⟨s, hs₀, hs₁, hs₂⟩ : ∃ s, s₀ ≤ s ∧ s₁ ≤ s ∧ s₂ ≤ s :=
    ⟨max s₀ (max s₁ s₂), by omega, by omega, by omega⟩
  have hΦ := (respectsRelations : RespectsRelations k n (2 * s)).isFoamation
  have e := h s hs₀ _ hΦ
  rw [← ladderComplex_eq_directComplex hΦ D.2 fun l hl _ _ _ => (hD l hl).forward,
    ← ladderComplex_eq_directComplex hΦ D'.2 fun l hl _ _ _ => (hD' l hl).forward] at e
  obtain ⟨f⟩ := nonempty_dualFoamHomology_congr e.some
    (i - (diagramConstants n D.1).1) (j - (diagramConstants n D.1).2.1)
  obtain ⟨g⟩ := h₁ s hs₁ _ hΦ (i - (diagramConstants n D.1).1) (j - (diagramConstants n D.1).2.1)
  obtain ⟨g'⟩ := h₂ s hs₂ _ hΦ (i - (diagramConstants n D.1).1) (j - (diagramConstants n D.1).2.1)
  rw [sub_add_cancel, sub_add_cancel] at g
  rw [← hc, sub_add_cancel, sub_add_cancel] at g'
  exact ⟨g.symm.trans (f.toLinearEquiv.trans g')⟩

/-- The constants of a sequence of layers are those of its parts. -/
theorem diagramConstants_append (A C : List (LinkLayer n)) :
    diagramConstants n (A ++ C) = diagramConstants n A + diagramConstants n C := by
  simp [diagramConstants]

/-- **The second Reidemeister move.**  Two forward strands can cross and cross back. -/
theorem nonempty_colouredKRHomology_inverse (hn : 2 ≤ n) {D D' : LinkDiagram n}
    (hfor : ∀ l ∈ D.1, IsForwardLayer l) {A C : List (LinkLayer n)} {x y : Strand n}
    (hx : x.forward = true) (hy : y.forward = true) {over : Bool} {p q : List (Strand n)}
    (hD : D.1 = A ++ C)
    (hD' : D'.1 = A ++ [(p, Piece.cross x y over, q), (p, Piece.cross y x (!over), q)] ++ C)
    (i j : ℤ) :
    Nonempty ((colouredKRHomology k D' 0 i j × colouredKRHomology k D' 1 i j) ≃ₗ[k]
      colouredKRHomology k D 0 i j × colouredKRHomology k D 1 i j) := by
  have hM : [((p, Piece.cross x y over, q) : LinkLayer n), (p, Piece.cross y x (!over), q)] =
      [(([], Piece.cross x y over, []) : LinkLayer n), ([], Piece.cross y x (!over), [])].map
        (Layer.whisker p q) := by simp [Layer.whisker]
  obtain ⟨s₀, h₀⟩ := exists_stage_fitsStage D'.1
  refine nonempty_colouredKRHomology_of_directComplex hn (fun l hl => ?_) hfor ?_ (s₀ + 1)
    (fun s hs Φ hΦ => ?_) i j
  · rw [hD', List.append_assoc, List.mem_append, List.mem_append] at hl
    rcases hl with hl | hl | hl
    · exact hfor l (by rw [hD]; exact List.mem_append_left _ hl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      exacts [⟨hx, hy⟩, ⟨hy, hx⟩]
    · exact hfor l (by rw [hD]; exact List.mem_append_right _ hl)
  · have hz : diagramConstants n [((p, Piece.cross x y over, q) : LinkLayer n),
        (p, Piece.cross y x (!over), q)] = 0 := by
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      have hcol : commonColour x.colour y.colour = commonColour y.colour x.colour := by
        unfold commonColour
        split_ifs <;> omega
      cases over <;> simp [diagramConstants, layerConstants, Piece.cross, strandCrossingSign, hx,
        hy, hcol, h2]
    rw [hD', hD, diagramConstants_append, diagramConstants_append, diagramConstants_append, hz,
      add_zero]
  · refine nonempty_directComplex_of_move hΦ (A := A) (C := C) hD'
      (M' := []) (by rw [hD, List.append_nil]) fun w w' h h' he => ?_
    have hfit : FitsStage (s - 1) ([(([], Piece.cross x y over, []) : LinkLayer n),
        ([], Piece.cross y x (!over), [])].map (Layer.whisker p q)) := fun l hl =>
      h₀ (s - 1) (by omega) l (by rw [hD', hM]; simp only [List.mem_append]; exact .inl (.inr hl))
    revert h
    rw [hM]
    exact fun h => nonempty_pathComplex_inverse hΦ x y over p q w w' h h' he hfit

/-- **The third Reidemeister move.**  A strand can pass a crossing of two others, all forward. -/
theorem nonempty_colouredKRHomology_braid (hn : 2 ≤ n) {D D' : LinkDiagram n}
    (hfor : ∀ l ∈ D.1, IsForwardLayer l) {A C : List (LinkLayer n)} {x y z : Strand n}
    {over : Bool} {p q : List (Strand n)}
    (hD : D.1 = A ++ [(p, Piece.cross x y over, z :: q), (p ++ [y], Piece.cross x z over, q),
      (p, Piece.cross y z over, x :: q)] ++ C)
    (hD' : D'.1 = A ++ [(p ++ [x], Piece.cross y z over, q), (p, Piece.cross x z over, y :: q),
      (p ++ [z], Piece.cross x y over, q)] ++ C) (i j : ℤ) :
    Nonempty ((colouredKRHomology k D 0 i j × colouredKRHomology k D 1 i j) ≃ₗ[k]
      colouredKRHomology k D' 0 i j × colouredKRHomology k D' 1 i j) := by
  have hM : [((p, Piece.cross x y over, z :: q) : LinkLayer n),
      (p ++ [y], Piece.cross x z over, q), (p, Piece.cross y z over, x :: q)] =
      [(([], Piece.cross x y over, [z]) : LinkLayer n), ([y], Piece.cross x z over, []),
        ([], Piece.cross y z over, [x])].map (Layer.whisker p q) := by simp [Layer.whisker]
  have hM' : [((p ++ [x], Piece.cross y z over, q) : LinkLayer n),
      (p, Piece.cross x z over, y :: q), (p ++ [z], Piece.cross x y over, q)] =
      [(([x], Piece.cross y z over, []) : LinkLayer n), ([], Piece.cross x z over, [y]),
        ([z], Piece.cross x y over, [])].map (Layer.whisker p q) := by simp [Layer.whisker]
  obtain ⟨s₀, h₀⟩ := exists_stage_fitsStage D.1
  have h₁ : IsForwardLayer ((p, Piece.cross x y over, z :: q) : LinkLayer n) :=
    hfor _ (by simp [hD])
  have h₂ : IsForwardLayer ((p, Piece.cross y z over, x :: q) : LinkLayer n) :=
    hfor _ (by simp [hD])
  refine nonempty_colouredKRHomology_of_directComplex hn hfor (fun l hl => ?_) ?_ (s₀ + 1)
    (fun s hs Φ hΦ => ?_) i j
  · rw [hD', List.append_assoc, List.mem_append, List.mem_append] at hl
    rcases hl with hl | hl | hl
    · exact hfor l (by rw [hD, List.append_assoc]; exact List.mem_append_left _ hl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      exacts [⟨h₂.1, h₂.2⟩, ⟨h₁.1, h₂.2⟩, ⟨h₁.1, h₁.2⟩]
    · exact hfor l (by rw [hD]; exact List.mem_append_right _ hl)
  · rw [hD', hD]
    simp only [diagramConstants_append]
    simp only [diagramConstants, layerConstants, Piece.cross, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    abel
  · refine nonempty_directComplex_of_move hΦ (A := A) (C := C) hD hD' fun w w' h h' he => ?_
    have hfit : FitsStage (s - 1) ([(([], Piece.cross x y over, [z]) : LinkLayer n),
        ([y], Piece.cross x z over, []), ([], Piece.cross y z over, [x])].map
          (Layer.whisker p q)) := fun l hl =>
      h₀ (s - 1) (by omega) l (by rw [hD, hM]; simp only [List.mem_append]; exact .inl (.inr hl))
    revert h h'
    rw [hM, hM']
    exact fun h h' => nonempty_pathComplex_braid hΦ x y z over p q w w' h h' he hfit
      fun a b hab inverse lam l₁ l₂ l₁' l₂' mu g₁ g₂ g₃ g₁' g₂' g₃' _ hr =>
        nonempty_rickard_braid a b hab inverse lam l₁ l₂ l₁' l₂' mu g₁ g₂ g₃ g₁' g₂' g₃' hr

end FurtherTheory.FoamComparison

end
