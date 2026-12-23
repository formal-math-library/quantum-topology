/-
The surfaces and circles of a coloured step, on the pieces of the diagram.
-/
import Canon.LinkPoly.FoamEvaluation.Complex
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStoreys

/-!
# Surfaces and circles of a step

The foam of a step at a crossing is a membrane in the square of the ladder.  Its surfaces and its
circles are read off the pigments that the pieces have before and after.

* `GlFoam.DrawnDiagram.exists_stepFoam_eq`: the membrane of a step.
* `GlFoam.DrawnDiagram.eulerChar_step`: the surfaces selected by a condition on pigments.
* `GlFoam.DrawnDiagram.step_circleEdge_iff`: the edges of the circles.
-/

namespace GlFoam

open Triangulation

set_option maxSynthPendingDepth 3

/-- Whether sets part two pigments depends only on those that have one of them. -/
theorem Parted.mono {N : ℕ} {S T : Set (Finset (Fin N))} {i j : Fin N} (hST : Parted S i j)
    (h : ∀ s ∈ S, (i ∈ s ∨ j ∈ s) → s ∈ T) : Parted T i j := by
  obtain ⟨⟨s, hs, hi⟩, t, ht, hj⟩ := hST
  exact ⟨⟨s, h s hs (Or.inl hi.1), hi⟩, t, h t ht (Or.inr hj.1), hj⟩

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} {N : ℕ}

open Classical in
/-- The Euler characteristic of the part of a membrane foam selected by a condition on pigments. -/
theorem eulerChar_membrane_select (h : IsSquareStep Γ Γ' P) (c : Colouring N (membraneFoam h))
    {a : Fin N} (ha : c.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0) = {a})
    (S : Finset (Fin N) → Prop) :
    eulerChar (membraneFoam h).vertex (Finset.univ.filter fun t => S (c.pigments t)) =
      (if S {a} then 1 else 0) + pairEuler
        ((Finset.univ.filter fun e => S ((FoamBetween.membrane h).bottomPigments c e)).image
            (fun e => s(Γ.tail e, Γ.head e)) ∪
          (Finset.univ.filter fun e => S ((FoamBetween.membrane h).topPigments c e)).image
            (fun e => s(Γ'.tail e, Γ'.head e)) ∪
          if S {a} then Finset.univ.image (fun k => s(P k, P (k + 1))) else ∅) := by
  set γ := (FoamBetween.membrane h).bottomPigments c
  set γ' := (FoamBetween.membrane h).topPigments c
  set M : Finset Unit := Finset.univ.filter fun _ => S {a}
  have hset : (Finset.univ.filter fun t => S (c.pigments t)) =
      ((Finset.univ.filter fun e => S (γ e)).disjSum
        ((Finset.univ.filter fun e => S (γ' e)).disjSum M) ×ˢ
          Finset.univ).image fun x => membraneFan Γ Γ' x.1 x.2 := by
    ext t
    obtain ⟨f, k, rfl⟩ := membraneFan_surjective t
    have hiff : ∀ I : Finset (MembraneFanIndex Γ Γ'), membraneFan Γ Γ' f k ∈
        (I ×ˢ Finset.univ).image (fun x => membraneFan Γ Γ' x.1 x.2) ↔ f ∈ I := fun I => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
      exact ⟨fun ⟨a, b, ha, e⟩ => (membraneFan_injective e).1 ▸ ha, fun hf => ⟨f, k, hf, rfl⟩⟩
    refine (Iff.trans ?_ (hiff _).symm)
    refine (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans ?_
    rw [pigments_membraneFan]
    rcases f with e | e | u
    · rw [← bottomPigments_membrane]; simp [γ]
    · rw [← topPigments_membrane]; simp [γ']
    · rw [ha]
      by_cases hM : S {a} <;> simp [M, hM]
  rw [hset]
  refine (eulerChar_membraneFans h _ _ M).trans ?_
  by_cases hM : S {a} <;> simp [M, hM]

open Classical in
/-- The curves selected in a web as a graph of pairs of ends. -/
theorem PlaneWeb.eulerOf_eq_pairEuler (Γ : PlaneWeb) (S : Finset (Fin Γ.numEdges)) :
    Γ.eulerOf S = pairEuler (S.image fun e => s(Γ.tail e, Γ.head e)) := by
  rw [pairEuler, PlaneWeb.pairEnds_image,
    Finset.card_image_of_injective _ fun e e' he => Γ.eq_of_ends he, PlaneWeb.eulerOf]

namespace DrawnDiagram

variable (D : DrawnDiagram) {c : Fin D.numCrossings} {r r' : D.State}

/-- The two ends of a piece. -/
noncomputable def pieceEnds (x : D.Piece) : Sym2 (ℝ × ℝ) :=
  s(D.pieceTail x, D.pieceHead x)

open Classical in
/-- The pieces along the square of a crossing. -/
noncomputable def squarePieces (c : Fin D.numCrossings) : Finset D.Piece :=
  Finset.univ.filter fun x => D.IsSquarePiece c x

/-- The square of a crossing has the four square pieces as its sides, in either order. -/
def IsSquareOf (c : Fin D.numCrossings) (P : Fin 4 → ℝ × ℝ) : Prop :=
  Finset.univ.image (fun k => s(P k, P (k + 1))) = (D.squarePieces c).image D.pieceEnds

/-- The square pieces of a crossing. -/
theorem squarePieces_eq (c : Fin D.numCrossings) :
    D.squarePieces c = ({4, 2, 5, 3} : Finset (Fin 8)).image fun l => Sum.inr (c, l) := by
  ext x
  classical
  refine (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))).trans ?_
  simp only [IsSquarePiece, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, by tauto, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, by tauto, rfl⟩

/-- The foam of a step is the membrane in the square of its crossing. -/
theorem exists_stepFoam_eq (h : D.IsStepAt c r r') :
    ∃ (P : Fin 4 → ℝ × ℝ) (hs : IsSquareStep (D.resolution r) (D.resolution r') P),
      D.stepFoam h = FoamBetween.membrane hs ∧ D.IsSquareOf c P := by
  have hu : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  by_cases hp : D.IsPositive c
  · refine ⟨![D.node c 6, D.node c 7, D.node c 4, D.node c 5],
      D.isSquareStep_resolution_symm (fun d hd => (h.1 d hd).symm) ((if_pos hp).mp h.2),
      dif_pos hp, ?_⟩
    unfold IsSquareOf
    rw [D.squarePieces_eq, Finset.image_image, hu]
    ext e
    simp [pieceEnds, pieceTail, pieceHead, ladderSource, ladderTarget,
      Sym2.eq_swap (a := D.node c 6) (b := D.node c 7),
      Sym2.eq_swap (a := D.node c 7) (b := D.node c 4),
      Sym2.eq_swap (a := D.node c 4) (b := D.node c 5)]
    tauto
  · refine ⟨![D.node c 5, D.node c 4, D.node c 7, D.node c 6],
      D.isSquareStep_resolution h.1 ((if_neg hp).mp h.2), dif_neg hp, ?_⟩
    unfold IsSquareOf
    rw [D.squarePieces_eq, Finset.image_image, hu]
    ext e
    simp [pieceEnds, pieceTail, pieceHead, ladderSource, ladderTarget,
      Sym2.eq_swap (a := D.node c 6) (b := D.node c 5)]

open Classical in
/-- The selected segments of a resolution as selected pieces. -/
theorem image_ends_select (γ : Fin (D.resolution r).numEdges → Finset (Fin N))
    {S : Finset (Fin N) → Prop} (hS : ¬ S ∅) :
    (Finset.univ.filter fun e => S (γ e)).image
        (fun e => s((D.resolution r).tail e, (D.resolution r).head e)) =
      (Finset.univ.filter fun x => S (D.pieceColour r γ x)).image D.pieceEnds := by
  ext z
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨D.pieceAt r e, (congrArg S (D.pieceColour_pieceAt γ e)).mpr he, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, rfl⟩ := D.exists_pieceAt (r := r) (x := x) fun h =>
      hS (D.pieceColour_of_absent γ h ▸ hx)
    exact ⟨e, (congrArg S (D.pieceColour_pieceAt γ e)).mp hx, rfl⟩

variable {P : Fin 4 → ℝ × ℝ} {hs : IsSquareStep (D.resolution r) (D.resolution r') P}
  (y : Colouring N (membraneFoam hs)) {a : Fin N}
  (ha : y.pigments (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) = {a})

open Classical in
/-- The pieces of the middle plane that a condition on pigments selects. -/
noncomputable def stepSelection (c : Fin D.numCrossings) (a : Fin N)
    (g g' : D.Piece → Finset (Fin N)) (S : Finset (Fin N) → Prop) : Finset D.Piece :=
  Finset.univ.filter fun x => S (g x) ∨ S (g' x) ∨ S {a} ∧ D.IsSquarePiece c x

include ha in
open Classical in
/-- The surfaces of a coloured step. -/
theorem eulerChar_step (hP : D.IsSquareOf c P) {S : Finset (Fin N) → Prop} (hS : ¬ S ∅) :
    eulerChar (membraneFoam hs).vertex
        (Finset.univ.filter fun t => S (y.pigments t)) =
      (if S {a} then 1 else 0) + pairEuler ((D.stepSelection c a
        (D.pieceColour r ((FoamBetween.membrane hs).bottomPigments y))
        (D.pieceColour r' ((FoamBetween.membrane hs).topPigments y)) S).image D.pieceEnds) := by
  rw [eulerChar_membrane_select hs y ha S, D.image_ends_select _ hS, D.image_ends_select _ hS]
  congr 2
  unfold stepSelection
  rw [Finset.filter_or, Finset.filter_or, Finset.image_union, Finset.image_union,
    Finset.union_assoc]
  congr 2
  by_cases h : S {a}
  · rw [if_pos h]
    simp only [h, true_and]
    exact hP
  · simp [if_neg h, h]

include ha in
/-- The edges of the circles of a coloured step. -/
theorem step_circleEdge_iff (hP : D.IsSquareOf c P) {i j : Fin N}
    (e : Sym2 ((ℝ × ℝ) × ℝ)) :
    (∃ u, y.IsCircleSide i j u ∧ edge (membraneFoam hs).vertex u = e) ↔
      (∃ p, e = s((p, (0 : ℝ)), (p, 1 / 2)) ∧ Parted (D.piecesAt
        (D.pieceColour r ((FoamBetween.membrane hs).bottomPigments y)) p) i j) ∨
      (∃ p, e = s((p, (1 : ℝ)), (p, 1 / 2)) ∧ Parted (D.piecesAt
        (D.pieceColour r' ((FoamBetween.membrane hs).topPigments y)) p) i j) ∨
      ∃ x, D.IsSquarePiece c x ∧
        e = s((D.pieceTail x, (1 / 2 : ℝ)), (D.pieceHead x, 1 / 2)) ∧
        Parted (D.piecesOn (D.pieceColour r ((FoamBetween.membrane hs).bottomPigments y))
          (D.pieceColour r' ((FoamBetween.membrane hs).topPigments y)) a x) i j := by
  classical
  set γ := (FoamBetween.membrane hs).bottomPigments y
  set γ' := (FoamBetween.membrane hs).topPigments y
  have hl : ∀ e l, y.pigments (membraneFan _ _ (Sum.inl e) l) = γ e := fun e l => by
    rw [pigments_membraneFan, ← bottomPigments_membrane]
  have hu : ∀ e l, y.pigments (membraneFan _ _ (Sum.inr (Sum.inl e)) l) = γ' e := fun e l => by
    rw [pigments_membraneFan, ← topPigments_membrane]
  have hm : ∀ l, y.pigments (membraneFan (D.resolution r) (D.resolution r')
      (Sum.inr (Sum.inr ())) l) = {a} := fun l => by
    rw [pigments_membraneFan, ha]
  have hat : ∀ (r₀ : D.State) (γ₀ : Fin (D.resolution r₀).numEdges → Finset (Fin N)) (p : ℝ × ℝ),
      Parted ((D.resolution r₀).coloursAt γ₀ p) i j ↔
        Parted (D.piecesAt (D.pieceColour r₀ γ₀) p) i j := by
    refine fun r₀ γ₀ p => ⟨fun h => h.mono ?_, fun h => h.mono ?_⟩
    · rintro _ ⟨e, he, rfl⟩ -
      exact ⟨D.pieceAt r₀ e, he, D.pieceColour_pieceAt γ₀ e⟩
    · rintro _ ⟨x, hx, rfl⟩ hij
      obtain ⟨e, rfl⟩ := D.exists_pieceAt (r := r₀) (x := x) fun h => by
        simp [D.pieceColour_of_absent γ₀ h] at hij
      exact ⟨e, hx, (D.pieceColour_pieceAt γ₀ e).symm⟩
  have hon : ∀ (k : Fin 4) (x : D.Piece), D.IsSquarePiece c x →
      s(P k, P (k + 1)) = D.pieceEnds x →
      (Parted (sideColours γ γ' a (P k) (P (k + 1))) i j ↔
        Parted (D.piecesOn (D.pieceColour r γ) (D.pieceColour r' γ') a x) i j) := by
    intro k x hx hk
    have hvalid : D.IsValidPiece x := by
      obtain ⟨l, -, rfl⟩ := hx
      rintro e ⟨⟩
    have one : ∀ (r₀ : D.State) (e : Fin (D.resolution r₀).numEdges),
        s((D.resolution r₀).tail e, (D.resolution r₀).head e) = s(P k, P (k + 1)) →
        D.pieceAt r₀ e = x := fun r₀ e he =>
      D.piece_eq_of_ends (D.isValidPiece_of_present (D.pieceThickness_pieceAt r₀ e)) hvalid
        (he.trans hk)
    refine ⟨fun h => h.mono ?_, fun h => h.mono ?_⟩
    · rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl) -
      · exact Or.inl (by rw [← one r e he, D.pieceColour_pieceAt])
      · exact Or.inr (Or.inl (by rw [← one r' e he, D.pieceColour_pieceAt]))
      · exact Or.inr (Or.inr rfl)
    · rintro _ (rfl | rfl | rfl) hij
      · obtain ⟨e, rfl⟩ := D.exists_pieceAt (r := r) (x := x) fun h => by
          simp [D.pieceColour_of_absent γ h] at hij
        exact Or.inl ⟨e, hk.symm, (D.pieceColour_pieceAt γ e).symm⟩
      · obtain ⟨e, rfl⟩ := D.exists_pieceAt (r := r') (x := x) fun h => by
          simp [D.pieceColour_of_absent γ' h] at hij
        exact Or.inr (Or.inl ⟨e, hk.symm, (D.pieceColour_pieceAt γ' e).symm⟩)
      · exact Or.inr (Or.inr rfl)
  have lift : ∀ (k : Fin 4) (x : D.Piece), s(P k, P (k + 1)) = D.pieceEnds x →
      s((P k, (1 / 2 : ℝ)), (P (k + 1), 1 / 2)) =
        s((D.pieceTail x, (1 / 2 : ℝ)), (D.pieceHead x, 1 / 2)) := fun k x h =>
    congrArg (Sym2.map fun p => (p, (1 / 2 : ℝ))) h
  constructor
  · rintro ⟨u, hu', rfl⟩
    rcases y.membrane_circleSide_cases hl hu hm hu' with
      ⟨p, hp, hP'⟩ | ⟨p, hp, hP'⟩ | ⟨k, hp, hP'⟩
    · exact Or.inl ⟨p, hp, (hat r γ p).1 hP'⟩
    · exact Or.inr (Or.inl ⟨p, hp, (hat r' γ' p).1 hP'⟩)
    · obtain ⟨x, hx, hk⟩ : ∃ x, D.IsSquarePiece c x ∧ s(P k, P (k + 1)) = D.pieceEnds x := by
        have hmem : s(P k, P (k + 1)) ∈ (D.squarePieces c).image D.pieceEnds :=
          hP ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
        obtain ⟨x, hx, hk⟩ := Finset.mem_image.1 hmem
        exact ⟨x, (Finset.mem_filter.1 hx).2, hk.symm⟩
      exact Or.inr (Or.inr ⟨x, hx, hp.trans (lift k x hk), (hon k x hx hk).1 hP'⟩)
  · rintro (⟨p, rfl, hP'⟩ | ⟨p, rfl, hP'⟩ | ⟨x, hx, rfl, hP'⟩)
    · exact y.exists_circleSide_lowerVertical hl ((hat r γ p).2 hP')
    · exact y.exists_circleSide_upperVertical hu ((hat r' γ' p).2 hP')
    · obtain ⟨k, hk⟩ : ∃ k, s(P k, P (k + 1)) = D.pieceEnds x := by
        have hmem : D.pieceEnds x ∈ Finset.univ.image fun k => s(P k, P (k + 1)) :=
          hP ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩)
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem
        exact ⟨k, hk⟩
      rw [← lift k x hk]
      exact y.exists_circleSide_quadSide hl hu hm ((hon k x hx hk).2 hP')

end DrawnDiagram

end GlFoam
