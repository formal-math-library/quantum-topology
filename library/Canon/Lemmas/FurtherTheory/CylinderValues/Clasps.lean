/-
Rows of clasps have no tripod in their values.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.Lemmas.FurtherTheory.CylinderValues.FirstDegree
import Canon.Lemmas.FurtherTheory.CylinderValues.TwoColours
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BesideValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Exists
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.BesideEnds
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.BesideSame
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LagClass
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BoundaryPairs
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Descent
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.MoveValues

/-!
# Clasps side by side

The series of one clasp has two colours, so it has no diagram with exactly one vertex.  The series
of a row of clasps is the product of theirs and has none either, and so it is with the series `T_g`
of the normalisation.

## Main definitions

* `FurtherTheory.CylinderValues.clasp`: a clasp of a top arc and a bottom arc.
* `FurtherTheory.CylinderValues.claspSlabs`: the word of slabs of a row of clasps.

## Main results

* `FurtherTheory.CylinderValues.iDegreePart_one_tGenus`.
* `FurtherTheory.CylinderValues.exists_claspRow`.
-/

noncomputable section

namespace FurtherTheory.CylinderValues

open FiniteTypeFoundations Jacobi StrandChord
open JacobiSeries (iDegreePart recolour)

/-- **The series `T_g` has no diagram with exactly one vertex.** -/
theorem iDegreePart_one_tGenus (Φ : CompletedChordAlgebra ℚ (Fin 3)) (g : ℕ) :
    iDegreePart ℚ _ 1 (tGenus Φ g) = 0 :=
  iDegreePart_one_prod _ _ fun i _ => by
    rw [iDegreePart_recolour, iDegreePart_one_eq_zero fun f hf => by
      simpa using Fintype.card_le_of_injective f hf, map_zero]

/-- A diagram without circles has a surgery value. -/
theorem exists_isSurgeryValue_of_isEmpty {g f : ℕ} (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (D : QTangleDecomposition (ArcIndex g f ⊕ Fin 0)) : ∃ u, IsSurgeryValue Φ D 0 u := by
  set G := ofOpenSeries (ArcIndex g f ⊕ Fin 0)
    (canonicalLift (D.withNu Φ fun x => D.numMinima x + if Sum.isRight x then 1 else 0)) with hGdef
  have hG : G = JacobiSeries.recolour ℚ Sum.inl
      (JacobiSeries.recolour ℚ (Sum.elim id Fin.elim0) G) * 1 := by
    rw [mul_one, JacobiSeries.recolour_recolour_apply]
    refine ((congrArg (fun w => JacobiSeries.recolour ℚ w G) (funext fun x => ?_)).trans
      (JacobiSeries.recolour_id_apply G)).symm
    rcases x with x | x
    · rfl
    · exact x.elim0
  have hgauss : IsGaussianAlong ((0 : Matrix (Fin 0) (Fin 0) ℤ).map ((↑) : ℤ → ℚ)) G :=
    hG ▸ (isGaussianAlong_one_of_isEmpty _).recolour_inl_mul _
  exact ⟨_, by rw [Matrix.det_isEmpty]; exact one_ne_zero, _, isSymmetrizedLift_canonicalLift _ _,
    hgauss, rfl⟩

/-- A positive clasp of a top arc and a bottom arc. -/
def clasp : QTangleDecomposition (ArcIndex 1 1 ⊕ Fin 0) where
  levels :=
    let p : NonAssocWord Bool := .of false * .of true
    let q : NonAssocWord Bool := .of false * (.of true * (.of false * .of true))
    let r : NonAssocWord Bool := .of false * (.of true * .of false * .of true)
    let s : NonAssocWord Bool := .of false * (.of false * .of true * .of true)
    [⟨.cap (.of () * .of () * .of ()) 2 (hi := by decide), p, p * p, rfl, rfl, by decide⟩,
      ⟨.move true (.of ()) 0 (.of ()) (.of ()) (.of () * .of ()) (hi := by decide), p * p, q,
        rfl, rfl, by decide⟩,
      ⟨.move false (.of () * .of ()) 1 (.of ()) (.of ()) (.of ()) (hi := by decide), q, r, rfl,
        rfl, by decide⟩,
      ⟨.crossing false (.of () * (.of () * .of ())) 1 (hi := by decide), r, s, rfl, rfl,
        by decide⟩,
      ⟨.crossing false (.of () * (.of () * .of ())) 1 (hi := by decide), s, r, rfl, rfl,
        by decide⟩,
      ⟨.move true (.of () * .of ()) 1 (.of ()) (.of ()) (.of ()) (hi := by decide), r, q, rfl,
        rfl, by decide⟩,
      ⟨.move false (.of ()) 0 (.of ()) (.of ()) (.of () * .of ()) (hi := by decide), q, p * p,
        rfl, rfl, by decide⟩,
      ⟨.cup (.of () * (.of () * .of ())) 0 (hi := by decide), p * p, p, rfl, rfl, by decide⟩]
  top := .of false * .of true
  bottom := .of false * .of true
  joins := rfl
  closed := Sum.isRight
  walk := Sum.elim (Sum.elim
      (fun _ => [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0),
        (7, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)])
      fun _ => [(8, 1), (7, 3), (6, 3), (5, 3), (4, 3), (3, 3), (2, 3), (1, 3),
        (1, 2), (2, 2), (3, 2), (4, 1), (5, 2), (6, 2), (7, 2), (8, 0)]) Fin.elim0
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := by decide
  walk_circle := by decide
  walk_start := by decide

open Autonomous.WordCat (Slab)
open CylinderLie (leftBracketedWord)

/-- One more letter on the right. -/
theorem leftBracketedWord_succ (g : ℕ) :
    leftBracketedWord (g + 1) = leftBracketedWord g * NonAssocWord.of () := by
  rw [leftBracketedWord, leftBracketedWord, List.replicate_succ', NonAssocWord.standard,
    NonAssocWord.standard, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList, List.foldl_append]
  rfl

/-- The slabs of `g` clasps side by side, from below. -/
def claspSlabs : ℕ → List (Slab TangleB.RibbonCat.sig)
  | 0 => []
  | g + 1 => clasp.slabWord.map (Slab.addLeft (List.replicate g [true, false]).flatten) ++
      (claspSlabs g).map (Slab.addRight [true, false])

/-- **Rows of clasps** have surgery values without diagrams with exactly one vertex. -/
theorem exists_claspRow (Φ : CompletedChordAlgebra ℚ (Fin 3)) (g : ℕ) :
    ∃ (E : QTangleDecomposition (ArcIndex g g ⊕ Fin 0)) (u : JacobiSeries ℚ (ArcIndex g g)),
      E.closed = Sum.isRight ∧ E.top = bulletWord (leftBracketedWord g) ∧
      E.bottom = bulletWord (leftBracketedWord g) ∧
      (∀ a, E.entryPlace (.inl a) = endPlace a false) ∧ E.slabWord = claspSlabs g ∧
      IsSurgeryValue Φ E 0 u ∧ iDegreePart ℚ _ 1 u = 0 := by
  induction g with
  | zero =>
    obtain ⟨u, hu⟩ := exists_isSurgeryValue_of_isEmpty Φ LMOExamples.noStrands
    refine ⟨LMOExamples.noStrands, u, funext fun x => isEmptyElim x, rfl, rfl,
      fun a => isEmptyElim a, rfl, hu, iDegreePart_one_eq_zero (fun f _ => isEmptyElim (f 0)) u⟩
  | succ g ih =>
    obtain ⟨A, u, hc, ht, hb, hp, hs, hu, h1⟩ := ih
    obtain ⟨D, h⟩ := QTangleDecomposition.exists_isBeside (A := A) (B := clasp)
    obtain ⟨v, hv⟩ := exists_isSurgeryValue_of_isEmpty Φ clasp
    have hval := h.isSurgeryValue hu hv
    rw [show Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 0 0 0) =
      (0 : Matrix (Fin (0 + 0)) (Fin (0 + 0)) ℤ) from Matrix.ext fun i => Fin.elim0 i] at hval
    refine ⟨D.renamed (sideComponents g g 0 1 1 0), _, ?_, ?_, ?_, ?_, ?_, hval, ?_⟩
    · refine funext fun x => ?_
      obtain ⟨w, rfl⟩ := (sideComponents g g 0 1 1 0).surjective x
      show D.closed ((sideComponents g g 0 1 1 0).symm (sideComponents g g 0 1 1 0 w)) = _
      rw [Equiv.symm_apply_apply, h.closed, hc]
      rcases w with (i | i) | (i | i)
      · rcases i with i | i <;> rfl
      · exact i.elim0
      · rcases i with i | i <;> rfl
      · exact i.elim0
    · rw [leftBracketedWord_succ, map_mul, ← ht]
      exact h.top
    · rw [leftBracketedWord_succ, map_mul, ← hb]
      exact h.bottom
    · intro a
      obtain ⟨w, hw⟩ := (sideComponents g g 0 1 1 0).surjective (Sum.inl a)
      rw [← hw, (D.renamed_places _ w).1]
      have hlen : ∀ v : NonAssocWord Bool, v = bulletWord (leftBracketedWord g) →
          (Kontsevich.Level.signList v).length = 2 * g := fun v hv => by
        have := congrArg List.length (boundarySigns_bulletWord (leftBracketedWord g))
        rw [← hv, boundarySigns, List.length_map, CylinderLie.length_word] at this
        simpa [mul_comm] using this
      rcases w with (i | i) | (i | i)
      · rw [h.entryPlace_left (by rw [hc]; rfl), hp]
        rcases i with i | i
        · obtain rfl : a = Sum.inl (Fin.castAdd 1 i) := (Sum.inl_injective hw).symm
          simp [endPlace, pairRank_eq]
        · obtain rfl : a = Sum.inr (Fin.castAdd 1 i) := (Sum.inl_injective hw).symm
          simp [endPlace, pairRank_eq]
      · exact i.elim0
      · rw [h.entryPlace_right rfl]
        rcases i with i | i
        · obtain rfl : a = Sum.inl (Fin.natAdd g i) := (Sum.inl_injective hw).symm
          obtain rfl : i = 0 := Subsingleton.elim _ _
          rw [show clasp.entryPlace (Sum.inl (Sum.inl 0)) = (true, 0) by decide]
          simp [endPlace, pairRank_eq, QTangleDecomposition.shiftPlace, hlen _ ht]
        · obtain rfl : a = Sum.inr (Fin.natAdd g i) := (Sum.inl_injective hw).symm
          obtain rfl : i = 0 := Subsingleton.elim _ _
          rw [show clasp.entryPlace (Sum.inl (Sum.inr 0)) = (false, 1) by decide]
          simp [endPlace, pairRank_eq, QTangleDecomposition.shiftPlace, hlen _ hb]
      · exact i.elim0
    · show D.slabWord = _
      rw [h.slabWord_eq, hs, hb, boundarySigns_bulletWord, CylinderLie.length_word]
      rfl
    · refine iDegreePart_one_mul ?_ ?_
      · rw [iDegreePart_recolour, h1, map_zero]
      · rw [iDegreePart_recolour, iDegreePart_one_eq_zero fun f hf => by
          simpa using Fintype.card_le_of_injective f hf, map_zero]

end FurtherTheory.CylinderValues

end
