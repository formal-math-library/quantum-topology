import Canon.Lemmas.Links2.BracketedBraid.Value
import Canon.Lemmas.Links2.Proofs.HorizontalChord.Associator
import Canon.Lemmas.Links2.Proofs.HorizontalChord.DrinfeldSeries
import Canon.Lemmas.Links2.Proofs.Kontsevich.LevelSteps
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CombValue

/-!
# The value of a braid in the comb

The proofs give a series of horizontal chord diagrams to every word in the generators of the braid
group, on strands with the brackets `((x x) x) ⋯ x`. They read a word from the bottom to the top and
number the strands by their places at the bottom. For a Drinfeld series this is the official
integral of every diagram of the braid with these brackets above and below.

## Main results

* `Published2.Links.HorizontalChord.integral_eq_placeValue`: the value of a word.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open StrandChord StrandChord.CompletedChordAlgebra Canon.FiniteType
open BracketedBraid (up braid braid_append IsBraid strandSeries inr_sw_mul_inl inr_mul_inl_mul)
open Canon.BraidGroup (left right)
open Canon.FiniteType.StrandBlocks
open Canon.HorizontalChordAlgebra (strandMapSeries)
open SemidirectProduct (inl inr)
open StandardForms.AssociatorIndependence (TangleDiagram)
open StrandChord.MonomialCoherence (assocAt assocAt_zero comb combWord comb_leftComb_succ leftComb
  length_leftComb)
open StrandChord.SlicedPlat (combWord_substAt_pair rPair sw)

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Renaming the strands of a series of the proofs is the official permutation of the strands. -/
theorem seriesToDiagrams_relabel (s : Equiv.Perm (Fin m)) {x}
    {u : (CompletedChordAlgebra R (Fin m))ˣ} (h : seriesToDiagrams R x = u.val) :
    seriesToDiagrams R (relabel s x) = (permAut R (Fin m) s u).val := by
  rw [relabel, seriesToDiagrams_strandMapSeries, h]
  rfl

variable [Algebra ℚ R] {Φ : Canon.FreeSeries R (Fin 2)}

/-- The half-twists of two single strands are the official R-matrix and its inverse. -/
theorem seriesToDiagrams_halfBraid {i j : Fin m} (h : i ≠ j) (b : Bool) :
    seriesToDiagrams R (halfBraid {i} {j} (if b then 1 else -1)) =
      (if b then rMatrix R i j else (rMatrix R i j)⁻¹).val := by
  have h1 : seriesToDiagrams R (halfBraid {i} {j} 1) = (rMatrix R i j).val := by
    rw [halfBraid, seriesToDiagrams_expHalf, Int.cast_one, one_smul, pairChord,
      Finset.sum_singleton, Finset.sum_singleton, seriesToDiagrams_chordSeries R h]
    rfl
  cases b with
  | true => exact h1
  | false =>
    refine Units.eq_inv_of_mul_eq_one_right ?_
    rw [← h1, ← map_mul]
    exact (congrArg _ (halfBraid_neg_mul _ _ 1)).trans (map_one _)

/-- A Drinfeld series of the proofs gives an associator. -/
theorem isAssociator (hΦ : IsDrinfeldSeries Φ) :
    IsAssociator R (associatorOfSeries R (freeSeriesEquiv R (Fin 2) Φ)) :=
  isAssociator_evalChords ((isDrinfeldSeries_iff Φ).1 hΦ)

/-- The official value of a Drinfeld series on three strands, as an invertible element. -/
def associator (hΦ : IsDrinfeldSeries Φ) : (CompletedChordAlgebra R (Fin 3))ˣ :=
  (isAssociator hΦ).unit

/-- A Drinfeld series of the proofs on three blocks of strands is the official value of the series
on three strands, with the strands of the blocks over them. -/
theorem seriesToDiagrams_assoc (hΦ : IsDrinfeldSeries Φ) (A B C : Finset (Fin m)) :
    seriesToDiagrams R (assoc A B C Φ) = (pullU R (blockMap A B C) (associator hΦ)).val := by
  rw [assoc, seriesToDiagrams_strandMapSeries, seriesToDiagrams_onThreeStrands]
  rfl

/-- The brackets `((x x) x) ⋯ x` need no moves. -/
theorem comb_leftComb (hΦ : IsDrinfeldSeries Φ) (N k : ℕ) :
    comb (isAssociator hΦ) N 0 (leftComb k) 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [comb_leftComb_succ, ih, assocAt_zero, mul_one]

/-- **The value of a letter** in the comb, with the exchange of the two strands, is that of the
official representation of the braid group. -/
theorem exists_placeCrossing (hΦ : IsDrinfeldSeries Φ) (x : Fin (m - 1) × Bool) :
    ∃ y : (CompletedChordAlgebra R (Fin m))ˣ,
      seriesToDiagrams R (placeCrossing Φ x.1 (if x.2 then 1 else -1)) = y.val ∧
      inr (sw m x.1) * inl y = braidRep (isAssociator hΦ) m (braid m [((x.1 : ℕ), x.2)]) := by
  obtain ⟨i, b⟩ := x
  obtain ⟨hbc, hAb, hAc⟩ := disjoint_crossing i
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by have := i.2; omega⟩
  have hl := length_leftComb k
  set g := (assocAt (isAssociator hΦ) (k + 2) 0 i 1 1)⁻¹ with hg
  -- the two regroupings are inverse to each other
  have h1 : seriesToDiagrams R (assoc (Finset.Iio (left i)) {left i} {right i} Φ) = g⁻¹.val := by
    rw [seriesToDiagrams_assoc hΦ, hg, inv_inv]
    refine congrArg (fun f => (pullU R f (associator hΦ)).val) (funext fun a => ?_)
    simp only [blockMap, MonomialCoherence.cable, Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def,
      Fin.ext_iff, left, right]
    split_ifs <;> first | rfl | omega
  have h2 : seriesToDiagrams R (assoc {right i} {left i} (Finset.Iio (left i)) Φ) = g.val := by
    rw [← inv_inv g]
    refine Units.eq_inv_of_mul_eq_one_right ?_
    rw [← h1, ← map_mul, assoc_mul_rev hΦ hbc.symm hAc.symm hAb.symm, map_one]
  have h3 : assoc {left i} {right i} (Finset.Iio (left i)) Φ =
      relabel (Equiv.swap (left i) (right i))
        (assoc {right i} {left i} (Finset.Iio (left i)) Φ) := by
    rw [relabel_assoc, image_Iio_swap le_rfl, Finset.map_singleton, Finset.map_singleton]
    simp
  have h4 : sw (k + 2) i = Equiv.swap (left i) (right i) := dif_pos i.2
  refine ⟨permAut R _ (sw (k + 2) i) g * (if b then rPair (k + 2) i else (rPair (k + 2) i)⁻¹) *
    g⁻¹, ?_, ?_⟩
  · rw [placeCrossing, blockCrossing, map_mul, map_mul, h1, h3, seriesToDiagrams_relabel _ h2,
      halfBraid_comm, seriesToDiagrams_halfBraid (Finset.disjoint_singleton.1 hbc), ← h4,
      LevelSteps.rPair_eq (by omega)]
    rfl
  · rw [inr_sw_mul_inl (isAssociator hΦ) b (t := leftComb k) (c := 1) (by omega) (by omega),
      map_one, one_mul, inv_one, mul_one]
    refine (congrArg (g * ·) (combWord_substAt_pair (isAssociator hΦ) 0 i (leftComb k) (by omega)
      (by omega))).trans ?_
    rw [comb_leftComb hΦ, map_one, one_mul, hg, inv_mul_cancel]

/-- The letters of a word as those of a diagram, from the top down. -/
def letters (w : List (Fin (m - 1) × Bool)) : List (ℕ × Bool) :=
  (w.map fun x => ((x.1 : ℕ), x.2)).reverse

/-- **The value of a word** in the comb, with the permutation of the strands, is that of the
official representation of the braid group. -/
theorem exists_placeValue (hΦ : IsDrinfeldSeries Φ) (w : List (Fin (m - 1) × Bool)) :
    ∃ (s : Equiv.Perm (Fin m)) (y : (CompletedChordAlgebra R (Fin m))ˣ),
      seriesToDiagrams R (placeValue Φ w) = y.val ∧
      inr s * inl y = braidRep (isAssociator hΦ) m (braid m (letters w)) := by
  induction w with
  | nil => exact ⟨1, 1, map_one _, by simp [letters, braid]⟩
  | cons x w ih =>
    obtain ⟨s, y, hy, hs⟩ := ih
    obtain ⟨z, hz, hz'⟩ := exists_placeCrossing hΦ x
    have h1 := inr_mul_inl_mul (g := 1) (a := braidRep (isAssociator hΦ) m (braid m (letters w)))
      (b := braidRep (isAssociator hΦ) m (braid m [((x.1 : ℕ), x.2)]))
      (by rw [hs, one_mul, inv_one, mul_one]) (by rw [hz', one_mul, inv_one, mul_one])
    have h2 : sw m x.1 = Equiv.swap (left x.1) (right x.1) := dif_pos x.1.2
    refine ⟨_, _, ?_, h1.trans ?_⟩
    · rw [placeValue, map_mul, hz, seriesToDiagrams_relabel _ hy, h2, Equiv.swap_inv]
      rfl
    · rw [one_mul, inv_one, mul_one, ← map_mul, ← braid_append]
      simp [letters]

/-- **The value of a word in the comb.** For a Drinfeld series the value of the proofs at a word in
the generators, on a comb of any number of strands, is the official integral of every diagram of the
braid with the brackets of the comb above and below. -/
theorem integral_eq_placeValue (hΦ : IsDrinfeldSeries Φ) {k : ℕ} (w : List (Fin (k + 1 - 1) × Bool))
    {T : TangleDiagram (up (leftComb k)) (up (leftComb k)) (k + 1) 0} (hT : IsBraid T (letters w)) :
    T.integral (associatorOfSeries R (freeSeriesEquiv R (Fin 2) Φ)) =
      strandSeries R (k + 1) (seriesToDiagrams R (placeValue Φ w)) := by
  obtain ⟨s, y, hy, hs⟩ := exists_placeValue hΦ w
  rw [hy]
  refine hT.integral_eq (length_leftComb k) (isAssociator hΦ) (s := s) ?_
  have h : combWord (isAssociator hΦ) (k + 1) 0 (leftComb k) 0 = 1 := comb_leftComb hΦ (k + 1) k
  rw [hs, h, map_one, one_mul, inv_one, mul_one]

end Published2.Links.HorizontalChord
