import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.Kontsevich.Milnor.DeframeFeet
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Removing a self-chord from the deframing of a chord diagram

The deframing is an alternating sum over the sets of self-chords that are made isolated, and the
diagram without a given self-chord does not see whether this chord is made isolated. So the
removal of a chord with both feet on one strand kills the deframing of every chord diagram, and
with it the terms of the Kontsevich integral of a string link without framing.

## Main results

* `Kontsevich.stringLinkIntegral.removeChord_deframed`: the removal kills a deframing.
* `Kontsevich.stringLinkIntegral.removeChord_unframedTerm`: it kills the terms without framing.
-/

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi TangleDiagram TangleSpace

variable {m d : ℕ}

/-- The intervals of a string link are no circled stars. -/
theorem intervals_ne_circledAsterisk (m : ℕ) :
    ∀ _ : Fin m, SiteKind.interval ≠ SiteKind.circledAsterisk := fun _ h => nomatch h

/-- The removal of a chord from the class of a chord diagram, summed over the sets of chords. -/
theorem removeChord_ofFeet {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) (a b : Fin m) :
    removeChord (intervals_ne_circledAsterisk m) a b (ofFeet W) =
      ∑ J : Finset (Fin d),
        chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b (TangleSpace.of ℂ _
            ((feetDiagram W hW).part (chordColouring W hW J)
              (isNodeColoring_chordColouring W hW J) 0)) •
          TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval)
            ((feetDiagram W hW).part (chordColouring W hW J)
              (isNodeColoring_chordColouring W hW J) 1) := by
  rw [ofFeet, dif_pos hW, removeChord_of]
  exact sum_colourings_feetDiagram W hW fun c h =>
    chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b
        (TangleSpace.of ℂ _ ((feetDiagram W hW).part c h 0)) •
      TangleSpace.of ℂ (fun _ : Fin m => SiteKind.interval) ((feetDiagram W hW).part c h 1)

/-- A set of chords whose part has the feet of one chord from `a` to `a` is one self-chord. -/
theorem exists_eq_singleton_of_numLegs_eq {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    {J : Finset (Fin d)} {a : Fin m}
    (h : ((feetDiagram W hW).part (chordColouring W hW J)
      (isNodeColoring_chordColouring W hW J) 0).numLegs = chordFeet a a) :
    ∃ j ∈ selfChords W, J = {j} := by
  have h2 := sum_numLegs_eq_card ((feetDiagram W hW).part (chordColouring W hW J)
    (isNodeColoring_chordColouring W hW J) 0)
  rw [h, sum_chordFeet] at h2
  have hcard : Fintype.card ((feetDiagram W hW).part (chordColouring W hW J)
      (isNodeColoring_chordColouring W hW J) 0).L = (J ×ˢ (Finset.univ : Finset Bool)).card :=
    Fintype.card_of_subtype (J ×ˢ (Finset.univ : Finset Bool)) fun x => by
      rw [Finset.mem_product]
      exact (and_iff_left (Finset.mem_univ _)).trans
        (chordColouring_eq_zero_iff W hW J x.1 x.2).symm
  rw [hcard, Finset.card_product, Finset.card_univ, Fintype.card_bool] at h2
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show J.card = 1 by omega)
  have hside : ∀ bb : Bool, (j, bb) ∈ W a := fun bb => by
    obtain ⟨s, hs⟩ := hW.2.2 (j, bb)
    have hpos : 0 < ((feetDiagram W hW).part (chordColouring W hW {j})
        (isNodeColoring_chordColouring W hW {j}) 0).numLegs s :=
      List.length_pos_of_mem (a := ⟨(j, bb),
          chordColouring_of_mem W hW (Finset.mem_singleton_self j) bb⟩)
        (((feetDiagram W hW).mem_legs_restrict _
          ((isNodeColoring_chordColouring W hW {j}).isPart 0) s _).mpr hs)
    rw [h] at hpos
    by_cases hsa : s = a
    · exact hsa ▸ hs
    · simp [chordFeet, hsa] at hpos
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hside false, hside true⟩, rfl⟩

/-- **Removing a self-chord kills the deframing of a chord diagram.** -/
theorem removeChord_deframed (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W) (a : Fin m) :
    removeChord (intervals_ne_circledAsterisk m) a a (deframed W) = 0 := by
  classical
  unfold deframed
  simp only [map_sum, map_smul]
  let q : Finset (Fin d) → ℂ := fun J =>
    chordCount ℂ (fun _ : Fin m => SiteKind.interval) a a (TangleSpace.of ℂ _
      ((feetDiagram W hW).part (chordColouring W hW J) (isNodeColoring_chordColouring W hW J) 0))
  let R : Finset (Fin d) → Finset (Fin d) → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
    fun S J => if h : IsFeetCode (isolated W S) then TangleSpace.of ℂ _
      ((feetDiagram (isolated W S) h).part (chordColouring (isolated W S) h J)
        (isNodeColoring_chordColouring _ h J) 1) else 0
  have hterm : ∀ S ∈ (selfChords W).powerset,
      removeChord (intervals_ne_circledAsterisk m) a a (ofFeet (isolated W S)) =
        ∑ J : Finset (Fin d), q J • R S J := fun S hS => by
    have hS' := Finset.mem_powerset.mp hS
    have hWS := isFeetCode_isolated hW hS'
    rw [removeChord_ofFeet hWS]
    refine Finset.sum_congr rfl fun J _ => congrArg₂ (· • ·) ?_ (by simp only [R, dif_pos hWS])
    simp only [q, chordCount_of]
    have hn : ((feetDiagram (isolated W S) hWS).part (chordColouring (isolated W S) hWS J)
        (isNodeColoring_chordColouring _ hWS J) 0).numLegs =
        ((feetDiagram W hW).part (chordColouring W hW J)
          (isNodeColoring_chordColouring W hW J) 0).numLegs :=
      funext fun s => ((isolated_perm hW hS' s).filterMap _).length_eq
    rw [hn]
    rfl
  rw [Finset.sum_congr rfl fun S hS => congrArg ((-1 : ℂ) ^ S.card • ·) (hterm S hS)]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun J _ => ?_
  by_cases hq : q J = 0
  · simp [hq]
  obtain ⟨j, hj, rfl⟩ : ∃ j ∈ selfChords W, J = {j} := by
    simp only [q, chordCount_of, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hq
    exact exists_eq_singleton_of_numLegs_eq hW hq.2
  rw [← Finset.insert_erase hj, Finset.sum_powerset_insert (Finset.notMem_erase j _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSj : j ∉ S := fun h => Finset.notMem_erase j _ (Finset.mem_powerset.mp hS h)
  have hsub : S ⊆ selfChords W := (Finset.mem_powerset.mp hS).trans (Finset.erase_subset _ _)
  have h1 := isFeetCode_isolated hW hsub
  have h2 := isFeetCode_isolated hW (Finset.insert_subset hj hsub)
  have hR : R (insert j S) {j} = R S {j} := by
    simp only [R, dif_pos h1, dif_pos h2]
    refine congrArg _ (part_chordColouring_one_congr h1 h2 {j} fun s => ?_)
    unfold isolated
    rw [List.filter_append, List.filter_append]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · induction W s with
      | nil => rfl
      | cons f l ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases hf : f.1 = j <;> cases f.2 <;> by_cases hS' : f.1 ∈ S <;>
          simp_all [List.filter_flatMap]
    · simp only [List.filter_filter]
      refine List.filter_congr fun f _ => ?_
      by_cases hf : f.1 = j
      · simp [hf, hSj]
      · simp [hf]
  rw [hR, Finset.card_insert_of_notMem hSj, pow_succ, mul_neg, mul_one, neg_smul, add_neg_cancel]

/-- **Removing a self-chord kills the terms of the integral without framing.** -/
theorem removeChord_unframedTerm (T : TangleB m 0) (d : ℕ) (a : Fin m) :
    removeChord (intervals_ne_circledAsterisk m) a a (unframedTerm T d) = 0 := by
  unfold unframedTerm
  refine finsum_induction (fun x => removeChord (intervals_ne_circledAsterisk m) a a x = 0)
    (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) fun W => ?_
  by_cases hW : IsFeetCode W
  · rw [map_smul, removeChord_deframed W hW, smul_zero]
  · rw [coefficient_eq_zero_of_not_isFeetCode T hW, zero_smul, map_zero]

end stringLinkIntegral

end Kontsevich
