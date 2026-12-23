import Canon.Lemmas.LMOV.Configuration.Refinement
import Canon.Lemmas.Links2.Proofs.Braid.CableWords
import Canon.Published2.Braid.Satellite

/-!
# Labelled braid words with words inserted in parallel strands

The proofs about the integrality of link invariants refine a labelled braid word: a strand is
replaced by parallel strands, whose number depends on the label, and above the first strand with
each label a braid word is inserted in them.  The result is the official satellite of the word.

## Main results

* `Published2.Links.CableWords.refineWord_eq`: the inserted words.
* `Published2.Links.CableWords.word_refine`: the whole word.
* `Published2.Links.CableWords.lab_refine`: the labels.
-/

open Finset KnotsQuivers LMOV.Cable LMOV.Configuration Published2.Braid

namespace Published2.Links.CableWords

variable (B : Bundled) (m : ℕ → ℕ) (u : ∀ c, List (Fin (m c - 1) × Bool))

/-- The word that is inserted at a place of a labelled braid word: the word of its label if no
earlier place has this label, and the empty word otherwise. -/
def firstWord (i : Fin B.k) : List (Fin (m (B.lab i) - 1) × Bool) :=
  if ∀ j < i, B.lab j ≠ B.lab i then u (B.lab i) else []

variable {B m}

/-- The number of strands before a place in the two forms. -/
theorem sum_Iio_eq_offset_parts (p : Fin B.k) :
    ∑ i ∈ Iio p, m (B.lab i) = offset (B.parts m) p :=
  (sum_Iio_eq_offset (m ∘ B.lab) p).trans
    (offset_congr fun _ hq => (Bundled.parts_of_lt (hq.trans p.2)).symm)

/-- The inserted words stand side by side as in the official notion. -/
theorem refineWord_eq :
    B.refineWord m (fun c => letters (u c)) =
      letters (sideBySide (fun i : Fin B.k => m (B.lab i)) (firstWord B m u)) := by
  rw [Bundled.refineWord, letters, sideBySide, List.map_flatMap, ← List.map_coe_finRange_eq_range,
    List.flatMap_map]
  refine congrArg (List.flatMap · _) (funext fun i => ?_)
  rw [List.map_map]
  by_cases hi : ∀ j < i, B.lab j ≠ B.lab i
  · rw [Bundled.blockWord, if_pos fun q hq => hi ⟨q, hq.trans i.2⟩ hq, firstWord, if_pos hi,
      Garside.shiftWord, letters, List.map_map]
    refine List.map_congr_left fun x _ => Prod.ext ?_ rfl
    exact (Nat.add_comm _ _).trans (congrArg (· + x.1.val) (sum_Iio_eq_offset_parts i).symm)
  · rw [Bundled.blockWord, if_neg fun h => hi fun j hj => h j hj, firstWord, if_neg hi]
    rfl

/-- **Inserted words.** Let `B` be a labelled word that comes from the braid word `w`.  Replace
every strand of the class `c` by `m c` parallel ones, each a bundle of size `g c`, and insert the
braid word `u c` above the first strand of the class.  The result is the official satellite of `w`
with these numbers of strands and these words. -/
theorem word_refine (g : ℕ → ℕ) {w : List (Fin (B.k - 1) × Bool)} (hw : B.word = letters w) :
    (B.refine m g fun c => letters (u c)).k = ∑ i : Fin B.k, m (B.lab i) ∧
      (B.refine m g fun c => letters (u c)).word =
        letters (satelliteWord (fun i : Fin B.k => m (B.lab i)) (firstWord B m u) w) := by
  have e : (fun i : Fin B.k => B.parts m i) = fun i : Fin B.k => m (B.lab i) :=
    funext fun i => Bundled.parts_of_lt i.2
  refine ⟨(sum_range _).trans (congrArg (fun f => ∑ i, f i) e), ?_⟩
  rw [satelliteWord, letters, List.map_append]
  refine congrArg₂ (· ++ ·) (refineWord_eq u) ?_
  rw [hw, ← letters_labelledCableWord, e]
  rfl

/-- All parallel strands keep the class of their strand. -/
theorem lab_refine (g : ℕ → ℕ) (p : Fin B.k) {j : ℕ} (hj : j < m (B.lab p)) :
    (B.refine m g fun c => letters (u c)).lab (∑ i ∈ Iio p, m (B.lab i) + j) = B.lab p := by
  rw [sum_Iio_eq_offset_parts]
  exact Bundled.lab_refine (by rwa [Bundled.parts_of_lt p.2])

end Published2.Links.CableWords
