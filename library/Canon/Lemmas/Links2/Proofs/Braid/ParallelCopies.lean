import Canon.Lemmas.LMOV.Assembly.Copies
import Canon.Lemmas.Links2.Proofs.Braid.CableWords

/-!
# Parallel copies of the strands of a labelled braid word

The proofs about the integrality of link invariants replace every strand of a labelled braid word by
parallel copies, whose number depends on the label.  The word of the copies is the official cabled
word.

## Main results

* `Published2.Links.CableWords.word_copies`: the word of the parallel copies.
* `Published2.Links.CableWords.lab_copies`: their labels and sizes.
-/

open Finset KnotsQuivers LMOV.Cable LMOV.Configuration

namespace Published2.Links.CableWords

variable (B : Bundled) (m : ℕ → ℕ) (b : ℕ → ℕ → ℕ)

/-- **Parallel copies.** Let `B` be a labelled word that comes from the braid word `w`, and replace
every strand of the class `c` by `m c` parallel copies.  The word of the copies is the official
cabled word of `w`, in which a strand of the class `c` becomes `m c` strands. -/
theorem word_copies {w : List (Fin (B.k - 1) × Bool)} (hw : B.word = letters w) :
    (B.copies m b).k = ∑ i : Fin B.k, m (B.lab i) ∧
      (B.copies m b).word = letters (labelledCableWord (fun i : Fin B.k => m (B.lab i)) w) :=
  ⟨sum_range _, (congrArg (expandWord · _) hw).trans (letters_labelledCableWord w (m ∘ B.lab)).symm⟩

/-- The copy `j` of a strand of the class `c` has the class `Nat.pair c j`, whose bundle size is
`b c j`. -/
theorem lab_copies (p : Fin B.k) {j : ℕ} (hj : j < m (B.lab p)) :
    (B.copies m b).lab (∑ i ∈ Iio p, m (B.lab i) + j) = Nat.pair (B.lab p) j ∧
      (B.copies m b).size (Nat.pair (B.lab p) j) = b (B.lab p) j :=
  ⟨sum_Iio_eq_offset (m ∘ B.lab) p ▸ Bundled.lab_copies hj, Bundled.size_copies _ _⟩

end Published2.Links.CableWords
