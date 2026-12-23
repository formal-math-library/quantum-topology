import Canon.Lemmas.BraidGroup.Markov
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Stabilisation

/-!
# Braid words with one more strand

The proofs about closed braids add a strand to a braid word, `Canon.BraidWord.addStrand`, by reading
the same letters on one more strand.  On braids this is the official map `BraidGroup.addStrand`.

## Main results

* `Published3.Links.ClosedBraid.ofWord_addStrand`: the braid of a word read on one more strand is
  the braid of the word with a strand added.
-/

namespace Published3.Links.ClosedBraid

/-- **Adding a strand.**  Let `f` and `g` be the homomorphisms between the two braid groups on
`n + 1` and on `n + 2` strands that match the generators.  They carry the braids of a word and of
the same word with one more strand to an official braid and to that braid with one more strand. -/
theorem ofWord_addStrand {n : ℕ} (f : Canon.BraidGroup (n + 1) →* BraidGroup (n + 1))
    (hf : ∀ i, f (Canon.BraidGroup.σ i) = BraidGroup.sigma i)
    (g : Canon.BraidGroup (n + 2) →* BraidGroup (n + 2))
    (hg : ∀ i, g (Canon.BraidGroup.σ i) = BraidGroup.sigma i) (w : Canon.BraidWord (n + 1)) :
    g (Canon.BraidGroup.ofWord (Canon.BraidWord.addStrand w)) =
      BraidGroup.addStrand n (f (Canon.BraidGroup.ofWord w)) := by
  induction w with
  | nil =>
    have h : Canon.BraidWord.addStrand ([] : Canon.BraidWord (n + 1)) = [] := rfl
    rw [h, Canon.BraidGroup.ofWord_nil, Canon.BraidGroup.ofWord_nil, map_one, map_one, map_one]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    have h : Canon.BraidWord.addStrand ((i, b) :: w) =
        (i.castSucc, b) :: Canon.BraidWord.addStrand w := rfl
    have hi := BraidGroup.addStrand_sigma n i
    rw [h, Canon.BraidGroup.ofWord_cons, Canon.BraidGroup.ofWord_cons, map_mul, map_mul, map_mul,
      ih]
    cases b
    · rw [cond_false, cond_false, map_inv, map_inv, map_inv, hf, hg, hi]
    · rw [cond_true, cond_true, hf, hg, hi]

end Published3.Links.ClosedBraid
