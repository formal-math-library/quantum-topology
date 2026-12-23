/-
The grading shift of a cap at the dual weight.
-/
import Canon.Lemmas.Crystal.ExtremalBraid
import Canon.Lemmas.FloerLinks.Webster.CapCoherenceSequence
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.RootSystem.WordRootOrder

/-!
# The box shift at the dual weight

An entry `i^(m)` of the extremal sequence of a word at a weight `x` is seen from the root `β` of
its letter: `d_i` is half the square length of `β` and `m` is the value of `x` on the coroot of
`β`. A reduced word of the longest element runs once through the positive roots, so the shift
`∑ d_i m (m - 1) / 2` does not depend on the word; and the sequence at the dual weight along the
reversed word is the sequence at the weight, read from the right.

## Main results

* `FloerLinks.Webster.boxShift_eq_of_isLongestWord`: the shift does not depend on the word.
* `FloerLinks.Webster.boxShift_dualWeight`: the shifts at `μ*` and at `μ` agree.
-/

namespace FloerLinks.Webster

open KLR.CupCap QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The term `d m (m - 1) / 2` of the box shift at a root `β`: `d` is half of the square length
of `β` and `m` is the value of `x` on its coroot. -/
noncomputable def rootShift (x : I → ℤ) (β : I →₀ ℤ) : ℕ :=
  (C.latticeForm β β / 2).toNat *
    (2 * C.weight x β / C.latticeForm β β).toNat.choose 2

/-- The term at the root of a letter is the term of that letter in the box shift. -/
theorem rootShift_wordProd (x : I → ℤ) (u : List I) (i : I) :
    rootShift C x (C.wordProd u (Finsupp.single i 1)) =
      C.d i * (C.weightWord u.reverse x i).toNat.choose 2 := by
  have hw := (C.d_mul_foldr_simpleReflection u.reverse x i).symm
  rw [List.reverse_reverse] at hw
  have hl : C.latticeForm (C.wordProd u (Finsupp.single i 1))
      (C.wordProd u (Finsupp.single i 1)) = 2 * C.d i := by
    rw [C.latticeForm_wordProd, C.latticeForm_single_single, C.cartan_diag]
    ring
  have hd : (2 * C.d i : ℤ) ≠ 0 := by
    have := C.d_pos i
    positivity
  rw [rootShift, hl, hw, ← mul_assoc, Int.mul_ediv_cancel_left _ hd,
    Int.mul_ediv_cancel_left _ two_ne_zero, Int.toNat_natCast]
  rfl

/-- The shift of the sequence of a final segment is the sum of the terms at its roots. -/
theorem sum_extremalSequence_choose (x : I → ℤ) :
    ∀ u v : List I, ((extremalSequence C v (C.weightWord u.reverse x)).map
        fun p => C.d p.1 * p.2.choose 2).sum =
      ∑ r : Fin v.length,
        rootShift C x (C.wordProd (u ++ v.take r) (Finsupp.single (v.get r) 1))
  | u, [] => by simp [extremalSequence]
  | u, i :: v => by
    have ih := sum_extremalSequence_choose x (u ++ [i]) v
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      CartanDatum.weightWord_cons] at ih
    rw [extremalSequence, List.map_cons, List.sum_cons, ih,
      show (∑ r : Fin (i :: v).length,
          rootShift C x (C.wordProd (u ++ (i :: v).take r) (Finsupp.single ((i :: v).get r) 1))) =
        rootShift C x (C.wordProd u (Finsupp.single i 1)) + ∑ r : Fin v.length,
          rootShift C x (C.wordProd (u ++ i :: v.take r) (Finsupp.single (v.get r) 1)) by
        simp [Fin.sum_univ_succ], rootShift_wordProd]
    simp

/-- The box shift of a reduced word of the longest element does not depend on the word. -/
theorem boxShift_eq_of_isLongestWord {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') (lam : I → ℕ) : boxShift C w lam = boxShift C w' lam := by
  have key : ∀ v : List I, C.IsLongestWord v → boxShift C v lam =
      ∑ᶠ β ∈ Set.range (C.wordRoot v), rootShift C (fun j => (lam j : ℤ)) β := fun v hv => by
    rw [finsum_mem_range (CartanDatum.IsReducedWord.wordRoot_injective C hv.1),
      finsum_eq_sum_of_fintype]
    exact sum_extremalSequence_choose C _ [] v
  rw [key w hw, key w' hw', CartanDatum.IsLongestWord.range_wordRoot C hw,
    CartanDatum.IsLongestWord.range_wordRoot C hw']

/-- The box shifts at the dual weight and at the weight agree. -/
theorem boxShift_dualWeight [Fintype I] [DecidableEq I] {w : List I} (hw : C.IsLongestWord w)
    (mu : I → ℕ) : boxShift C w (dualWeight C w mu) = boxShift C w mu := by
  have hcast : (fun j => (dualWeight C w mu j : ℤ)) =
      -C.weightWord w.reverse fun j => (mu j : ℤ) :=
    funext fun j => FoamCat.Webster.natCast_dualWeight C hw mu j
  rw [boxShift_eq_of_isLongestWord C hw (CartanDatum.IsLongestWord.reverse C hw), boxShift,
    hcast, extremalSequence_reverse, List.map_reverse, List.sum_reverse, boxShift]

end FloerLinks.Webster
