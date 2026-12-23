import Canon.Lemmas.Links3.Proofs.YangBaxter.CloseStrands
import Canon.Lemmas.LinkPoly.MortonCromwell.Colour
import Canon.Published3.Braid.ShiftWord

/-!
# State sums of braid words sorted by colours

The proof that sorts the state sum of a braid word by colours reads a word on one strand more and
closes the last of three strands.  Both are cases of official operations.

## Main results

* `Published3.Links.shiftWord_zero_eq_addStrand`: a word read on one strand more.
* `Published3.Links.closeStrands_closeThird`: the last of three strands closed with weights.
-/

open LinkPoly.MortonCromwell Matrix

namespace Published3.Links

/-- **One strand more.** A word on the first `m` of `m + 1` strands is the word with no strand added
in front and one at the end. -/
theorem shiftWord_zero_eq_addStrand {m : ℕ} (w : Braid.Word m) :
    shiftWord 0 (by omega : 0 + m ≤ m + 1) w = addStrand w := by
  refine List.map_congr_left fun x _ => Prod.ext (Fin.ext ?_) rfl
  exact Nat.zero_add _

/-- **The last of three strands closed.** The operator on two strands that is left when the last of
three strands is closed with the weights `μ` is the one for the diagonal endomorphism with the
entries `μ`; its entries are indexed by pairs instead of families of two labels. -/
theorem closeStrands_closeThird {K : Type*} [CommRing K] {N : ℕ} (μ : Fin N → K)
    (M : Matrix (Fin 3 → Fin N) (Fin 3 → Fin N) K) (b a : Fin N × Fin N) :
    closeThird μ M b a =
      YangBaxter.closeStrands (n := 2) (k := 1) (fun _ => diagonal μ) M ![b.1, b.2]
        ![a.1, a.2] := by
  rw [closeStrands_diagonal, ← (Equiv.funUnique (Fin 1) (Fin N)).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h (c : Fin N × Fin N) :
      (Fin.append ![c.1, c.2] ((Equiv.funUnique (Fin 1) (Fin N)).symm x) : Fin 3 → Fin N) =
        ![c.1, c.2, x] := by
    funext j
    fin_cases j <;> rfl
  rw [h, h]
  simp

end Published3.Links
