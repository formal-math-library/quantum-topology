import Canon.Lemmas.Links.QuantumGroup.PBWMonomial
import Canon.Lemmas.QuantumGroup.SmallFrobenius.PBWVector

/-!
# The PBW monomials of a longest word

The PBW monomials of Lusztig's algebra `f` are defined twice.
`QuantumGroup.LusztigAlgebraB.pbwMonomial` follows Lusztig: for a longest word `(i_1, …, i_N)` its
image in the quantized enveloping algebra is the product, in the order of the word, of the divided
powers of the root vectors of the operators `T'_{i,-1}`.  `Published.QuantumGroup.pbwMonomial` takes
the inverse operators and the reverse order.  The first monomials for a longest word are the second
ones for the word `(i_N*, …, i_1*)`, where `*` is the opposition involution.

## Main results

* `Published.Links.PBWMonomial.rootVectorProd_eq`: the products in the quantized enveloping algebra.
* `Published.Links.PBWMonomial.pbwMonomial`: the monomials of `f`.
-/

namespace Published.Links.PBWMonomial

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {w : List I} (hw : C.IsLongestWord w)

/-- The opposition involution `*`: the longest element of the Weyl group sends the simple root `α_i`
to `-α_(i*)`. -/
noncomputable def opposition : I → I :=
  (CartanDatum.IsLongestWord.exists_opposition C hw).choose

theorem wordProd_single (i : I) :
    C.wordProd w (Finsupp.single i 1) = -Finsupp.single (opposition hw i) 1 :=
  (CartanDatum.IsLongestWord.exists_opposition C hw).choose_spec i

/-- The word `(i_N*, …, i_1*)` of a longest word `(i_1, …, i_N)`. -/
noncomputable abbrev oppositeWord : List I :=
  (w.map (opposition hw)).reverse

/-- The word `(i_N*, …, i_1*)` is a longest word. -/
theorem isLongestWord_oppositeWord : C.IsLongestWord (oppositeWord hw) :=
  CartanDatum.IsLongestWord.reverse C (CartanDatum.IsLongestWord.map (wordProd_single hw) hw)

/-- Exponents `(c_1, …, c_N)` for a longest word as exponents `(c_N, …, c_1)` for the word
`(i_N*, …, i_1*)`. -/
noncomputable def oppositeExponents : (Fin w.length → ℕ) ≃ (Fin (oppositeWord hw).length → ℕ) :=
  ((finCongr (by simp)).trans Fin.revPerm).arrowCongr (Equiv.refl ℕ)

variable [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)

include hC

/-- The products of divided powers of root vectors, for a word `u` and the word read backwards with
the opposition involution applied to its letters. -/
theorem rootVectorProd_eq_of_eq {u : List I} (hu : C.IsLongestWord u) {σ : I → I}
    (hσ : ∀ i, C.wordProd u (Finsupp.single i 1) = -Finsupp.single (σ i) 1)
    (h : (u.map σ).reverse = w) (c : Fin w.length → ℕ) (n : Fin u.length → ℕ)
    (hcn : ∀ (s : Fin w.length) (r : Fin u.length), (s : ℕ) + r + 1 = u.length → c s = n r) :
    LusztigAlgebraB.rootVectorProd C w c =
      Uq.posDividedMonomial (RatFunc ℚ) LusztigFree.vParameter C u n := by
  subst h
  exact Uq.prod_dividedPower_rootVectorInv_reverse_map hC hu hσ c n hcn

/-- **Products of divided powers of root vectors.**  For a longest word `w` and all exponents `c`,
the product of Lusztig is the monomial `E^(c')` of the opposite word with the opposite exponents. -/
theorem rootVectorProd_eq (c : Fin w.length → ℕ) :
    LusztigAlgebraB.rootVectorProd C w c = Uq.posDividedMonomial (RatFunc ℚ) LusztigFree.vParameter
      C (oppositeWord hw) (oppositeExponents hw c) := by
  refine rootVectorProd_eq_of_eq hC (isLongestWord_oppositeWord hw)
    (CartanDatum.IsLongestWord.wordProd_reverse_map (wordProd_single hw) hw)
    (CartanDatum.IsLongestWord.reverse_map_reverse_map (wordProd_single hw) hw) c _ fun s r h => ?_
  refine congrArg c (Fin.ext ?_)
  simp at h ⊢
  omega

/-- **The PBW monomials.**  `QuantumGroup.LusztigAlgebraB.pbwMonomial` for a longest word `w` and
exponents `c` is `Published.QuantumGroup.pbwMonomial` for the opposite word and the opposite
exponents. -/
theorem pbwMonomial (c : Fin w.length → ℕ) : LusztigAlgebraB.pbwMonomial hC hw c =
    Published.QuantumGroup.pbwMonomial hC (isLongestWord_oppositeWord hw).1
      (oppositeExponents hw c) :=
  (Published.QuantumGroup.eq_pbwMonomial_iff hC _ _ _).2
    ((LusztigAlgebraB.toUq_pbwMonomial hC hw c).trans (rootVectorProd_eq hw hC c))

end Published.Links.PBWMonomial
