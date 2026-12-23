import Canon.KLR.CupCap
import Canon.Lemmas.Crystal.ExtremalWord
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.RootSystem.LongestWordWeights
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The data of a cap do not depend on the word of the longest element

For a reduced word `w` of the longest element of the Weyl group the dual weight read off `w` is
`-w₀ λ`, and the black labels `i^λ` of the cap are the multiset with `λ - w₀ λ = ∑ g_i α_i`.
So both are the same for all such words.

## Main results

* `FoamCat.Webster.natCast_dualWeight`: the dual weight is minus the image of the weight.
* `FoamCat.Webster.dualWeight_eq_of_isLongestWord`, `FoamCat.Webster.content_eq_of_isLongestWord`:
  independence of the word.
* `FoamCat.Webster.twoRhoCheck_eq_card_content`, `FoamCat.Webster.twoRho_eq_sum_content`: the
  shifts depend on the labels alone.
-/

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [Fintype I] [DecidableEq I] in
/-- Reflecting along a word, first letter first, is the action of the reversed word. -/
theorem foldl_simpleReflection_eq_weightWord (w : List I) (x : I → ℤ) :
    w.foldl (fun μ i => C.simpleReflection i μ) x = C.weightWord w.reverse x :=
  List.foldr_reverse.symm

/-- All reduced words of the longest element act alike on the weights. -/
theorem weightWord_eq_of_isLongestWord {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') (x : I → ℤ) : C.weightWord w x = C.weightWord w' x := by
  have hx : C.index • x =
      C.toWeight ⇑(Finsupp.equivFunOnFinite.symm (C.cartan.adjugate *ᵥ x)) := by
    rw [CartanDatum.toWeight_eq_mulVec]
    show _ = C.cartan *ᵥ (C.cartan.adjugate *ᵥ x)
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hsmul : ∀ u : List I, C.weightWord u (C.index • x) = C.index • C.weightWord u x :=
    fun u => map_zsmul (AddMonoidHom.mk' (C.weightWord u) (C.weightWord_add u)) _ _
  refine smul_right_injective (I → ℤ)
    (C.index_pos (CartanDatum.IsLongestWord.isFiniteType C hw)).ne' ?_
  show C.index • _ = C.index • _
  rw [← hsmul, ← hsmul, hx, ← C.toWeight_wordProd, ← C.toWeight_wordProd,
    CartanDatum.IsLongestWord.wordProd_eq C hw hw']

/-- The dual weight along a reduced word of the longest element is minus the image of the
weight: nothing is cut off at zero. -/
theorem natCast_dualWeight {w : List I} (hw : C.IsLongestWord w) (lam : I → ℕ) (j : I) :
    (dualWeight C w lam j : ℤ) = -C.weightWord w.reverse (fun i => (lam i : ℤ)) j := by
  have h : C.weightWord w.reverse (fun i => (lam i : ℤ)) j ≤ 0 := by
    have := (IntegrableModule.RootForm.extremalVector_of_isLongestWord C lam
      (CartanDatum.IsLongestWord.isFiniteType C hw) (CartanDatum.IsLongestWord.reverse C hw) j).2.2
    rwa [IntegrableModule.RootForm.extremalWeight_eq_foldr] at this
  rw [dualWeight, foldl_simpleReflection_eq_weightWord, Int.toNat_of_nonneg (by omega)]

/-- The dual weight does not depend on the word of the longest element. -/
theorem dualWeight_eq_of_isLongestWord {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') (lam : I → ℕ) : dualWeight C w lam = dualWeight C w' lam := by
  funext j
  have := natCast_dualWeight C hw lam j
  rw [weightWord_eq_of_isLongestWord C (CartanDatum.IsLongestWord.reverse C hw)
    (CartanDatum.IsLongestWord.reverse C hw'), ← natCast_dualWeight C hw' lam j] at this
  exact_mod_cast this

omit [Fintype I] [DecidableEq I] in
/-- The labels of the cap are those of the whole extremal sequence. -/
theorem content_eq_divContent (w : List I) (lam : I → ℕ) :
    content C w lam = KLRAlgebra.divContent (extremalSequence C w fun j => (lam j : ℤ)) := by
  have h0 : (redPlaces C w lam 0 : ℕ) = 0 := rfl
  have h1 : (redPlaces C w lam 1 : ℕ) = (extremalSequence C w fun j => (lam j : ℤ)).length := rfl
  simp [content, Fin.sum_univ_three, StendhalAlgebra.dividedIdem.block, h0, h1,
    KLRAlgebra.divContent]

/-- The labels of a sequence as coefficients of simple roots. -/
theorem toWeight_count_divContent (L : List (I × ℕ)) :
    C.toWeight (fun i => ((KLRAlgebra.divContent L).count i : ℤ)) =
      (L.map fun p => (p.2 : ℤ) • C.simpleRoot p.1).sum := by
  induction L with
  | nil => simp [KLRAlgebra.divContent, CartanDatum.toWeight]
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [CartanDatum.toWeight, KLRAlgebra.divContent, Multiset.count_add,
      Multiset.count_nsmul, Multiset.count_singleton, Nat.cast_add, add_smul,
      Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single p.1] <;> simp +contextual

/-- Along a reduced word at a dominant weight the values of the extremal sequence take the weight
to its image. -/
theorem sum_extremalSequence (hC : C.IsFiniteType) (lam : I → ℕ) :
    ∀ u v : List I, C.IsReducedWord (u ++ v) →
      ((extremalSequence C v (C.weightWord u.reverse fun i => (lam i : ℤ))).map
          fun p => (p.2 : ℤ) • C.simpleRoot p.1).sum =
        (C.weightWord u.reverse fun i => (lam i : ℤ)) -
          C.weightWord (u ++ v).reverse fun i => (lam i : ℤ)
  | u, [], _ => by simp [extremalSequence]
  | u, i :: v, h => by
    have h' : C.IsReducedWord ((u ++ [i]) ++ v) := by simpa using h
    have hr := CartanDatum.IsReducedWord.reverse C (CartanDatum.IsReducedWord.of_append_left C h')
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
    have hpos : 0 ≤ C.weightWord u.reverse (fun i => (lam i : ℤ)) i := by
      have := (IntegrableModule.RootForm.extremalVector_cons C lam hC hr).2.1
      rwa [IntegrableModule.RootForm.extremalWeight_eq_foldr] at this
    have ih := sum_extremalSequence hC lam (u ++ [i]) v h'
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      CartanDatum.weightWord_cons] at ih
    rw [extremalSequence, List.map_cons, List.sum_cons, ih, Int.toNat_of_nonneg hpos,
      List.append_assoc, List.singleton_append, CartanDatum.simpleReflection]
    abel

/-- The labels of the cap do not depend on the word of the longest element. -/
theorem content_eq_of_isLongestWord {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') (lam : I → ℕ) : content C w lam = content C w' lam := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  have e : ∀ v : List I, C.IsLongestWord v →
      C.toWeight (fun i => ((content C v lam).count i : ℤ)) =
        (fun i => (lam i : ℤ)) - C.weightWord v.reverse fun i => (lam i : ℤ) := fun v hv => by
    rw [content_eq_divContent, toWeight_count_divContent]
    exact sum_extremalSequence C hC lam [] v hv.1
  have h := hC.toWeight_injective ((e w hw).trans (((congrArg _ (weightWord_eq_of_isLongestWord C
    (CartanDatum.IsLongestWord.reverse C hw) (CartanDatum.IsLongestWord.reverse C hw') _)).trans
      (e w' hw').symm)))
  exact Multiset.ext.2 fun i => by exact_mod_cast congrFun h i

omit [Fintype I] [DecidableEq I] in
/-- The number of black strands of a cap is `2ρ^∨(λ)`. -/
theorem twoRhoCheck_eq_card_content (w : List I) (lam : I → ℕ) :
    twoRhoCheck C w lam = Multiset.card (content C w lam) := by
  rw [content_eq_divContent, twoRhoCheck]
  generalize extremalSequence C w (fun j => (lam j : ℤ)) = L
  induction L with
  | nil => simp [KLRAlgebra.divContent]
  | cons p L ih => simp [KLRAlgebra.divContent, ih]

omit [Fintype I] [DecidableEq I] in
/-- The number `2⟨λ, ρ⟩` is the sum of the `d_i` over the black strands of a cap. -/
theorem twoRho_eq_sum_content (w : List I) (lam : I → ℕ) :
    KLR.CupCap.twoRho C w lam = ((content C w lam).map C.d).sum := by
  rw [content_eq_divContent, KLR.CupCap.twoRho]
  generalize extremalSequence C w (fun j => (lam j : ℤ)) = L
  induction L with
  | nil => simp [KLRAlgebra.divContent]
  | cons p L ih =>
    simp only [KLRAlgebra.divContent, List.map_cons, List.sum_cons, Multiset.map_add,
      Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
      Multiset.sum_singleton, smul_eq_mul, ← ih]
    rw [mul_comm]

end FoamCat.Webster
