/-
The necklace bracket of two classes as the derivation of a gradient.
-/
import Canon.Lemmas.GoldmanTuraev.CyclicWords
import Canon.Lemmas.GoldmanTuraev.Algebra.Gradient
import Canon.Lemmas.GoldmanTuraev.Centre.Center

/-!
# The necklace bracket of classes of series

For series `a` and `b` the necklace bracket of `|a|` and `|b|` is minus the class of what the
derivation of the cyclic gradient of `|a|` does to `b`, and this gradient is the gradient with the extra
letter, forgetting it.

## Main results

* `GoldmanTuraev.cyclicGradient_cyclicClass`: the two gradients.
* `GoldmanTuraev.necklaceBracket_cyclicClass`: the bracket of two classes.
-/

open Finset

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- Exchanging two words changes the sign of their bracket: the two terms trade places. -/
theorem wordBracket_neg_swap (z w : List (Fin n)) (c : Cycle (Fin n)) :
    wordBracket (K := K) z w c = -wordBracket w z c := by
  simp only [wordBracket, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  match z.rotate i, w.rotate k with
  | [], [] => simp
  | [], _ :: _ => simp
  | _ :: _, [] => simp
  | x :: A, y :: B =>
    dsimp only
    rcases eq_or_ne x y with rfl | h
    · rw [if_pos rfl, if_pos rfl, neg_sub,
        show (↑(A ++ x :: B) : Cycle (Fin n)) = ↑(x :: (B ++ A)) from
          Cycle.coe_eq_coe.2 (List.isRotated_append (l := A) (l' := x :: B)),
        show (↑(x :: (A ++ B)) : Cycle (Fin n)) = ↑(B ++ x :: A) from
          Cycle.coe_eq_coe.2 (List.isRotated_append (l := x :: A) (l' := B))]
    · rw [if_neg h, if_neg h.symm, neg_zero]

/-- The bracket of a second series with a first is minus that of the first with the second. -/
theorem necklaceBracket_neg_swap (a b : CyclicSeries K (Fin n)) (c : Cycle (Fin n)) :
    necklaceBracket a b c = -necklaceBracket b a c := by
  simp only [necklaceBracket, extendBracket, ← sum_neg_distrib]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [show c.length + 2 - 1 - p = c.length + 1 - p by omega,
    show c.length + 1 - (c.length + 1 - p) = p by omega, sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [wordBracket_neg_swap]
  ring

/-- The cyclic gradient of a class is the gradient with the extra letter, forgetting it. -/
theorem cyclicGradient_cyclicClass (a : Ass K (Fin n)) (k : Fin n) :
    cyclicGradient (Ass.cyclicClass a) k = forgetExtra (extraGradient k a) := by
  refine Ass.ext fun B => ?_
  rw [coeff_cyclicGradient, Ass.rotationCount_mul_cyclicClass, coeff_forgetExtra_extraGradient,
    List.length_cons, sum_range_succ', sum_range_succ _ B.length, List.drop_length,
    List.take_length, List.rotate_zero, List.nil_append]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [List.rotate_cons_succ, List.rotate_eq_drop_append_take (by simp at hi ⊢; omega),
    List.drop_append_of_le_length (by simp at hi; omega),
    List.take_append_of_le_length (by simp at hi; omega)]
  simp [List.append_assoc]

/-- The class of the value of a derivation on a word does not change when the word is turned. -/
theorem cyclicClass_tupleDer_word_rotate (u : Fin n → Ass K (Fin n)) (w : List (Fin n)) (i : ℕ) :
    Ass.cyclicClass (tupleDer u (word (w.rotate i))) = Ass.cyclicClass (tupleDer u (word w)) := by
  have h : ∀ f g : Ass K (Fin n), Ass.cyclicClass (tupleDer u (f * g)) =
      Ass.cyclicClass (tupleDer u (g * f)) := fun f g => by
    rw [tupleDer_mul, tupleDer_mul, map_add, map_add, Ass.cyclicClass_mul_comm f,
      Ass.cyclicClass_mul_comm (tupleDer u f), add_comm]
  rw [← List.rotate_mod]
  rcases eq_or_ne w [] with rfl | hw
  · simp
  have hi : i % w.length ≤ w.length := (Nat.mod_lt _ (List.length_pos_iff.2 hw)).le
  rw [List.rotate_eq_drop_append_take hi, word, List.map_append, List.prod_append, h,
    ← List.prod_append, ← List.map_append, List.take_append_drop]

/-- The class of the value of a derivation, from the class of the series. -/
theorem cyclicClass_tupleDer_eq_sum (u : Fin n → Ass K (Fin n)) (b : Ass K (Fin n))
    (c : Cycle (Fin n)) :
    Ass.cyclicClass (tupleDer u b) c = ∑ p ∈ range (c.length + 2), ∑ v ∈ cyclicWords n p,
      Ass.cyclicClass b v * Ass.cyclicClass (tupleDer u (word (cycleWord v))) c := by
  have hlen : ∀ {d : ℕ} {g : Ass K (Fin n)} {e : Cycle (Fin n)},
      g ∈ degreeGE (gradedPart K (Fin n)) d → e.length < d → Ass.cyclicClass g e = 0 :=
    fun hg he => by
      rw [Ass.cyclicClass_apply]
      refine sum_eq_zero fun w hw => Ass.mem_degreeGE_iff_coeff.1 hg w ?_
      rw [← Cycle.length_coe, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)]
      exact he
  refine (apply_eq_of_words (φ := LinearMap.proj c ∘ₗ Ass.cyclicClass ∘ₗ tupleDer u)
    (ψ := ∑ p ∈ range (c.length + 2), ∑ v ∈ cyclicWords n p,
      Ass.cyclicClass (tupleDer u (word (cycleWord v))) c • (LinearMap.proj v ∘ₗ Ass.cyclicClass))
    (c.length + 2) (fun g hg => ?_) (fun g hg => ?_) (fun w => ?_) b).trans ?_
  · exact hlen (tupleDer_mem_degreeGE u hg) (by omega)
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    refine sum_eq_zero fun p hp => sum_eq_zero fun v hv => ?_
    rw [hlen hg (by rw [mem_cyclicWords.1 hv]; simpa using hp), smul_zero]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    by_cases hw : w.length < c.length + 2
    · rw [sum_eq_single w.length, sum_eq_single (↑w : Cycle (Fin n))]
      · obtain ⟨i, hi⟩ := exists_cycleWord_eq_rotate w
        rw [hi, cyclicClass_tupleDer_word_rotate]
        simp [word, Ass.cyclicClass_prod_gen]
      · intro v _ hv
        simp [word, Ass.cyclicClass_prod_gen, Ne.symm hv]
      · intro h
        exact absurd (mem_cyclicWords.2 (Cycle.length_coe w)) h
      · intro p _ hp
        refine sum_eq_zero fun v hv => ?_
        have : (↑w : Cycle (Fin n)) ≠ v := fun e => hp (by
          rw [← mem_cyclicWords.1 hv, ← e, Cycle.length_coe])
        simp [word, Ass.cyclicClass_prod_gen, this]
      · intro h
        exact absurd (mem_range.2 hw) h
    · have hmem : (word w : Ass K (Fin n)) ∈ degreeGE (gradedPart K (Fin n)) (c.length + 2) :=
        Ass.mem_degreeGE_iff_coeff.2 fun v hv => by
          rw [word, Ass.coeff_prod_map_gen, if_neg]
          rintro rfl
          omega
      rw [hlen (tupleDer_mem_degreeGE u hmem) (by omega)]
      refine (sum_eq_zero fun p hp => sum_eq_zero fun v hv => ?_).symm
      rw [hlen hmem (by rw [mem_cyclicWords.1 hv]; simpa using hp), smul_zero]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul]
    exact sum_congr rfl fun p _ => sum_congr rfl fun v _ => mul_comm _ _

/-- **The necklace bracket of two classes** is minus the class of the derivation of the cyclic
gradient of the first on the second. -/
theorem necklaceBracket_cyclicClass (a b : Ass K (Fin n)) :
    necklaceBracket (Ass.cyclicClass a) (Ass.cyclicClass b) =
      -Ass.cyclicClass (tupleDer (cyclicGradient (Ass.cyclicClass a)) b) := by
  ext c
  rw [necklaceBracket_neg_swap, Pi.neg_apply,
    necklaceBracket_eq_sum, cyclicClass_tupleDer_eq_sum]
  refine congrArg Neg.neg (sum_congr rfl fun p _ => sum_congr rfl fun v _ => ?_)
  conv_lhs => rw [← coe_cycleWord v, necklaceBracket_single_left]
  rw [coe_cycleWord]

end GoldmanTuraev

end
