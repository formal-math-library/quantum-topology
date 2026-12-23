/-
Goldman's bracket of two words as the class of the double bracket.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.Arcs
import Canon.Lemmas.GoldmanTuraev.Gap.BasedCobracket
import Mathlib.Algebra.BigOperators.Fin

/-!
# The bracket of words

Every crossing number of two gaps is a sum over their end points.  Collected by the letters at
these end points, the gap formula for Goldman's bracket is the class of the double bracket, so it
depends on the conjugacy classes of the words alone.

## Main result

* `GoldmanTuraev.Gap.classBracket_wordClass`: the gap formula is the bracket of the classes.
-/

open FreeGroup (mk)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} {K : Type*} [Field K]

/-- A crossing number of two pieces, split over their end points. -/
theorem single_linking {α : Type*} (a b c d : ℤ) (x : α) :
    Finsupp.single x ((linking a b c d : K) / 2) =
      -(halfSign K (c - a) • Finsupp.single x 1) + halfSign K (d - a) • Finsupp.single x 1 +
        halfSign K (c - b) • Finsupp.single x 1 - halfSign K (d - b) • Finsupp.single x 1 := by
  rw [← Finsupp.smul_single_one x ((linking a b c d : K) / 2),
    show (linking a b c d : K) / 2 = -halfSign K (c - a) + halfSign K (d - a) +
      halfSign K (c - b) - halfSign K (d - b) by simp only [linking, halfSign]; push_cast; ring]
  module

theorem conjClasses_mk_of_conj {a b : FreeGroup (Fin n)} (c : FreeGroup (Fin n))
    (h : c * a * c⁻¹ = b) : ConjClasses.mk a = ConjClasses.mk b :=
  ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨c, h⟩)

theorem letterWordBracket_eq_sum (x : Letter n) (v : List (Letter n)) :
    letterWordBracket K x v = ∑ k : Fin v.length,
      push K (fun z => (z.1 * mk (v.drop (k + 1)), mk (v.take k) * z.2))
        (letterBracket K x v[k.val]) := by
  induction v with
  | nil => simp [letterWordBracket]
  | cons y v ih =>
    rw [letterWordBracket, ih, map_sum]
    refine ((Fin.sum_univ_succ _).trans (congrArg₂ (· + ·) ?_ ?_)).symm
    · congr 2
      funext z
      simp [inR, mk_nil]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [push_push]
      congr 2
      funext z
      simp only [Function.comp_apply, inL, Fin.val_succ, List.take_succ_cons, List.drop_succ_cons,
        mk_cons y (v.take k.val), mul_assoc]

theorem wordBracket_eq_sum (w v : List (Letter n)) :
    wordBracket K w v = ∑ j : Fin w.length, ∑ k : Fin v.length,
      push K (fun z => (mk (w.take j) * z.1 * mk (v.drop (k + 1)),
        mk (v.take k) * z.2 * mk (w.drop (j + 1)))) (letterBracket K w[j.val] v[k.val]) := by
  induction w with
  | nil => simp [wordBracket]
  | cons x w ih =>
    rw [wordBracket, ih, letterWordBracket_eq_sum, map_sum, map_sum]
    refine ((Fin.sum_univ_succ _).trans (congrArg₂ (· + ·) ?_ ?_)).symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [push_push]
      congr 2
      funext z
      simp [outR, mk_nil]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [push_push]
      congr 2
      funext z
      simp only [Function.comp_apply, outL, Fin.val_succ, List.take_succ_cons, List.drop_succ_cons,
        mk_cons x (w.take j.val), mul_assoc]

variable (K)

/-- **The gap formula is Goldman's bracket of the classes.** -/
theorem classBracket_wordClass (w v : List (Letter n)) :
    classBracket K (wordClass w) (wordClass v) = bracket K w v := by
  let g : ℕ → ℕ → (ConjClasses (FreeGroup (Fin n)) →₀ K) := fun p q =>
    Finsupp.single (wordClass (w.rotate p ++ v.rotate q)) 1
  have hw : ∀ p q, g (p % w.length) q = g p q := fun p q => by simp only [g, List.rotate_mod]
  have hv : ∀ p q, g p (q % v.length) = g p q := fun p q => by simp only [g, List.rotate_mod]
  have hg : ∀ p q, p ≤ w.length → q ≤ v.length → g p q = Finsupp.single
      (ConjClasses.mk (mk (w.drop p) * mk (w.take p) * (mk (v.drop q) * mk (v.take q)))) 1 :=
    fun p q hp hq => by
      simp only [g, wordClass]
      rw [← FreeGroup.mul_mk, mk_rotate w hp, mk_rotate v hq]
  calc classBracket K (wordClass w) (wordClass v)
      = ∑ j : Fin w.length, ∑ k : Fin v.length,
          (-(halfSign K (exit v[k.val] - exit w[j.val]) • g (j + 1) (k + 1)) +
            halfSign K (entry v[k.val] - exit w[j.val]) • g (j + 1) k +
            halfSign K (exit v[k.val] - entry w[j.val]) • g j (k + 1) -
            halfSign K (entry v[k.val] - entry w[j.val]) • g j k) := by
        rw [wordClass, wordClass, classBracket_mk, doubleBracket_mk, wordBracket_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hj : j.val + 1 ≤ w.length := j.isLt
        have hk : k.val + 1 ≤ v.length := k.isLt
        rw [hg _ _ hj hk, hg _ _ hj k.isLt.le, hg _ _ j.isLt.le hk, hg _ _ j.isLt.le k.isLt.le,
          push_push, letterBracket]
        simp only [map_add, map_sub, map_neg, map_smul, push_single, Function.comp_apply]
        have hc : ∀ (c a b : FreeGroup (Fin n)), c * a * c⁻¹ = b →
            Finsupp.single (ConjClasses.mk a) (1 : K) = Finsupp.single (ConjClasses.mk b) 1 :=
          fun c a b h => by rw [conjClasses_mk_of_conj c h]
        refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Neg.neg
          (congrArg _ ?_)) (congrArg _ ?_)) (congrArg _ ?_)) (congrArg _ ?_)
        · exact hc (mk (w.drop (j.val + 1))) _ _
            (by rw [mk_take_succ w j.isLt, mk_take_succ v k.isLt]; group)
        · exact hc (mk (w.drop (j.val + 1))) _ _
            (by rw [mk_take_succ w j.isLt, mk_drop_eq v k.isLt]; group)
        · exact hc (letter w[j.val] * mk (w.drop (j.val + 1))) _ _
            (by rw [mk_take_succ v k.isLt, mk_drop_eq w j.isLt]; group)
        · exact hc (letter w[j.val] * mk (w.drop (j.val + 1))) _ _
            (by rw [mk_drop_eq w j.isLt, mk_drop_eq v k.isLt]; group)
    _ = (-∑ P : Fin w.length, ∑ Q : Fin v.length,
            halfSign K (gapStart v Q - gapStart w P) • g P Q) +
          (∑ P : Fin w.length, ∑ Q : Fin v.length,
            halfSign K (gapEnd v Q - gapStart w P) • g P Q) +
          (∑ P : Fin w.length, ∑ Q : Fin v.length,
            halfSign K (gapStart v Q - gapEnd w P) • g P Q) -
          ∑ P : Fin w.length, ∑ Q : Fin v.length,
            halfSign K (gapEnd v Q - gapEnd w P) • g P Q := by
        have hA : ∑ P : Fin w.length, ∑ Q : Fin v.length,
            halfSign K (gapStart v Q - gapStart w P) • g P Q = ∑ j : Fin w.length,
              ∑ k : Fin v.length,
                halfSign K (exit v[k.val] - exit w[j.val]) • g (j + 1) (k + 1) := by
          rw [sum_gaps w (fun a p => ∑ Q : Fin v.length, halfSign K (gapStart v Q - a) • g p Q)
            fun a p => by simp only [hw]]
          exact Finset.sum_congr rfl fun j _ => sum_gaps v
            (fun c q => halfSign K (c - exit w[j.val]) • g (j + 1) q) fun c q => by simp only [hv]
        have hB : ∑ P : Fin w.length, ∑ Q : Fin v.length,
            halfSign K (gapEnd v Q - gapStart w P) • g P Q = ∑ j : Fin w.length,
              ∑ k : Fin v.length, halfSign K (entry v[k.val] - exit w[j.val]) • g (j + 1) k :=
          sum_gaps w (fun a p => ∑ Q : Fin v.length, halfSign K (gapEnd v Q - a) • g p Q)
            fun a p => by simp only [hw]
        have hC : ∑ P : Fin w.length, ∑ Q : Fin v.length,
            halfSign K (gapStart v Q - gapEnd w P) • g P Q = ∑ j : Fin w.length,
              ∑ k : Fin v.length, halfSign K (exit v[k.val] - entry w[j.val]) • g j (k + 1) :=
          Finset.sum_congr rfl fun j _ => sum_gaps v
            (fun c q => halfSign K (c - entry w[j.val]) • g j q) fun c q => by simp only [hv]
        rw [hA, hB, hC]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        rfl
    _ = bracket K w v := by
        rw [bracket]
        simp only [single_linking, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
        rfl

end GoldmanTuraev.Gap

end
