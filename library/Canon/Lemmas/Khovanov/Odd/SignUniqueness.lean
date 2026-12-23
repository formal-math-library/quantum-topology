/-
Signs of an odd cube are determined off the ladybug configurations.
-/
import Canon.Lemmas.Khovanov.Odd.CircleComparison
import Canon.Lemmas.Khovanov.Odd.CircleCube
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Products of odd signs

Around a square that is not a ladybug configuration one of the two composites takes the image of
`1` to a sign times such an image, so it is not zero over `ℤ`, and signs that make the square
anticommute have a determined product.

* `KhovanovOdd.IsOddSign.faceProduct_eq`: the products agree off ladybugs.
-/

namespace KhovanovOdd

open ExteriorAlgebra Diagram Function KhovanovB

variable {ι' X : Type*} [Fintype X] [DecidableEq X] [DecidableEq ι'] {Circ : (ι' → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] {circ : ∀ s, X → Circ s} {p q : ι' → X}
  {r : ∀ s, Circ s → X} {ε ε' : (ι' → Bool) → ι' → ℤˣ} {v : ι' → Bool} {a b : ι'}

/-- A composite that does not split and then merge takes the image of `1` to a sign times the
image of `1` at one of the states. -/
theorem exists_pointEdge_pointEdge_eq (hP : IsPointCube circ p q)
    (hr : ∀ s x, circ s (r s x) = x) (hab : a ≠ b) (ha : v a = false) (hb : v b = false)
    (h : circ v (p a) ≠ circ v (q a) ∨
      circ (update v a true) (p b) = circ (update v a true) (q b)) :
    ∃ (t : ι' → Bool) (c : ℤˣ), pointEdge ℤ circ p q (update v a true) b
        (pointEdge ℤ circ p q v a (pointCollapse ℤ (r v) (circ v) 1)) =
      (c : ℤ) • pointCollapse ℤ (r t) (circ t) 1 := by
  have hb' : update v a true b = false := by rw [update_of_ne hab.symm, hb]
  by_cases hA : circ v (p a) = circ v (q a)
  · refine ⟨v, 1, ?_⟩
    rw [pointEdge_of_eq hA, pointEdge_of_eq (h.resolve_left fun n => n hA), Units.val_one,
      one_smul]
  · obtain ⟨c, hc, -⟩ := exists_merge_unit (R := ℤ) ((hP v a ha).merge hA) (hr v)
      (hr (update v a true))
    rw [pointEdge_of_ne hA, hc, map_smul]
    by_cases hB : circ (update v a true) (p b) = circ (update v a true) (q b)
    · exact ⟨update v a true, c, by rw [pointEdge_of_eq hB]⟩
    · obtain ⟨c', hc', -⟩ := exists_merge_unit (R := ℤ) ((hP _ b hb').merge hB)
        (hr (update v a true)) (hr (update (update v a true) b true))
      exact ⟨update (update v a true) b true, c * c', by
        rw [pointEdge_of_ne hB, hc', smul_smul, Units.val_mul]⟩

/-- **Odd signs over `ℤ` have one product off ladybugs.** -/
theorem IsOddSign.faceProduct_eq (hP : IsPointCube circ p q)
    (hsurj : ∀ s, Surjective (circ s)) (h : IsOddSign ℤ circ p q ε)
    (h' : IsOddSign ℤ circ p q ε') (hab : a ≠ b) (ha : v a = false) (hb : v b = false)
    (hl : (circ v (p a) ≠ circ v (q a) ∨
        circ (update v a true) (p b) = circ (update v a true) (q b)) ∨
      (circ v (p b) ≠ circ v (q b) ∨
        circ (update v b true) (p a) = circ (update v b true) (q a))) :
    ε v a * ε (update v a true) b * (ε v b * ε (update v b true) a) =
      ε' v a * ε' (update v a true) b * (ε' v b * ε' (update v b true) a) := by
  choose r hr using fun s => hsurj s
  set w := pointCollapse ℤ (r v) (circ v) 1
  have hw : w ∈ pointSpace ℤ (circ v) := (map_pointCollapse_top (hr v)).le ⟨1, trivial, rfl⟩
  have rel := h v a b hab ha hb w hw
  have rel' := h' v a b hab ha hb w hw
  have key : ∀ x y x' y' : ℤˣ, (x : ℤ) * y' = x' * y → x * y = x' * y' := by decide
  set x := ε v a * ε (update v a true) b
  set y := ε v b * ε (update v b true) a
  set x' := ε' v a * ε' (update v a true) b
  set y' := ε' v b * ε' (update v b true) a
  set A := pointEdge ℤ circ p q (update v a true) b (pointEdge ℤ circ p q v a w)
  set B := pointEdge ℤ circ p q (update v b true) a (pointEdge ℤ circ p q v b w)
  have hA : ((x : ℤ) * y' - x' * y) • A = 0 := by
    linear_combination (norm := module) (y' : ℤ) • rel - (y : ℤ) • rel'
  have hB : ((x : ℤ) * y' - x' * y) • B = 0 := by
    linear_combination (norm := module) (x : ℤ) • rel' - (x' : ℤ) • rel
  apply key
  have cancel : ∀ (z : ℤ) (t : ι' → Bool) (c : ℤˣ),
      z • (c : ℤ) • pointCollapse ℤ (r t) (circ t) 1 = 0 → z = 0 := fun z t c hz => by
    rw [smul_smul] at hz
    exact (mul_eq_zero.1 (smul_pointCollapse_one_inj (hr t) (hz.trans (zero_smul ℤ _).symm)))
      |>.resolve_right c.ne_zero
  rcases hl with hl | hl
  · obtain ⟨t, c, hc⟩ := exists_pointEdge_pointEdge_eq hP hr hab ha hb hl
    rw [show A = _ from hc] at hA
    exact sub_eq_zero.1 (cancel _ t c hA)
  · obtain ⟨t, c, hc⟩ := exists_pointEdge_pointEdge_eq hP hr hab.symm hb ha hl
    rw [show B = _ from hc] at hB
    exact sub_eq_zero.1 (cancel _ t c hB)

end KhovanovOdd
