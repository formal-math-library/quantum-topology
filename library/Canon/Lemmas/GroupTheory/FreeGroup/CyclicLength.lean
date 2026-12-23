import Canon.Lemmas.GroupTheory.FreeGroup.CatMapAutomorphism
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Conj

/-!
# The cyclic length of an element of a free group

The cyclic length of an element is the length of a cyclically reduced word of its conjugacy
class. It is at most the length of any word for any conjugate, and at least the absolute value
of every exponent sum.

## Main definitions

* `FreeGroup.cyclicWord`: a cyclically reduced word of a conjugate of an element.
* `FreeGroup.cyclicLength`: its length.

## Main results

* `FreeGroup.cyclicLength_eq_of_isConj`
* `FreeGroup.cyclicLength_le`
-/

namespace FreeGroup

variable {α : Type*} [DecidableEq α] {g h : FreeGroup α} {L : List (α × Bool)}

/-- A cyclically reduced word of the conjugacy class of `g`. -/
def cyclicWord (g : FreeGroup α) : List (α × Bool) := reduceCyclically g.toWord

/-- The length of a cyclically reduced word of the conjugacy class of `g`. -/
def cyclicLength (g : FreeGroup α) : ℕ := (cyclicWord g).length

/-- The cyclic word of an element is cyclically reduced. -/
theorem isCyclicallyReduced_cyclicWord (g : FreeGroup α) : IsCyclicallyReduced (cyclicWord g) :=
  reduceCyclically.isCyclicallyReduced isReduced_toWord

/-- The cyclic word represents a conjugate of the element. -/
theorem isConj_mk_cyclicWord (g : FreeGroup α) : IsConj (mk (cyclicWord g)) g := by
  refine isConj_iff.2 ⟨mk (reduceCyclically.conjugator g.toWord), ?_⟩
  rw [inv_mk, mul_mk, mul_mk, cyclicWord, reduceCyclically.conj_conjugator_reduceCyclically,
    mk_toWord]

/-- The length of any cyclically reduced word for a conjugate is the cyclic length. -/
theorem cyclicLength_eq_length (hL : IsCyclicallyReduced L) (h : IsConj (mk L) g) :
    cyclicLength g = L.length :=
  length_eq_of_isConj (isCyclicallyReduced_cyclicWord g) hL
    ((isConj_mk_cyclicWord g).trans h.symm)

/-- Conjugate elements have equal cyclic length. -/
theorem cyclicLength_eq_of_isConj (h' : IsConj g h) : cyclicLength g = cyclicLength h :=
  cyclicLength_eq_length (isCyclicallyReduced_cyclicWord h)
    ((isConj_mk_cyclicWord h).trans h'.symm)

/-- Conjugation keeps the cyclic length. -/
@[simp] theorem cyclicLength_conj (c g : FreeGroup α) :
    cyclicLength (c * g * c⁻¹) = cyclicLength g :=
  (cyclicLength_eq_of_isConj (isConj_iff.2 ⟨c, rfl⟩)).symm

/-- Cyclic reduction does not lengthen a word. -/
theorem length_reduceCyclically_le (L : List (α × Bool)) :
    (reduceCyclically L).length ≤ L.length := by
  have h := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically L)
  simp only [List.length_append] at h
  omega

/-- The cyclic length is at most the length of the reduced word. -/
theorem cyclicLength_le_norm (g : FreeGroup α) : cyclicLength g ≤ norm g :=
  length_reduceCyclically_le _

/-- The cyclic length is at most the length of any word for a conjugate. -/
theorem cyclicLength_le (h : IsConj (mk L) g) : cyclicLength g ≤ L.length :=
  (cyclicLength_eq_of_isConj h).symm.le.trans ((cyclicLength_le_norm _).trans norm_mk_le)

/-- Only the identity has cyclic length zero. -/
@[simp] theorem cyclicLength_eq_zero : cyclicLength g = 0 ↔ g = 1 := by
  constructor
  · intro h
    have h' := isConj_mk_cyclicWord g
    rw [List.length_eq_zero_iff.1 h, ← one_eq_mk] at h'
    exact isConj_one_right.1 h'
  · rintro rfl
    exact Nat.le_zero.1 ((cyclicLength_le_norm _).trans norm_one.le)

/-- The cyclic length is at least every exponent sum. -/
theorem natAbs_le_cyclicLength (f : FreeGroup α →* Multiplicative ℤ)
    (hf : ∀ x, (f (of x)).toAdd.natAbs ≤ 1) (g : FreeGroup α) :
    (f g).toAdd.natAbs ≤ cyclicLength g := by
  have key : ∀ L : List (α × Bool), (f (mk L)).toAdd.natAbs ≤ L.length := by
    intro L
    induction L with
    | nil => simp [← one_eq_mk]
    | cons l L ih =>
      rw [show l :: L = [l] ++ L from rfl, ← mul_mk, _root_.map_mul, toAdd_mul]
      refine (Int.natAbs_add_le _ _).trans ?_
      have hl : (f (mk [l])).toAdd.natAbs ≤ 1 := by
        rcases l with ⟨x, b | b⟩
        · rw [show mk [(x, false)] = (of x)⁻¹ from rfl, _root_.map_inv, toAdd_inv, Int.natAbs_neg]
          exact hf x
        · exact hf x
      simp only [List.length_append, List.length_singleton]
      omega
  obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_mk_cyclicWord g)
  calc (f g).toAdd.natAbs = (f (mk (cyclicWord g))).toAdd.natAbs := by
        conv_lhs => rw [← hc]
        rw [_root_.map_mul f, _root_.map_mul f, _root_.map_inv f, mul_inv_cancel_comm]
    _ ≤ cyclicLength g := key _

end FreeGroup
