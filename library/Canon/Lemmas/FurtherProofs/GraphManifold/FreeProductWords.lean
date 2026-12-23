/-
Words in a free product that begin and end in the same factor.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.GroupTheory.CoprodI

/-!
# Conjugates of powers in free products

Let `a` and `b` be non-trivial elements of two factors of a free product.  The powers of `a b` are
no reduced words that begin and end in the same factor.  Some of their conjugates are, if the square
of `b` is not `1`; so these conjugates are no powers of `a b`.

## Main results

* `GraphManifold.not_hasEqualEnds_zpow`, `GraphManifold.hasEqualEnds_conj`
-/

open Monoid CoprodI

namespace FurtherProofs.GraphManifold

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {i j : ι}

/-- The element is a reduced word that begins and ends in the same factor. -/
def HasEqualEnds (x : CoprodI G) : Prop :=
  ∃ (k : ι) (w : NeWord G k k), w.prod = x

/-- Powers of a product of elements of two factors are no words that begin and end in the same
factor. -/
theorem not_hasEqualEnds_zpow (hij : i ≠ j) {a : G i} {b : G j} (ha : a ≠ 1) (hb : b ≠ 1) (n : ℤ) :
    ¬ HasEqualEnds ((of a * of b : CoprodI G) ^ n) := by
  classical
  rintro ⟨k, w, hw⟩
  have key (n : ℕ) (w : NeWord G k k) (h : w.prod = (of a * of b) ^ n) : False := by
    obtain _ | n := n
    · have : w.toWord = .empty := Word.equiv.symm.injective h
      exact w.toList_ne_nil (congrArg Word.toList this)
    obtain ⟨w', hw'⟩ : ∃ w' : NeWord G i j, w'.prod = (of a * of b) ^ (n + 1) := by
      clear h
      induction n with
      | zero => exact ⟨.append (.singleton a ha) hij (.singleton b hb), by simp⟩
      | succ n ih =>
        obtain ⟨w', hw'⟩ := ih
        exact ⟨.append w' hij.symm (.append (.singleton a ha) hij (.singleton b hb)),
          by simp [hw', pow_succ _ (n + 1)]⟩
    have h1 : w.toWord = w'.toWord := Word.equiv.symm.injective (h.trans hw'.symm)
    have h2 : w.toList = w'.toList := congrArg Word.toList h1
    have h3 := w.toList_head?
    have h4 := w.toList_getLast?
    rw [h2, w'.toList_head?, Option.some_inj, Sigma.mk.injEq] at h3
    rw [h2, w'.toList_getLast?, Option.some_inj, Sigma.mk.injEq] at h4
    exact hij (h3.1.trans h4.1.symm)
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact key n w (by simpa using hw)
  · exact key n w.inv (by simp [hw])

/-- Conjugates of powers of `a b` that begin and end in the same factor. -/
theorem hasEqualEnds_conj (hij : i ≠ j) {a : G i} {b : G j} (ha : a ≠ 1) (hb : b ^ 2 ≠ 1)
    {x : CoprodI G} (hx : x = (of b)⁻¹ ∨ x = of a * (of b)⁻¹) {n : ℤ} (hn : n ≠ 0) :
    HasEqualEnds (x * (of a * of b) ^ n * x⁻¹) := by
  have hb' : b ≠ 1 := fun h => hb (by simp [h])
  have key (n : ℕ) : HasEqualEnds (x * (of a * of b) ^ (n + 1) * x⁻¹) := by
    obtain ⟨w, hw⟩ : ∃ w : NeWord G i i, w.prod = (of a * of b) ^ n * of a := by
      induction n with
      | zero => exact ⟨.singleton a ha, by simp⟩
      | succ n ih =>
        obtain ⟨w, hw⟩ := ih
        exact ⟨.append (.append (.singleton a ha) hij (.singleton b hb')) hij.symm w,
          by simp [hw, pow_succ', mul_assoc]⟩
    let w' : NeWord G j j := .append (.singleton b⁻¹ (inv_ne_one.2 hb')) hij.symm
      (.append w hij (.singleton (b ^ 2) hb))
    have hw' : w'.prod = (of b)⁻¹ * (of a * of b) ^ (n + 1) * of b := by
      simp [w', hw, pow_succ, mul_assoc]
    rcases hx with rfl | rfl
    · exact ⟨j, w', by simp [hw']⟩
    · exact ⟨i, .append (.singleton a ha) hij (.append w' hij.symm
        (.singleton a⁻¹ (inv_ne_one.2 ha))), by simp [hw', mul_assoc]⟩
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
    exact_mod_cast key m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hn)
    obtain ⟨k, w, hw⟩ := key m
    exact ⟨k, w.inv, by rw [NeWord.inv_prod, hw, conj_inv, zpow_neg, zpow_natCast]⟩

end FurtherProofs.GraphManifold
