import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Group

/-!
# Words with each finite order letter at most once

The boundary classes of the base orbifold of a Seifert piece are products
`β * ∏ u c ^ e u⁻¹` of a free element and conjugates of nontrivial powers of distinct generators
of finite order.  A product of pieces `a * c ^ e * b` with distinct letters `c` is of this shape.

## Main definitions

* `Group.IsLetterWord`: the shape.

## Main results

* `Group.IsLetterWord.segment_mul`: one more piece.
-/

namespace Group

variable {O F J : Type*} [Group O] [Group F] {f : F →* O} {c : J → O} {α : J → ℕ}

/-- An element is the image of a free element times conjugates of powers, not equal to one, of
distinct letters satisfying `P`. -/
def IsLetterWord (f : F →* O) (c : J → O) (α : J → ℕ) (P : J → Prop) (g : O) : Prop :=
  ∃ (β : F) (n : ℕ) (u : Fin n → F) (letter : Fin n → J) (e : Fin n → ℕ),
    Function.Injective letter ∧ (∀ m, P (letter m)) ∧ (∀ m, ¬ α (letter m) ∣ e m) ∧
      g = f β * (List.ofFn fun m => f (u m) * c (letter m) ^ e m * (f (u m))⁻¹).prod

/-- A free element is a word. -/
theorem isLetterWord_map (f : F →* O) (c : J → O) (α : J → ℕ) (P : J → Prop) (β : F) :
    IsLetterWord f c α P (f β) :=
  ⟨β, 0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
    by simp⟩

/-- A word stays one when more letters are allowed. -/
theorem IsLetterWord.mono {P Q : J → Prop} {g : O} (h : IsLetterWord f c α P g)
    (hPQ : ∀ j, P j → Q j) : IsLetterWord f c α Q g := by
  obtain ⟨β, n, u, letter, e, hinj, hP, he, hg⟩ := h
  exact ⟨β, n, u, letter, e, hinj, fun m => hPQ _ (hP m), he, hg⟩

/-- A piece `a * c ^ e * b` with a new letter in front of a word gives a word. -/
theorem IsLetterWord.segment_mul {P : J → Prop} {g : O} (h : IsLetterWord f c α P g) {k : J}
    (hk : ¬ P k) (hα : 0 < α k) (hc : c k ^ α k = 1) (a b : F) (z : ℤ) :
    IsLetterWord f c α (fun j => P j ∨ j = k) (f a * c k ^ z * f b * g) := by
  obtain ⟨β, n, u, letter, e, hinj, hP, he, rfl⟩ := h
  set r := (z % (α k : ℤ)).toNat
  have hr : c k ^ z = c k ^ r := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    refine zpow_eq_zpow_iff_modEq.2 (Int.ModEq.of_dvd
      (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one hc)) (Int.mod_modEq _ _).symm)
  rw [hr]
  by_cases hd : α k ∣ r
  · obtain ⟨d, hd⟩ := hd
    refine ⟨a * b * β, n, u, letter, e, hinj, fun m => Or.inl (hP m), he, ?_⟩
    rw [hd, pow_mul, hc, one_pow, map_mul, map_mul]
    simp [mul_assoc]
  · refine ⟨a * b * β, n + 1, Fin.cons (b * β)⁻¹ u, Fin.cons k letter, Fin.cons r e,
      Fin.cons_injective_iff.2 ⟨fun ⟨m, hm⟩ => hk (hm ▸ hP m), hinj⟩, fun m => ?_, fun m => ?_,
      ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) m <;> simp [hP]
    · refine Fin.cases ?_ (fun i => ?_) m <;> simp [hd, he]
    · rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.cons_zero, Fin.cons_succ, map_inv, map_mul, inv_inv]
      group

end Group
