/-
Cycles of a permutation that keeps two sheets apart.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Permutations of two sheets
-/

namespace Published3.SameCycle

/-- A permutation of pairs `(x, b)` that keeps `b` and acts on `x` by `f b` has the cycles of the
permutations `f b`. -/
theorem sameCycle_prod_iff {α κ : Type*} {g : Equiv.Perm (α × κ)} {f : κ → Equiv.Perm α}
    (hg : ∀ x b, g (x, b) = (f b x, b)) {x y : α} {b c : κ} :
    g.SameCycle (x, b) (y, c) ↔ b = c ∧ (f b).SameCycle x y := by
  have h (i : ℤ) : ∀ x, (g ^ i) (x, b) = ((f b ^ i) x, b) := by
    induction i with
    | zero => simp
    | succ n ih => intro x; rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, hg, ih]; rfl
    | pred n ih =>
      intro x
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply,
        show g⁻¹ (x, b) = ((f b)⁻¹ x, b) from g.inv_eq_iff_eq.2 (by simp [hg]), ih]
      rfl
  constructor
  · rintro ⟨i, hi⟩
    rw [h] at hi
    exact ⟨congrArg Prod.snd hi, i, congrArg Prod.fst hi⟩
  · rintro ⟨rfl, i, rfl⟩
    exact ⟨i, h i x⟩

end Published3.SameCycle
