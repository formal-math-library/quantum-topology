import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Sym.Sym2

/-!
# Cycles of a permutation above those of another

A map `p` that carries a permutation `g` to a permutation `f` sends cycles into cycles. When a
function `q` that is invariant under `g` separates the points with the same image, the cycles of `g`
are the pairs of a cycle of `f` and a value of `q`.
-/

namespace Published3.SameCycle

variable {α β κ : Type*}

/-- An invariant function is constant on the cycles. -/
theorem apply_eq_of_sameCycle {g : Equiv.Perm β} {q : β → κ} (hq : ∀ x, q (g x) = q x) {x y : β}
    (h : g.SameCycle x y) : q x = q y := by
  obtain ⟨i, rfl⟩ := h
  induction i with
  | zero => rfl
  | succ n ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hq, ← ih]
  | pred n ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ← hq (g⁻¹ _),
      Equiv.Perm.inv_def, Equiv.apply_symm_apply, ← ih]

/-- The cycles of a permutation above those of another. -/
theorem sameCycle_iff_of_semiconj {f : Equiv.Perm α} {g : Equiv.Perm β} {p : β → α} {q : β → κ}
    (hp : ∀ x, p (g x) = f (p x)) (hq : ∀ x, q (g x) = q x)
    (hinj : ∀ x y, p x = p y → q x = q y → x = y) (x y : β) :
    g.SameCycle x y ↔ f.SameCycle (p x) (p y) ∧ q x = q y := by
  have hp' (i : ℤ) : ∀ x, p ((g ^ i) x) = (f ^ i) (p x) := by
    induction i with
    | zero => simp
    | succ n ih => intro x; rw [zpow_add_one, zpow_add_one, Equiv.Perm.mul_apply, ih, hp]; rfl
    | pred n ih =>
      intro x
      rw [zpow_sub_one, zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
      congr 1
      rw [Equiv.Perm.eq_inv_iff_eq, ← hp, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := id h
    exact ⟨⟨i, by rw [← hp', hi]⟩, apply_eq_of_sameCycle hq h⟩
  · rintro ⟨⟨i, hi⟩, h⟩
    exact ⟨i, hinj _ _ ((hp' i x).trans hi) ((apply_eq_of_sameCycle hq ⟨i, rfl⟩).symm.trans h)⟩

/-- Two points have the same unordered pair `{x, g x}`, for an involution `g`, when one of them is
the other or its image. -/
theorem sym2_eq_iff {g : β → β} (hg : Function.Involutive g) (x y : β) :
    s(x, g x) = s(y, g y) ↔ y = x ∨ y = g x := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    exacts [Or.inl h.symm, Or.inr h.symm]
  · rintro (rfl | rfl)
    exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨(hg x).symm, rfl⟩]

end Published3.SameCycle
