/-
Renaming the slots of a ribbon graph.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Pairing

/-!
# Renaming slots

The boundary circles of a ribbon graph, its collars and the edge of the pairing do not depend on the
names of the slots.

## Main results

* `FurtherNotions.CircleCap.IsAlone.rename`, `FurtherNotions.CircleCap.IsPresent.rename`.
-/

namespace FurtherNotions.CircleCap

open Equiv Perm

variable {σ τ σ' τ' g g' f : Perm ℕ} {s r x y e : ℕ} {P P' : ℕ → Prop}

/-- Renaming keeps the cycles. -/
theorem sameCycle_rename_iff (hg : ∀ a, g' (f a) = f (g a)) :
    g'.SameCycle (f x) (f y) ↔ g.SameCycle x y := by
  rw [show g' = f * g * f⁻¹ from Perm.ext fun a => by simpa using hg (f⁻¹ a), sameCycle_conj]
  simp

/-- Renaming keeps the first point with a property. -/
theorem IsFirst.rename (hg : ∀ a, g' (f a) = f (g a)) (hP : ∀ a, P' (f a) ↔ P a)
    (h : IsFirst g P s e) : IsFirst g' P' (f s) (f e) := by
  have hn (n : ℕ) : (g' ^ n) (f s) = f ((g ^ n) s) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, hg]
  obtain ⟨n, rfl, h₁, h₂⟩ := h
  exact ⟨n, hn _, (hP _).2 h₁, fun m hm => by rw [hn, hP]; exact h₂ m hm⟩

variable (hσ : ∀ a, σ' (f a) = f (σ a)) (hτ : ∀ a, τ' (f a) = f (τ a))

include hσ hτ

/-- Renaming keeps the boundary circles. -/
theorem mem_rim_rename_iff : f x ∈ rim σ' τ' (f s) ↔ x ∈ rim σ τ s :=
  sameCycle_rename_iff fun a => by rw [Perm.mul_apply, Perm.mul_apply, hτ, hσ]

/-- Renaming keeps collars. -/
theorem isCollared_rename_iff : IsCollared σ' τ' (f s) ↔ IsCollared σ τ s := by
  rw [IsCollared, IsCollared, hσ, hσ, mem_rim_rename_iff hσ hτ, f.surjective.forall]
  simp only [mem_rim_rename_iff hσ hτ, sameCycle_rename_iff hσ, f.injective.eq_iff]

/-- Renaming keeps the slots alone on their boundary circle. -/
theorem IsAlone.rename (h : IsAlone σ τ s) : IsAlone σ' τ' (f s) where
  opposite_self := by rw [hτ, h.opposite_self]
  eq_of_opposite := f.surjective.forall.2 fun x hx hx' => by
    rw [hτ, f.injective.eq_iff] at hx'
    rw [h.eq_of_opposite x ((mem_rim_rename_iff hσ hτ).1 hx) hx']
  exists_leave := by
    obtain ⟨x, hx, hx'⟩ := h.exists_leave
    exact ⟨f x, (mem_rim_rename_iff hσ hτ).2 hx, by rwa [hσ, mem_rim_rename_iff hσ hτ]⟩

/-- Renaming keeps the edge of the pairing. -/
theorem IsPresent.rename (h : IsPresent σ τ s r) : IsPresent σ' τ' (f s) (f r) := by
  cases h with
  | outer e hc he hr h =>
    refine .outer (f e) (by rwa [isCollared_rename_iff hσ hτ]) (he.rename (fun a => ?_) fun a => ?_)
      (hr.rename hσ fun a => mem_rim_rename_iff hσ hτ) (by rw [hσ, h])
    · rw [Perm.mul_apply, Perm.mul_apply, hτ, hσ]
    · rw [hσ, mem_rim_rename_iff hσ hτ]
  | inner hc hr hrs h hk =>
    refine .inner ((isCollared_rename_iff hσ hτ).2 hc) ?_ (f.injective.ne hrs) ?_ ?_
    · rw [hσ, hτ, hσ, hr]
    · rw [hσ, hσ, hσ, h]
    · rw [hτ, hσ]
      exact f.injective.ne hk

end FurtherNotions.CircleCap
