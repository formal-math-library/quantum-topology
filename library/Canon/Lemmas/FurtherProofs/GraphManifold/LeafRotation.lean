/-
Automorphisms of leaf orders that turn round a point.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafAutomorphism

/-!
# Rotations of leaf orders

Let `e` commute with `a` and move no fixed point of `a` along an axis.  Then the path from a fixed
point `x` of `a` to `e x` is symmetric: it turns in the middle at a point `p` that faces `e p`.
-/

open OrderDual

namespace FurtherProofs.GraphManifold.LeafOrder

universe u

theorem Zigzag.two_le {L : Type u} [PartialOrder L] [IsLeafOrder L] {x y : L} {n : ℕ}
    (h : Zigzag n x y) (h₁ : Above x y) (h₂ : Above y x) : 2 ≤ n := by
  match n, h with
  | 0, .refl _ => exact absurd h₁ not_above_self
  | 1, .step h (.refl _) =>
    exact h.elim (fun h => absurd h₂ (not_above_of_le h)) fun h => absurd h₁ (not_above_of_le h)
  | n + 2, _ => omega

theorem exists_middle_of_above (n : ℕ) : ∀ {L : Type u} [PartialOrder L] [IsLeafOrder L] {x : L}
    {e a : L ≃o L} (_ : ∀ y, a (e y) = e (a y))
    (_ : ∀ y, a y = y → ¬ Nested y (e y) ∧ ¬ Nested (e y) y) (_ : a x = x) (_ : Above x (e x))
    (_ : Above (e x) x) (_ : Zigzag n x (e x)), ∃ k p, 2 * k + 2 ≤ n ∧ a p = p ∧
      ((Facing p (e p) ∧ ∀ t ≤ x, ∃ w ≤ p, Zigzag k t w) ∨
        (Facing (toDual p) (toDual (e p)) ∧ ∀ t ≤ x, ∃ w, p ≤ w ∧ Zigzag k t w)) := by
  induction n using Nat.strong_induction_on with | _ n ih
  intro L _ _ x e a hea he hax h₁ h₂ hn
  by_cases hmin : ∀ k < n, ¬ Zigzag k x (e x)
  swap
  · push Not at hmin
    obtain ⟨k, hk, h⟩ := hmin
    obtain ⟨j, p, hj, h'⟩ := ih k hk hea he hax h₁ h₂ h
    exact ⟨j, p, hj.trans hk.le, h'⟩
  obtain ⟨s, hs, h | h | ⟨hxs, h⟩ | ⟨⟨t₀, hxt, hst⟩, h, k, hk, h'⟩⟩ :=
    exists_nested_or_zigzag e a hea hax hn hmin h₁ h₂
  · exact absurd h (he s hs).1
  · exact absurd h (he s hs).2
  · exact ⟨0, s, hn.two_le h₁ h₂, hs, .inl ⟨h, fun t ht => ⟨t, ht.trans hxs, .refl t⟩⟩⟩
  · have h₃ : Below (e s) s := ⟨h.1.symm, fun h₃ => (he s hs).2 ⟨h₃, h⟩⟩
    obtain ⟨j, p, hj, hp, h₄⟩ := ih k (by omega) (x := toDual s) (e := e.dual) (a := a.dual)
      hea (fun y hy => ⟨fun h => (he y hy).2 (nested_toDual.1 h),
        fun h => (he y hy).1 (nested_toDual.1 h)⟩) hs (above_toDual (m := e s) |>.2 h)
      (above_toDual (l := e s) |>.2 h₃) h'.toDual
    refine ⟨j + 1, p, by omega, hp, h₄.symm.imp (And.imp id fun h₄ t ht => ?_)
      (And.imp id fun h₄ t ht => ?_)⟩
    all_goals
      obtain ⟨w, hw, h₅⟩ := h₄ t₀ hst
      exact ⟨w, hw, .step (.inl (ht.trans hxt)) h₅.ofDual⟩

variable {L : Type u} [PartialOrder L] [IsLeafOrder L] {e a : L ≃o L} {x z c : L} {m n : ℕ}

/-- **The middle of a path.**  If `e` moves no fixed point of `a` along an axis, then the path from
a fixed point `x` to `e x` turns in the middle, at a point `p` that faces its image `e p` from below
or from above. -/
theorem exists_middle (hea : ∀ y, a (e y) = e (a y))
    (he : ∀ y, a y = y → ¬ Nested y (e y) ∧ ¬ Nested (e y) y) (hax : a x = x) (hne : e x ≠ x)
    (hn : Zigzag n x (e x)) : ∃ k p, 2 * k + 2 ≤ n ∧ a p = p ∧
      ((Facing p (e p) ∧ ∃ w ≤ p, Zigzag k x w) ∨
        (Facing (toDual p) (toDual (e p)) ∧ ∃ w, p ≤ w ∧ Zigzag k x w)) := by
  by_cases h₁ : Above x (e x)
  · have h₂ : Above (e x) x := by_contra fun h₂ => (he x hax).1 ⟨h₁, hne.symm, h₂⟩
    obtain ⟨k, p, hk, hp, h⟩ := exists_middle_of_above n hea he hax h₁ h₂ hn
    exact ⟨k, p, hk, hp, h.imp (And.imp id fun h => h x le_rfl) (And.imp id fun h => h x le_rfl)⟩
  · have h₂ : ¬ Above (e x) x := fun h₂ => (he x hax).2 ⟨h₂, hne, h₁⟩
    obtain ⟨k, p, hk, hp, h⟩ := exists_middle_of_above n (x := toDual x) (e := e.dual)
      (a := a.dual) hea (fun y hy => ⟨fun h => (he y hy).2 (nested_toDual.1 h),
        fun h => (he y hy).1 (nested_toDual.1 h)⟩) hax (above_toDual (m := e x) |>.2 ⟨hne, h₁⟩)
      (above_toDual (l := e x) |>.2 ⟨hne.symm, h₂⟩) hn.toDual
    refine ⟨k, p, hk, hp, h.symm.imp (And.imp id fun h => ?_) (And.imp id fun h => ?_)⟩ <;>
    · obtain ⟨w, hw, h⟩ := h x le_rfl
      exact ⟨w, hw, h.ofDual⟩

/-- The way to the image is at most twice as long as the way to a point that faces its image. -/
theorem Facing.zigzag (h : Facing c (e c)) (hx : Zigzag m x z) (hz : Cmp z c) :
    Zigzag (2 * m + 2) x (e x) := by
  suffices h : Zigzag 2 z (e z) from
    (show m + 2 + m = 2 * m + 2 by omega) ▸ (hx.trans h).trans (hx.map e).symm
  by_cases hzc : z ≤ c
  · obtain ⟨-, t, ht, h⟩ := h
    have h' := (e.monotone hzc).trans ((h t le_rfl).1 ht).le
    exact .step (.inl (hzc.trans ht.le)) (.single (.inr h'))
  · have hcz := (hz.resolve_left hzc).lt_of_not_ge hzc
    obtain ⟨t, -, ht, htz⟩ := h.exists_le hcz
    obtain ⟨s, -, hst, hsz⟩ := IsLeafOrder.exists_le_le ht (e.lt_iff_lt.2 hcz)
    exact .step (.inr (hst.trans htz)) (.single (.inl hsz))

theorem Facing.zigzag_of_cmp (h : Facing c (e c)) (hx : Zigzag m x z)
    (hz : Cmp z c ∨ Cmp z (e c)) : Zigzag (2 * m + 2) x (e x) := by
  rcases hz with hz | hz
  · exact h.zigzag hx hz
  · have h' : Facing (e c) (e⁻¹ (e c)) := by simpa using h.symm
    simpa using ((h'.zigzag hx hz).map e).symm

end FurtherProofs.GraphManifold.LeafOrder
