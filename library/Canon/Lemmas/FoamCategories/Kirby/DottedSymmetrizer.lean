import Canon.Lemmas.FoamCategories.Kirby.TLSymmetrizer

/-!
# Turnbacks and dots on parallel strands

The endomorphism ring of `n + 1` parallel strands of the dotted Temperley–Lieb category has
elements `e i` (turnbacks) and `x j` (dots) with the relations collected in `DottedTLTwo`
(Hogancamp–Rose–Wedrich).
-/

namespace FoamCat.Kirby

variable {A : Type*} [Ring A] {n : ℕ}

/-- The relations between turnbacks and dots on `n + 1` parallel strands of the dotted
Temperley–Lieb category. -/
structure DottedTLTwo (e : Fin n → A) (x : Fin (n + 1) → A) : Prop extends TLElements e where
  /-- Two dots on one strand vanish. -/
  dot_sq : ∀ j, x j * x j = 0
  /-- Dots commute. -/
  dot_comm : ∀ i j, x i * x j = x j * x i
  /-- A dot slides around the upper half of a turnback. -/
  dot_e : ∀ i : Fin n, x i.castSucc * e i = x i.succ * e i
  /-- A dot slides around the lower half of a turnback. -/
  e_dot : ∀ i : Fin n, e i * x i.castSucc = e i * x i.succ
  /-- The neck-cutting relation for two adjacent strands. -/
  neck : ∀ i : Fin n, x i.castSucc + x i.succ = e i * x i.castSucc + x i.castSucc * e i
  /-- A turnback commutes with dots on the other strands. -/
  far : ∀ (i : Fin n) (j : Fin (n + 1)), j ≠ i.castSucc → j ≠ i.succ → x j * e i = e i * x j

end FoamCat.Kirby
