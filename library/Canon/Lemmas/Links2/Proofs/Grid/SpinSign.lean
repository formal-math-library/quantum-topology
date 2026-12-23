/-
Spin signs and the official sign assignments of a toroidal grid.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.Fusion
import Canon.Lemmas.Grid.LegacySign

/-!
# Spin signs and sign assignments

A spin sign, in the sense of `Grid.IsSpinSign`, gives a sign to every grid state with an ordered
pair of vertical circles; the official `Grid.IsSignAssignment` gives one to every empty rectangle.
The sign assignments are exactly the restrictions of spin signs to the empty rectangles, and a spin
sign is determined by its restriction.

## Main statements

* `Published2.Links.GridSigns.isSignAssignment_iff_exists_isSpinSign`
* `Published2.Links.GridSigns.eq_of_forall_emptyRect`
-/

open Equiv

namespace Published2.Links.GridSigns

variable {n : ℕ}

/-- Changing a spin sign by a function of the grid states gives a spin sign. -/
theorem isSpinSign_gauge {s : Perm (Fin n) → Fin n → Fin n → ℤˣ} (hs : Grid.IsSpinSign s)
    (f : Perm (Fin n) → ℤˣ) :
    Grid.IsSpinSign fun x a b => f x * f (x * swap a b) * s x a b := by
  have aux₁ : ∀ a b c d s t s' t' : ℤˣ, s * t = -(s' * t') →
      a * b * s * (b * c * t) = -(a * d * s' * (d * c * t')) := by decide
  have aux₂ : ∀ a b s t e : ℤˣ, s * t = e → a * b * s * (b * a * t) = e := by decide
  refine ⟨fun x a b h => ?_, fun x a b h => ?_, fun x a b c d h₁ h₂ h₃ h₄ h₅ h₆ => ?_,
    fun x a b c d a' b' c' d' h₁ h₂ h₃ h₄ h h₅ h₆ => ?_⟩
  · rw [mul_assoc x, swap_mul_self, mul_one]
    exact aux₂ _ _ _ _ _ (hs.same x a b h)
  · rw [mul_assoc x, swap_comm b a, swap_mul_self, mul_one]
    exact aux₂ _ _ _ _ _ (hs.opposite x a b h)
  · have hcomm : x * swap a b * swap c d = x * swap c d * swap a b := by
      rw [mul_assoc, mul_assoc, ((Perm.disjoint_swap_swap (by simp [*])).commute).eq]
    rw [hcomm]
    exact aux₁ _ _ _ _ _ _ _ _ (hs.disjoint x a b c d h₁ h₂ h₃ h₄ h₅ h₆)
  · have hcomm : x * swap a b * swap c d = x * swap a' b' * swap c' d' := by
      rw [mul_assoc, h, mul_assoc]
    rw [hcomm]
    exact aux₁ _ _ _ _ _ _ _ _ (hs.hexagon x a b c d a' b' c' d' h₁ h₂ h₃ h₄ h h₅ h₆)

/-- **Sign assignments are the restrictions of spin signs to the empty rectangles.** -/
theorem isSignAssignment_iff_exists_isSpinSign
    (S : (Σ x y : Perm (Fin n), Grid.EmptyRect x y) → ℤˣ) :
    Grid.IsSignAssignment S ↔ ∃ s : Perm (Fin n) → Fin n → Fin n → ℤˣ, Grid.IsSpinSign s ∧
      ∀ (x y : Perm (Fin n)) (r : Grid.EmptyRect x y), S ⟨x, y, r⟩ = s x r.1.left r.1.right := by
  constructor
  · intro hS
    obtain ⟨s, hs⟩ := Grid.exists_isSpinSign n
    obtain ⟨T, hT⟩ := hs.exists_signAssignment
    obtain ⟨f, hf⟩ := Grid.Legacy.IsSignAssignment.exists_gauge hS
      ((Grid.Legacy.isSignAssignment_iff fun r => T.sign (Grid.Legacy.toEmptyRectB r.2.2)).2
        ⟨T, fun _ _ _ => rfl⟩)
    refine ⟨_, isSpinSign_gauge hs f, fun x y r => ?_⟩
    have hy : y = x * swap r.1.left r.1.right := (Grid.Legacy.toEmptyRectB r).tgt_eq
    rw [hf, hT, ← hy]
    rfl
  · rintro ⟨s, hs, h⟩
    obtain ⟨T, hT⟩ := hs.exists_signAssignment
    exact (Grid.Legacy.isSignAssignment_iff S).2 ⟨T, fun x y r => (h x y r).trans
      (hT (Grid.Legacy.toEmptyRectB r)).symm⟩

/-- **A spin sign is determined by its values on the empty rectangles.** -/
theorem eq_of_forall_emptyRect {s s' : Perm (Fin n) → Fin n → Fin n → ℤˣ}
    (hs : Grid.IsSpinSign s) (hs' : Grid.IsSpinSign s')
    (h : ∀ (x y : Perm (Fin n)) (r : Grid.EmptyRect x y),
      s x r.1.left r.1.right = s' x r.1.left r.1.right) (x : Perm (Fin n)) {a b : Fin n}
    (hab : a ≠ b) : s x a b = s' x a b := by
  have aux : ∀ p q r t p' q' r' t' : ℤˣ, p * q = -(r * t) → p' * q' = -(r' * t') → p = p' → q = q' →
      t = t' → r = r' := by decide
  have aux' : ∀ p q p' q' : ℤˣ, p * q = 1 → p' * q' = 1 → q = q' → p = p' := by decide
  have key : ∀ (k : ℕ) (x : Perm (Fin n)) (a b : Fin n), (b : ℕ) = a + 1 + k →
      s x a b = s' x a b := by
    intro k
    induction k with
    | zero =>
      intro x a b hb
      have hab : a ≠ b := fun e => by omega
      exact h x _ (Grid.Legacy.ofEmptyRectB (Grid.EmptyRectB.ofCols x a b hab
        (Grid.emptyAt_of_val_eq_succ x hb)))
    | succ k ih =>
      intro x a b hb
      obtain ⟨c, hc⟩ : ∃ c : Fin n, (c : ℕ) = a + 1 + k := ⟨⟨a + 1 + k, by omega⟩, rfl⟩
      have hac : a ≠ c := fun e => by omega
      have hcb : c ≠ b := fun e => by omega
      have hab : a ≠ b := fun e => by omega
      have hadj : ∀ y, s y c b = s' y c b := fun y =>
        h y _ (Grid.Legacy.ofEmptyRectB (Grid.EmptyRectB.ofCols y c b hcb
          (Grid.emptyAt_of_val_eq_succ y (by omega))))
      have hsw : swap a c * swap c b = swap a b * swap a c := by
        rw [mul_swap_eq_swap_mul, swap_apply_right, swap_apply_of_ne_of_ne hab.symm hcb.symm]
      exact aux _ _ _ _ _ _ _ _
        (hs.hexagon x a c c b a b a c hac hcb hab hac hsw (Or.inl rfl) (Or.inl rfl))
        (hs'.hexagon x a c c b a b a c hac hcb hab hac hsw (Or.inl rfl) (Or.inl rfl))
        (ih x a c hc) (hadj _) (ih _ a c hc)
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact key (b - a - 1) x a b (by omega)
  · exact aux' _ _ _ _ (hs.opposite x a b hab) (hs'.opposite x a b hab)
      (key (a - b - 1) _ b a (by omega))

end Published2.Links.GridSigns
