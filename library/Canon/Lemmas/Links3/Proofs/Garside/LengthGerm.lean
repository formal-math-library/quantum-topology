import Canon.Lemmas.GarsideBaxter.Garside.GermInterval
import Canon.Lemmas.Links3.Garside.IntervalGerm

/-!
# Balanced lattice intervals: two versions that agree

The proofs on Garside groups use a group with a length and the top `Δ` of an interval `[1, Δ]` that
is balanced and in which two elements have a greatest lower bound. This is the official notion of a
balanced lattice, for a length in the natural numbers that vanishes only at `1` and satisfies the
triangle inequality.
-/

open GarsideBaxter

namespace Published3.Links.LengthGerm

variable {W : Type*} [Group W]

/-- **Balanced lattices agree**: a length `l` and an element `w` are those of a balanced lattice
interval of the proofs exactly when `[1, w]` is an official balanced lattice, the length vanishes at
`1` only and the triangle inequality holds. -/
theorem exists_lengthGerm_iff {l : W → ℕ} {w : W} :
    (∃ I : LengthGerm W, I.len = l ∧ I.delta = w) ↔
      IsBalancedLattice l w ∧ (∀ x, l x = 0 ↔ x = 1) ∧ ∀ x y, l (x * y) ≤ l x + l y := by
  constructor
  · rintro ⟨I, rfl, rfl⟩
    refine ⟨IntervalGerm.isBalancedLattice_of_meet I.len_one I.mul_le (fun _ => I.eq_one) I.balanced
      fun x y h => ?_, fun x => ⟨I.eq_one, fun h => h ▸ I.len_one⟩, I.mul_le⟩
    obtain ⟨d, hx, hy, hd⟩ := I.exists_meet x y h.1 h.2
    exact ⟨d, hx, hy, fun c hc => hd c hc.1 hc.2⟩
  · rintro ⟨h, h1, hl⟩
    exact ⟨{
      len := l
      delta := w
      len_one := (h1 1).2 rfl
      eq_one := (h1 _).1
      mul_le := hl
      balanced := h.isBalancedInterval
      exists_meet := fun _ _ ha hb => h.exists_meet ha hb }, rfl, rfl⟩

end Published3.Links.LengthGerm
