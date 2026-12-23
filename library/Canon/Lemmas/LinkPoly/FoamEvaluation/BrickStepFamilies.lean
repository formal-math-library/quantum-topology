/-
The families of heights that a step at a brick reaches.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchWindow
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepPigments

/-!
# The families of heights that a step reaches

A step that changes a height by one at a brick changes one pigment there.  Which pigments can change
is seen on the heights of the six neighbours.

* `GlFoam.Brick.isHeightFamily_raise_iff`: when a changed family is a family.
* `GlFoam.Brick.sum_raise_single`: the sum over the families that a step by one reaches.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)

variable {N : ℕ} {H : ℤ × ℤ →₀ ℤ} {b : Fin N → ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- The jump across a side of a brick, up to a sign of the side. -/
theorem exists_jump_hexSide (p : ℤ × ℤ) (k : Fin 6) : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧
    ∀ g : ℤ × ℤ →₀ ℤ, jump g (hexSide p k) = τ * (g p - g (hexNeighbour p k)) := by
  obtain ⟨i, j⟩ := p
  fin_cases k
  · exact ⟨1, by simp, fun g => by simp [jump, leftBrick, rightBrick, hexSide, hexNeighbour]⟩
  · exact ⟨1, by simp, fun g => by simp [jump, leftBrick, rightBrick, hexSide, hexNeighbour]⟩
  · exact ⟨1, by simp, fun g => by simp [jump, leftBrick, rightBrick, hexSide, hexNeighbour]⟩
  · exact ⟨-1, by simp, fun g => by simp [jump, leftBrick, rightBrick, hexSide, hexNeighbour]⟩
  · exact ⟨-1, by simp, fun g => by simp [jump, leftBrick, rightBrick, hexSide, hexNeighbour]⟩
  · exact ⟨-1, by simp, fun g => by simp [jump, leftBrick, rightBrick, hexSide, hexNeighbour]⟩

/-- A family changed at a brick is a family exactly if the rule of signs holds there. -/
theorem isHeightFamily_raise_iff (hb : IsHeightFamily H b) {δ : Fin N → ℤ} {m : ℤ}
    (hm : ∑ x, δ x = m) : IsHeightFamily (H + single p m) (raise b p δ) ↔
      ∀ k x, b x p + δ x - b x (hexNeighbour p k) = 0 ∨ b x p + δ x - b x (hexNeighbour p k) =
        (H p + m - H (hexNeighbour p k)).sign := by
  have hne : ∀ k, hexNeighbour p k ≠ p := fun k => by
    fin_cases k <;> simp [hexNeighbour, Prod.ext_iff]
  have key : ∀ k x, (jump (raise b p δ x) (hexSide p k) = 0 ∨
      jump (raise b p δ x) (hexSide p k) = (jump (H + single p m) (hexSide p k)).sign) ↔
      (b x p + δ x - b x (hexNeighbour p k) = 0 ∨ b x p + δ x - b x (hexNeighbour p k) =
        (H p + m - H (hexNeighbour p k)).sign) := fun k x => by
    obtain ⟨τ, hτ, h⟩ := exists_jump_hexSide p k
    rw [h, h, raise_apply_self, raise_apply_of_ne _ _ _ (hne k), Finsupp.add_apply,
      Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (hne k), add_zero,
      Int.sign_mul]
    rcases hτ with rfl | rfl
    · simp
    · rw [show (-1 : ℤ).sign = -1 from rfl]
      constructor <;> intro h <;> omega
  refine ⟨fun h k x => (key k x).1 (h.2 x _), fun h => hb.add_single hm fun x s hs => ?_⟩
  obtain ⟨k, rfl⟩ := exists_hexSide hs
  exact (key k x).2 (h k x)

open Classical in
/-- A step by one changes one pigment at the brick. -/
theorem sum_raise_single {M : Type*} [AddCommMonoid M] (hb : IsHeightFamily H b) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (f : (Fin N → ℤ × ℤ →₀ ℤ) → M) :
    (∑ a : HeightFamily (H + single p ε) N,
      if ∀ x, a.1 x = b x + single p (if a.1 x p ≠ b x p then ε else 0) then f a.1 else 0) =
    ∑ q : Fin N, if IsHeightFamily (H + single p ε) (raise b p (Pi.single q ε)) then
      f (raise b p (Pi.single q ε)) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun q hq => ⟨raise b p (Pi.single q ε), (Finset.mem_filter.1 hq).2⟩)
    (fun q hq => ?_) (fun q _ q' _ h => ?_) (fun a ha => ?_) fun _ _ => rfl
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ?_⟩
    have hε₀ : ε ≠ 0 := by omega
    by_cases hx : x = q
    · subst hx
      simp [raise, hε₀]
    · simp [raise, hx]
  · have h' := congrArg (fun a : HeightFamily (H + single p ε) N => a.1 q p) h
    by_contra hne
    simp [hne] at h'
    omega
  · have hx := (Finset.mem_filter.1 ha).2
    have hsum : ∑ x, (if a.1 x p ≠ b x p then ε else 0) = ε := by
      have h := congrArg (fun g : ℤ × ℤ →₀ ℤ => g p) (a.2.1.trans (by rw [← hb.1]))
      rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib] at h
      simpa [Finsupp.finsetSum_apply] using h
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (show (Finset.univ.filter fun x =>
      a.1 x p ≠ b x p).card = 1 by rcases hε with rfl | rfl <;> omega)
    have hmem : ∀ x, a.1 x p ≠ b x p ↔ x = q := fun x => by
      rw [← Finset.mem_singleton, ← hq]
      simp
    have e : a.1 = raise b p (Pi.single q ε) := funext fun x => by
      rw [hx x]
      simp only [hmem, raise, Pi.single_apply]
    exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ q, e ▸ a.2⟩, Subtype.ext e.symm⟩

end Brick

end GlFoam
