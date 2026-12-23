/-
Lifts of jumps along a surjective map of the values.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Pieces
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Weight

/-!
# Lifts of jumps

Jumps of functions on the pieces are natural in the values, so a jump with values in a quotient
is the image of an assignment to the curves with the chain zero.

## Main results

* `LatticeConjectures.pieceJump_comp`: naturality.
* `LatticeConjectures.exists_chain_zero_lift`: the lift.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} [Fintype P] {L : PlaquetteCurves Γ P} {H G : Type*} [AddCommGroup H] [AddCommGroup G]

omit [Fintype P] in
/-- Jumps commute with homomorphisms of the values. -/
theorem pieceJump_comp (π : H →+ G) (φ : Quot L.AreAdjacent → H)
    (x : Γ.SidePoint L.mid L.corner) :
    pieceJump L (fun a => π (φ a)) x = π (pieceJump L φ x) := by
  simp only [pieceJump, AddMonoidHom.mk'_apply, sheetJump]
  split_ifs <;> simp

/-- An assignment to the curves whose weight is a jump has a lift along a surjective homomorphism
whose weight is a jump too, so that its chain is zero. -/
theorem exists_chain_zero_lift {π : H →+ G} (hπ : Function.Surjective π) {σ : P → G}
    (hσ : curveWeight L.chord joinPoint L.start σ ∈ (pieceJump L).range) :
    ∃ τ : P → H, (∀ p, π (τ p) = σ p) ∧
      curveWeight L.chord joinPoint L.start τ ∈ (pieceJump L).range ∧
      ∀ d, ∑ top, ∑ i, curveWeight L.chord joinPoint L.start τ ⟨d, false, top, i⟩ = 0 := by
  obtain ⟨φ, hφ⟩ := AddMonoidHom.mem_range.1 hσ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Quot L.AreAdjacent → H, ∀ a, π (ψ a) = φ a :=
    ⟨fun a => Function.surjInv hπ (φ a), fun a => Function.surjInv_eq hπ _⟩
  have hw : curveWeight L.chord joinPoint L.start (pieceJump L ψ ∘ L.start) = pieceJump L ψ :=
    L.isCurveFamily.curveWeight_comp_start ⟨pieceJump_chord ψ, pieceJump_joinPoint ψ⟩
  refine ⟨pieceJump L ψ ∘ L.start, fun p => ?_, ⟨ψ, hw.symm⟩, ?_⟩
  · rw [Function.comp_apply, ← pieceJump_comp, show (fun a => π (ψ a)) = φ from funext hψ, hφ,
      L.isCurveFamily.curveWeight_start]
  · rw [hw]
    exact ((exists_pieceJump_eq_iff L (pieceJump_chord ψ) (pieceJump_joinPoint ψ)).1 ⟨ψ, rfl⟩).1

end LatticeConjectures
