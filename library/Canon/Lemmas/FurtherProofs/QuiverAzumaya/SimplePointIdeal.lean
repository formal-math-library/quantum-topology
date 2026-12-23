/-
The left ideal of a simple point is not the whole quantised quiver algebra.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameDiagonals
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Degree
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Hilbert
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Invariants
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameFibre.Polynomial
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameGrading
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameNonzero

/-!
# The reduction at a simple representation

Let `x` be a simple representation in the classical fibre of `ξ^ℓ`, where `ξ` satisfies the
constraint.  We add arrows to the quiver and look at the invariants in the graded fibre over `x` and
all values at the new arrows.  Their dimensions are polynomials on the diagonals, and some are not
zero, so the invariants of degree zero are not.  These come from the left ideal of `x`.

* `FurtherProofs.QuiverAzumaya.one_notMem_pointIdeal`: this left ideal is proper.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya

namespace FurtherProofs.QuiverAzumaya

/-- **The reduction at a simple representation is not zero.** -/
theorem one_notMem_pointIdeal {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [Fintype Q.I₀]
    [Fintype Q.I₁] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) {ξ : Q.I₀ → ℂˣ}
    (hξ : ∏ v, ξ v ^ d v = q ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)))
    {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} (hx : ∀ y ∈ reductionFibre ℓ ξ, x y = 0)
    (hs : FramedCoordinateRing.IsStablePoint 0 x) : 1 ∉ pointIdeal hℓ hℓ1 hq ξ x := by
  intro h1
  obtain ⟨v₀, hv₀⟩ := hs.2.1
  obtain ⟨_, hmono⟩ : ∃ _ : LinearOrder (Frame d), ∀ v,
      StrictMono fun i : Fin (d v) => (some ⟨v, i⟩ : Frame d) := by
    let := LinearOrder.lift' (Fintype.equivFin Q.I₀) (Fintype.equivFin Q.I₀).injective
    exact ⟨(inferInstance : LinearOrder (WithBot (Σₗ v, Fin (d v)))), fun v i k hik =>
      (WithBot.coe_lt_coe (α := Σₗ v, Fin (d v)) (a := toLex ⟨v, i⟩) (b := toLex ⟨v, k⟩)).2
        (Sigma.Lex.lt_def.2 (.inr ⟨rfl, hik⟩))⟩
  obtain ⟨y, h₁, h₂, h₃, h₄, h₅⟩ := exists_extendPoint (v₀ := v₀)
    ((Algebra.ofId ℂ (MvPolynomial (FramePlace (frameDim d v₀) (frame d v₀)) ℂ)).comp x)
    MvPolynomial.X
  obtain ⟨B, _, _, _, j, hj⟩ := exists_isFibre hℓ hℓ1 hq y
  have hy : IsFramePoint (frame d v₀) y := ⟨h₂, h₃, fun a ha i k => by
    rcases a with a | a <;> induction a using Lex.rec with | _ a => ?_ <;> rcases a with e | c
    exacts [⟨_, h₁ (.inl e) i k⟩, absurd rfl (ha c), ⟨_, h₁ (.inr e) i k⟩, absurd rfl (ha c)]⟩
  obtain ⟨𝒜, _, hA, hX⟩ := hj.exists_gradedAlgebra hy frame_injective frame_source_ne_target
  have h : IsFrameFibre hℓ hℓ1 hq x 𝒜 y j := ⟨hj, hy, h₁, h₄, h₅, hA, hX⟩
  obtain ⟨I, _, α, hα, hh⟩ := h.exists_finrank_eq (Nat.pos_of_ne_zero hv₀) hx hs
  obtain ⟨a, ha⟩ := h.exists_ne_bot hmono hx hs
  have : Nonempty (Σ v, Fin (d v)) := ⟨⟨v₀, ⟨0, Nat.pos_of_ne_zero hv₀⟩⟩⟩
  have hn : ∀ c, 0 < frameSize d v₀ c := fun c => by
    rcases c with _ | i
    exacts [Nat.pos_of_ne_zero hv₀, i.2.pos]
  have h0 := eq_zero_of_polynomial_frames (by omega) hn α hα hh (h.exists_polynomial hx hs)
    (by rw [h.frameInvariants_zero h1]; simp) (h.modEq_of_ne_bot hξ ha)
  have : FiniteDimensional ℂ (frameInvariants ℓ 𝒜 j ξ a) := by
    have := hj.finiteDimensional hA hX fun c => a c - (frameSize d v₀ c * (ℓ - 1 : ℕ) : ℤ)
    exact Submodule.finiteDimensional_of_le fun w hw => hw.1
  exact ha (Submodule.finrank_eq_zero.1 h0)

end FurtherProofs.QuiverAzumaya

end
