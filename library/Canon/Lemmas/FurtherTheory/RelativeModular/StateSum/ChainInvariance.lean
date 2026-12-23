/-
Invariants of admissible colourings along chains of H-moves.
-/
import Canon.RelativeModular.Spherical.StateSum
import Canon.SpineCalculus.HMoves

/-!
# Invariants along chains of H-moves

A number attached to the admissible colourings of H-triangulations that does not change within
one class, and that agrees for some pair of colourings of a class across every step, is the same
for all H-triangulations connected by H-moves.

## Main results

* `SpineCalculus.eq_of_isHMoveConnected`: the number along a chain.
-/

open TuraevViro

namespace SpineCalculus

universe w₁ w

variable {M : Type*} [TopologicalSpace M] {G : Type w₁} [AddCommGroup G] {X : Set G} {k : Type w}
  {L : Set M}

/-- A number on admissible colourings that is independent of the colouring in its class and is
kept by every step is the same at both ends of a chain of H-moves. -/
theorem eq_of_isHMoveConnected
    (V : ∀ {L' : Set M} (H : HTriangulation M L'), H.Colouring G → k)
    (φ : FirstCohomologyClass M G)
    (hgauge : ∀ {L' : Set M} (H : HTriangulation M L') (Φ Φ' : H.Colouring G),
      Knot.AmbientIsotopic L L' → Φ.IsAdmissible X → Φ'.IsAdmissible X →
        Φ.Represents φ → Φ'.Represents φ → V H Φ = V H Φ')
    (hstep : ∀ Y Z : Σ L' : Set M, HTriangulation M L', IsHStep L Y Z →
      ∃ (Φ : Y.2.Colouring G) (Φ' : Z.2.Colouring G), Φ.IsAdmissible X ∧ Φ'.IsAdmissible X ∧
        Φ.Represents φ ∧ Φ'.Represents φ ∧ V Y.2 Φ = V Z.2 Φ')
    {L₁ L₂ : Set M} {H₁ : HTriangulation M L₁} {H₂ : HTriangulation M L₂}
    (h : IsHMoveConnected L H₁ H₂) {Φ₁ : H₁.Colouring G} {Φ₂ : H₂.Colouring G}
    (h₁ : Φ₁.IsAdmissible X) (h₂ : Φ₂.IsAdmissible X) (r₁ : Φ₁.Represents φ)
    (r₂ : Φ₂.Represents φ) : V H₁ Φ₁ = V H₂ Φ₂ := by
  obtain ⟨⟨hL₁, hL₂⟩, hc⟩ := h
  revert Φ₁ Φ₂
  suffices key : ∀ Y Z : Σ L' : Set M, HTriangulation M L', Relation.ReflTransGen (IsHStep L) Y Z →
      Knot.AmbientIsotopic L Y.1 → ∀ (Φ : Y.2.Colouring G) (Φ' : Z.2.Colouring G),
        Φ.IsAdmissible X → Φ'.IsAdmissible X → Φ.Represents φ → Φ'.Represents φ →
          V Y.2 Φ = V Z.2 Φ' by
    intro Φ₁ Φ₂ h₁ h₂ r₁ r₂
    exact key _ _ hc hL₁ Φ₁ Φ₂ h₁ h₂ r₁ r₂
  intro Y Z hYZ hY
  induction hYZ with
  | refl => exact fun Φ Φ' ha ha' hr hr' => hgauge Y.2 Φ Φ' hY ha ha' hr hr'
  | @tail U Z _ hUZ ih =>
    intro Φ Φ' ha ha' hr hr'
    obtain ⟨Ψ, Ψ', hb, hb', hs, hs', heq⟩ := hstep U Z hUZ
    exact ((ih Φ Ψ ha hb hr hs).trans heq).trans (hgauge Z.2 Ψ' Φ' hUZ.1.2 hb' ha' hs' hr')

end SpineCalculus
