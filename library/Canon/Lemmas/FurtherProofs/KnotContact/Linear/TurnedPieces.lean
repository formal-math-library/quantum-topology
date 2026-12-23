/-
Turned regular discs of a cobordism as framed pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FramedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedCobordism

/-!
# Turned discs as framed pieces

A regular disc of a cobordism, turned about such that a negative puncture goes to infinity, is a
framed piece of gluing.

## Main results

* `KnotContact.Cobordism.exists_markedDisc_turn`
-/

open Set

noncomputable section

namespace KnotContact

open Compactness (Target punctured)
open Gluing (MarkedDisc endWeight)
open LinkCoordinates (turnedPoint)

/-- **Turned regular discs** of a cobordism are framed pieces. -/
theorem Cobordism.exists_markedDisc_turn {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {k : ℕ}
    {x : Fin (k + 1) → ℝ} {u : ℂ → Phase} (hC : C.IsShort) (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {a : LinkChord K₁ p₁}
    {c : Fin (k + 1) → LinkChord K₀ p₀}
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      fun i => (c i).cylinder false)
    (hreg : (C.target.problem x u (a.radial J₁)).IsRegular) {n : ℕ}
    (hn : (n : ℤ) = a.degree + 2 - ∑ i, ((c i).degree : ℤ)) {N : Phase → Phase}
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) {𝒯 : Set Target} {T : Target}
    (hT : T ∈ 𝒯) (hJ : EqOn T.acs C.acs punctured) :
    let y := turnedPoint x
    let v : ℂ → Phase := fun z => u (x 0 - z⁻¹)
    ∃ (ρ : ℝ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)),
      (∀ j, ∀ z ∈ (f j).support, ∀ i, 2 * FramedTarget.cutoffRadius y < ‖z - y i‖) ∧
      (C.target.problem y v ((c 0).radial J₀)).IsFramedBy (fun j ξ => (f j).sum fun z ℓ =>
        ℓ ((complexFrame C.acs (v z)).inverse (C.target.frame (v z) (ξ z)))) ∧
      let L := conormalCone K₀ ∪ fibreCone p₀
      let E : MarkedDisc (k + 1) n := ⟨T, y, v, ρ, f⟩
      E.IsSpread ∧ ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
        (∃ m C M, E.closedPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ δ)) ∧
          ∃ m C M, E.openPiece.IsFramed 𝒯 L N m C M (endWeight E.marks δ 0) := by
  intro y v
  have hp := h₀.notMem
  replace hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
    fun i => C.endCylinder (.inl (c i)) := hu
  have he := hasInvariantEnds_turn hC hJ₀ hJ₁ hu rfl hp
  obtain ⟨n', ρ, f, hn', h1⟩ := Cobordism.exists_markedDisc hC hJ₀ hJ₁ hp (isDisc_turn hu) he
    (hasIndex_turn hC hJ₀ hJ₁ hu rfl h₀ h₁) ((isRegular_turn_iff hC hJ₀ hJ₁ hu rfl hp).2 hreg) hN hT
    hJ
  obtain rfl : n' = n := by
    have h2 : (n' : ℤ) = n := by
      rw [hn', hn]
      simp [sub_eq_add_neg]
    exact_mod_cast h2
  exact ⟨ρ, f, h1⟩

end KnotContact

end
