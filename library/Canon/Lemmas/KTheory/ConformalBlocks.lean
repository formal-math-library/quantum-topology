/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.ConformalBlocks
import Canon.Lemmas.FurtherProofs.PushPull.Factor
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle

/-!
# The number of conformal blocks is the Verlinde number

## Main results

* `KTheory.ConjugationTwisting.hasConformalBlocks_iff`: the sections of `O(h)` have one dimension,
  whichever complexification of the group and whichever basic line bundle are taken.
* `KTheory.ConjugationTwisting.conformalBlockDim_eq_number`: it is the Verlinde number.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands LieAlgebra.IsKilling Module QuantumGroup
open scoped Matrix.Norms.L2Operator

variable {n L : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- The compact form is a compact group. -/
theorem LieAlgebra.IsKilling.IsSimplyConnectedCompactForm.compactSpace
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ) :
    CompactSpace G :=
  isCompact_iff_compactSpace.1 (Topology.IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact)

namespace KTheory.ConjugationTwisting

variable [LieAlgebra.IsSimple ℂ L] {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {g : ℕ}
  (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ)
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {N : ℕ} {C : CartanDatum (Fin N)}
  {e : (Σ _ : Unit, Fin N) ≃ ↥b.support} (he : IsFactorDecomposition H b (fun _ => C) e)
  (hint : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot a : H) ∈
    Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype))
  (hX : Surface.IsOfType (analyticPoints X) g 0 0)

include hG he hint hX

/-- The sections of `O(h)` have one dimension, the Verlinde number of the Cartan datum. -/
theorem hasConformalBlocks_iff (h m : ℕ) :
    HasConformalBlocks G X h m ↔ (m : ℂ) = Verlinde.number C h g := by
  have := hG.compactSpace
  constructor
  · rintro ⟨A, _, _, ι, β, ℒ, hι, hℒ, -, rfl⟩
    exact ((FurtherProofs.VerlindeRow.finrank_sections_of_isBasicLineBundle hG he hint hX X
      ⟨Homeomorph.refl _⟩ hι).2 β ℒ hℒ h).2
  · intro hm
    obtain ⟨A, _, _, _, ι, -, β, hι, -, -, ℒ, hℒ, -, -, h'⟩ :=
      FurtherProofs.VerlindeRow.exists_ampleLineBundle G L φ hG H b N C e he hint g _ hX X
        ⟨Homeomorph.refl _⟩
    exact ⟨A, _, _, ι, β, ℒ, hι, hℒ, (h' h).1, Nat.cast_injective ((h' h).2.trans hm.symm)⟩

/-- **The dimension is the Verlinde number.** -/
theorem conformalBlockDim_eq_number (h : ℕ) :
    (conformalBlockDim hG X h : ℂ) = Verlinde.number C h g := by
  have := hG.compactSpace
  have h' := hasConformalBlocks_iff hG he hint hX h
  obtain ⟨A, _, _, _, ι, -, β, hι, -, -, ℒ, hℒ, -, -, hn⟩ :=
    FurtherProofs.VerlindeRow.exists_ampleLineBundle G L φ hG H b N C e he hint g _ hX X
      ⟨Homeomorph.refl _⟩
  have hu : ∃! m, HasConformalBlocks G X h m :=
    ⟨_, (h' _).2 (hn h).2, fun m hm => Nat.cast_injective (((h' m).1 hm).trans (hn h).2.symm)⟩
  rw [conformalBlockDim, dif_pos hu]
  exact (h' _).1 hu.choose_spec.1

end KTheory.ConjugationTwisting
