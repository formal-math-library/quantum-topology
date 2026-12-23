/-
Torsion-free lattices of hyperbolic isometries by their action.
-/
import Canon.Lemmas.Links.Hyperbolic.FiniteOrder
import Canon.Lemmas.Links.Hyperbolic.Lattice
import Canon.Published.Hyperbolic.TorsionFreeLattice

/-!
# The action of a torsion-free lattice

A group of isometries of hyperbolic space is a torsion-free lattice if and only if it acts freely
and properly discontinuously and its orbit space has finite volume.
-/

noncomputable section

open Hyperbolic
open scoped ENNReal

namespace Published.Hyperbolic

variable {n : ℕ}

/-- A group of isometries of hyperbolic space is a torsion-free lattice if and only if it acts
freely and properly discontinuously and a set of finite volume meets each orbit. -/
theorem isTorsionFreeLattice_iff (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) :
    IsTorsionFreeLattice Γ ↔ ProperlyDiscontinuousSMul Γ (HalfSpaceModel n) ∧
      (∀ γ ∈ Γ, ∀ x, γ x = x → γ = 1) ∧
      ∃ D, hyperbolicVolume D < ∞ ∧ ∀ x, ∃ γ ∈ Γ, γ x ∈ D := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hp := (discreteTopology_iff Γ).1 h1
    have hf : ∀ γ ∈ Γ, ∀ x, γ x = x → γ = 1 := fun γ hγ x hx => eq_one_of_apply_eq h3 hγ hx
    exact ⟨hp, hf, exists_hyperbolicVolume_lt_top hf h2⟩
  · rintro ⟨h1, h2, D, hD, hcov⟩
    have hd := (discreteTopology_iff Γ).2 h1
    refine ⟨hd, hasFiniteCovolume_of_hyperbolicVolume_lt_top hD hcov, fun γ hγ ho => ?_⟩
    obtain ⟨x, hx⟩ := exists_apply_eq_of_isOfFinOrder ho
    exact h2 γ hγ x hx

end Published.Hyperbolic

end
