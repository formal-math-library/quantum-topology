/-
The Szegő kernels near a flat bundle with spinors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.NearKernel
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.SeparatingPair

/-!
# Szegő kernels near the theta divisor

Near a flat bundle with spinors the Szegő kernels `S` of the bundles without spinors are singular.
For a separating pair `p`, `q` the inverse of `S p q` is smooth, and so is `S` without its singular
part `S z q * (S p q)⁻¹ * S p w`.

## Main definitions

* `FurtherTheory.Faithful.regularParameters`

## Main results

* `FurtherTheory.Faithful.IsSpinorFamily.exists_isKernelNear`
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
  {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {ρ : E → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S : E → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q : ℂ}

/-- The parameters of a family without spinors. -/
def regularParameters (R : Set E) (ι : E → Γ →* SL(2, ℝ))
    (ρ : E → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) : Set E :=
  {x ∈ R | HasNoSpinor (ι x) (ρ x)}

/-- The Szegő kernels of a family near a bundle with spinors. -/
theorem IsSpinorFamily.exists_isKernelNear (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q)
    (hS : ∀ᶠ x in 𝓝[regularParameters R ι ρ] x₀, IsSzegoKernel (ι x) (ρ x) (S x)) :
    ∃ (m : Γ → E → ℂ → ℂ) (j : Γ → E → ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsKernelNear R (regularParameters R ι ρ) x₀ ι m j p q S ∧
        ∀ x ∈ R, (fun γ => j γ x) = spinorFactor (ι x) (ρ x) := by
  obtain ⟨m, j, hj, hjR⟩ := h.exists_isTwistFamily hfree hpq
  refine ⟨m, j, ⟨hj, sep_subset _ _, ?_, ?_⟩, hjR⟩
  · filter_upwards [hS, self_mem_nhdsWithin] with x hx hxR
    exact hjR x hxR.1 ▸ hx.isDbarKernel.isPoleForm
  · filter_upwards [self_mem_nhdsWithin] with x hxR
    exact hjR x hxR.1 ▸ hxR.2.hasNoForm

end FurtherTheory.Faithful

end
