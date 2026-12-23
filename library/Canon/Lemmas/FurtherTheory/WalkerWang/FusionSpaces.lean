/-
The intertwiners between sectors along the boundary of a Walker–Wang model are the fusion spaces.
-/
import Canon.HigherFusion.WalkerWang.Sector

/-!
# The fusion spaces of sectors along the boundary

Sectors that realise a fusion theory come with intertwiners `e a b c ψ` from the sector `c` to the
product of `a` and `b`, one for each basis vector `ψ` of the fusion space. These are a basis of all
intertwiners, so that the fusion space is the space of intertwiners and its dimension is the fusion
multiplicity.

## Main results

* `HigherFusion.WalkerWang.IsSectorCoordinates.isIntertwiner_iff`: an element is an intertwiner from
  `c` to the product of `a` and `b` if and only if it is a combination of the `e a b c ψ`, in just
  one way.
-/

namespace HigherFusion.WalkerWang

open Quantum.Lattice

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (localDim T) ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ₀ : ℝ}

/-- An intertwiner from `ρ` to `τ` followed by the adjoint of one from `σ` to `τ` is an intertwiner
from `ρ` to `σ`. -/
theorem IsIntertwiner.star_mul {ρ σ τ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀}
    {s t : auxiliaryAlgebra hι π θ₀} (hs : IsIntertwiner hι π σ τ s)
    (ht : IsIntertwiner hι π ρ τ t) : IsIntertwiner hι π ρ σ (star s * t) := fun x => by
  have h : star s * τ x = σ x * star s := by
    have h1 := congrArg star (hs (star x))
    rw [StarMul.star_mul, StarMul.star_mul, map_star, map_star, star_star, star_star] at h1
    exact h1.symm
  rw [mul_assoc, ht x, ← mul_assoc, h, mul_assoc]

/-- **The fusion spaces are the spaces of intertwiners.** The intertwiners from the sector `c` to
the product of the sectors `a` and `b` are the combinations of the `e a b c ψ`, each of them in
exactly one way. -/
theorem IsSectorCoordinates.isIntertwiner_iff {ccw : Bool}
    {R : ∀ a b c, Matrix (T.V a b c) (T.V b a c) ℂ}
    {ρ : M → (auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀)}
    {e : ∀ a b c : M, T.V a b c → auxiliaryAlgebra hι π θ₀} {ε : M → M → auxiliaryAlgebra hι π θ₀}
    (h : IsSectorCoordinates hι π ccw R ρ e ε) {a b c : M} {t : auxiliaryAlgebra hι π θ₀} :
    IsIntertwiner hι π (ρ c) ((ρ a).comp (ρ b)) t ↔
      ∃! z : T.V a b c → ℂ, ∑ ψ, z ψ • e a b c ψ = t := by
  -- the coefficient of a basis vector
  have key : ∀ (z : T.V a b c → ℂ) ψ,
      star (e a b c ψ) * ∑ ψ', z ψ' • e a b c ψ' = z ψ • (1 : auxiliaryAlgebra hι π θ₀) := by
    intro z ψ
    simp [Finset.mul_sum, h.orthonormal]
  refine ⟨fun ht => ?_, ?_⟩
  · choose z hz using fun ψ => h.irreducible c _ ((h.isIntertwiner a b c ψ).star_mul ht)
    refine ⟨z, ?_, fun w hw => funext fun ψ => ?_⟩
    · have hc : ∀ d ≠ c, ∑ ψ, e a b d ψ * star (e a b d ψ) * t = 0 := fun d hd =>
        Finset.sum_eq_zero fun ψ _ => by
          rw [mul_assoc, h.inequivalent c d _ hd.symm ((h.isIntertwiner a b d ψ).star_mul ht),
            mul_zero]
      have h1 := congrArg (· * t) (h.complete a b)
      simp only [Finset.sum_mul, one_mul] at h1
      rw [Fintype.sum_eq_single c hc] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun ψ _ => by rw [mul_assoc, hz, mul_smul_comm, mul_one]
    · have := h.one_ne_zero
      refine smul_left_injective ℂ this ?_
      exact (key w ψ).symm.trans ((congrArg _ hw).trans (hz ψ))
  · rintro ⟨z, rfl, -⟩ x
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun ψ _ => congrArg _ (h.isIntertwiner a b c ψ x)

end HigherFusion.WalkerWang
