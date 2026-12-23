/-
A sheet turned a little to cross another one transversally.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.GenericTurn
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SmallTurn

/-!
# A pair of sheets turned a little

Two sheets cross transversally after a small turn of the second by a given function and a generic
constant.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_turnedPair`
-/

noncomputable section

open Set Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **Turning a pair.** The second of two sheets is turned by every small multiple of a given
function and a generic smaller constant, so that the sheets cross transversally. -/
theorem exists_turnedPair {P : Piece N} {φ ψ : N → ℂ} {S : N → ℝ} (hφ : P.IsSheet φ)
    (hψ : P.IsSheet ψ) (hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S) :
    ∃ ζ₀ > (0 : ℝ), ∀ ζ ∈ Ioo 0 ζ₀, ∀ ε > (0 : ℝ), ∃ η ∈ Ioo 0 ε, ∃ ψ' : N → ℂ,
      P.IsTransversePair φ ψ' ∧ Nonempty (P.sheet ψ ≃ₜ P.sheet ψ') ∧
        ∀ x, ψ' x = ψ x * (Circle.exp (-(2 * π * (ζ * S x + η))) : ℂ) := by
  obtain ⟨ζ₀, hζ₀, H, -, -, hturn⟩ := exists_smallTurn (V := ℝ) (S := fun p => -(p.2 * S p.1)) hψ
    (contMDiff_snd.mul (hS.comp contMDiff_fst)).neg fun x => by simp
  refine ⟨ζ₀, hζ₀, fun ζ hζ ε hε => ?_⟩
  obtain ⟨h1, -, e, -⟩ := hturn ⟨ζ, by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hζ.1.le]; exact hζ.2⟩
  obtain ⟨η, hη, hp, ⟨e'⟩⟩ := exists_isTransversePair_turnedMap h1 hφ hε
  refine ⟨η, hη, _, hp.symm, ⟨e.trans e'⟩, fun x => ?_⟩
  rw [turnedMap, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  ring_nf

end FurtherTheorems.ZeroSurgery

end
