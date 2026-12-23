/-
The holonomy representation of a monodromy: discreteness and parabolic elements.
-/
import Canon.Lemmas.Hyperbolic.CommutingParabolic
import Canon.Lemmas.Hyperbolic.FibreMonodromyPower

/-!
# Parabolic elements of the holonomy of a monodromy

The holonomy representation of a homeomorphism of a surface is injective with values in a group
acting freely and properly discontinuously on hyperbolic space. The monodromy acts on it by a
conjugation, and a class that some iterate of the monodromy carries to itself or to its inverse,
as the class of a loop round a puncture, has parabolic holonomy.

* `Hyperbolic.IsFibreHolonomy.exists_discrete_group`.
* `Hyperbolic.IsFibreHolonomy.isParabolic_of_periodic_class`.
-/

open Filter Topology Metric
open scoped Manifold MatrixGroups

noncomputable section

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {φ : S ≃ₜ S} {x₀ : S}
  {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- A holonomy representation is injective, with values in a group of orientation preserving
isometries that acts freely and properly discontinuously. -/
theorem IsFibreHolonomy.exists_discrete_group (h : IsFibreHolonomy o φ r) :
    Function.Injective r ∧ ∃ Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      Γ ≤ orientationPreserving ∧ (∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1) ∧
      (∀ (c : UpperHalfSpace) (s : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ Γ ∧ (g '' closedBall c s ∩ closedBall c s).Nonempty}.Finite) ∧
      ∀ c, pslIsometry (r c) ∈ Γ := by
  obtain ⟨K, hK, q₀, hr⟩ := h
  exact ⟨hr.injective, K.Γ, hK.1, K.free, K.properlyDiscontinuous, hr.pslIsometry_mem⟩

/-- A class that some positive iterate of the monodromy, read at the base point along a path,
carries to a conjugate of itself or of its inverse has parabolic holonomy. -/
theorem IsFibreHolonomy.isParabolic_of_periodic_class (hr : IsFibreHolonomy o φ r)
    (δ : Path (φ x₀) x₀) {g h : FundamentalGroup S x₀} (hg : g ≠ 1) {k : ℕ} (hk : 0 < k)
    (hper : (fun c => FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.map (φ : C(S, S)) x₀ c))^[k] g = h * g * h⁻¹ ∨
      (fun c => FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.map (φ : C(S, S)) x₀ c))^[k] g = h * g⁻¹ * h⁻¹)
    {M : SL(2, ℂ)} (hM : (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r g) :
    (Matrix.SpecialLinearGroup.toGL M).IsParabolic := by
  obtain ⟨K, hK, q₀, hq⟩ := hr
  obtain ⟨A, hA, hψ, hAr⟩ := hq.exists_monodromy_conj_infinite hK.1 δ
  exact Hyperbolic.isParabolic_of_periodic_class hK.1 K.free K.properlyDiscontinuous
    hq.pslIsometry_mem hq.injective hA hψ hAr hg hk hper hM

end Hyperbolic

end
