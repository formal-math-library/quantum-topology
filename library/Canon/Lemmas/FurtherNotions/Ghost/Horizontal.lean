/-
Covariant constancy for the ghost power, by the projective connection normalised on the subgroup.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection
import Canon.Lemmas.FurtherNotions.Ghost.ConnectionForm

/-!
# Covariant constancy by the projective connection

Along a smooth path of pointed curves the connection form of the ghost vacua in the preferred frame of
a Lagrangian subgroup `L` is `-(1 / 6) ∑ Res (S_L ℓ)`.  So a family of forms is covariantly constant
for the vacua twisted by the power `c / 2` of the ghost vacua exactly when it moves by the twisted
operator, with the term `(c / 12) ∑ Res (S_L ℓ)`.

## Main results

* `FarTopology.ConformalBlocks.isHorizontal_iff`
-/

noncomputable section

open BordismB FurtherNotions
open scoped Manifold

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {m : ℕ} {c : ℝ → PointedCurve S m}
  {l : S.points → Weight N K} {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)}
  {L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1)}

/-- The value of a form at the twisted operator. -/
theorem apply_connectionOperator (Φ : Module.Dual ℂ (StateSpace hN l m))
    (ℓ σ : PointIndex S m → LaurentSeries ℂ) (u : StateSpace hN l m) :
    Φ (connectionOperator hN l ℓ σ u) = Φ (motionOperator hN l ℓ u) -
      centralCharge N K / 2 * (-(1 / 6) * ∑ i, (σ i * ℓ i).coeff (-1)) * Φ u := by
  simp only [connectionOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_add, map_smul, smul_eq_mul]
  ring

/-- **Covariant constancy for the ghost power is the law of the twisted operator.** -/
theorem isHorizontal_iff (hc : PointedCurve.IsSmoothPath c) (hL : S.surface.IsCupLagrangian L) :
    IsHorizontal hN c l Φ L ↔ ∀ t V (ℓ σ : PointIndex S m → LaurentSeries ℂ),
      PointedCurve.IsMotion c t V ℓ → IsNormalisedConnectionAt (c t) σ L →
        ∀ u, HasDerivAt (fun τ => Φ τ u) (Φ t (connectionOperator hN l ℓ σ u)) t := by
  refine ⟨fun h t V ℓ σ hV hσ u => ?_, fun h t V ℓ hV e θ he hθ u => ?_⟩
  · obtain ⟨e, he, hθ⟩ := Ghost.exists_isConnectionForm hc hL hV hσ
    rw [apply_connectionOperator]
    exact h t V ℓ hV e _ he hθ u
  · choose σ hσ using fun i => exists_isProjectiveConnectionSeries (c t).complexStructure hL
      ((c t).insertion.2 i).1 ((c t).insertion.2 i).2.1 ((c t).insertion.2 i).2.2
    rw [hθ.eq hc hL hV hσ he, ← apply_connectionOperator]
    exact h t V ℓ σ hV hσ u

/-- **A covariantly constant section moves by the twisted operator** along every smooth path. -/
theorem hasDerivAt_of_mem_flatSections {Φ : FormFamily hN l} (hL : S.surface.IsCupLagrangian L)
    (hΦ : Φ ∈ flatSections hN l L) (hc : PointedCurve.IsSmoothPath c) {t : ℝ}
    {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y} {ℓ σ : PointIndex S m → LaurentSeries ℂ}
    (hV : PointedCurve.IsMotion c t V ℓ) (hσ : IsNormalisedConnectionAt (c t) σ L)
    (u : StateSpace hN l m) :
    HasDerivAt (fun τ => Φ m (c τ) u) (Φ m (c t) (connectionOperator hN l ℓ σ u)) t :=
  (isHorizontal_iff hc hL).1 (hΦ.2.2 m c hc) t V ℓ σ hV hσ u

end FarTopology.ConformalBlocks

end
