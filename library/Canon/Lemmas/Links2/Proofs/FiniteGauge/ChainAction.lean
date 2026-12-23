import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.FiniteGauge.BoundaryAction

/-!
# The defining property of the action of a chain

The predicate `FiniteGauge.PrincipalBundleB.IsChainAction`, the rule of a unitary map between the
lines of a principal bundle over the two ends, singles out the official exponentiated action
`FiniteGauge.PrincipalBundleB.chainAction`.

## Main results

* `Published2.Links.FiniteGauge.isChainAction_iff`
-/

universe v

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

variable {Γ : Type v} [Group Γ] {X : Type} [TopologicalSpace X]
  {Y₀ Y₁ : BordismB.ClosedOrientedManifold 2} {ι₀ : C(Y₀.carrier, X)} {ι₁ : C(Y₁.carrier, X)}
  {y₀ : BordismB.FundamentalCycle Y₀} {y₁ : BordismB.FundamentalCycle Y₁}

/-- **The action of a chain.**  For closed oriented surfaces with fundamental cycles, a `3`-cocycle
and a chain between the images of the two cycles, a unitary map between the lines of a bundle over
the two ends has the rule `IsChainAction` exactly when it is the official action. -/
theorem isChainAction_iff (P : PrincipalBundleB Γ X) {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω)
    (z : AlgebraicTopology.ChainBetween (y₀.push ι₀) (y₁.push ι₁))
    (A : (lineBundle ω hω y₀).obj (P.pullback ι₀) ≃ₗᵢ[ℂ]
      (lineBundle ω hω y₁).obj (P.pullback ι₁)) :
    P.IsChainAction ω hω z A ↔ P.chainAction ω hω z = A.toLinearEquiv.toLinearMap := by
  obtain ⟨B, hB, h'⟩ := P.exists_isChainAction_chainAction_eq (fun _ => Y₀.exists_boundary_eq)
    (fun _ => Y₁.exists_boundary_eq) hω z
  constructor
  · intro h
    rw [h.eq hB]
    exact h'
  · intro h
    have hAB : A = B := LinearIsometryEquiv.ext fun l => LinearMap.congr_fun (h.symm.trans h') l
    rwa [hAB]

end Published2.Links.FiniteGauge
