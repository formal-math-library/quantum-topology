/-
The irreducible critical classes on the Poincaré sphere.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Grade
import Canon.Lemmas.GaugeAnalysis.FiniteGroupClasses
import Canon.Lemmas.Gauge.Holonomy.Existence
import Canon.Lemmas.Manifold3.SphereCover
import Canon.Lemmas.FurtherNotions.PoincareClasses.Icosahedral

/-!
# Two irreducible critical classes

Where the critical points are the flat connections, the irreducible critical classes are the
conjugacy classes of the homomorphisms of the fundamental group to `SU(2)` whose image is not
abelian.  On the Poincaré sphere there are two of them.

## Main results

* `FurtherNotions.PoincareClasses.card_irreducibleCriticalClass`: the number of classes.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Poincare

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.PoincareClasses

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {P : PerturbationFamily e} {π : P.Element}

/-- Two classes of homomorphisms give two critical classes. -/
theorem card_eq_two (x₀ : M)
    (hcrit : ∀ A, A ∈ criticalSet P π ↔ IsConnection A ∧ starCurvature e A = 0)
    {ρ σ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ∃ g h, ¬Commute (ρ g) (ρ h)) (hσ : ∃ g h, ¬Commute (σ g) (σ h))
    (hne : ¬∃ c, ∀ g, σ g = c⁻¹ * ρ g * c)
    (hall : ∀ τ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ,
      (∃ g h, ¬Commute (τ g) (τ h)) →
        (∃ c, ∀ g, τ g = c⁻¹ * ρ g * c) ∨ ∃ c, ∀ g, τ g = c⁻¹ * σ g * c) :
    Nat.card (IrreducibleCriticalClass P π) = 2 := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hpoint : ∀ τ : FundamentalGroup M x₀ →* specialUnitaryGroup (Fin 2) ℂ,
      (∃ g h, ¬Commute (τ g) (τ h)) → ∃ (B : IrreducibleCriticalPoint P π)
        (T : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)),
        Gauge.IsTransport (gaugeConnection e B.2.1.1) T ∧ T.holonomyHom x₀ = τ := fun τ hτ => by
    obtain ⟨C, T, hC, hT, rfl⟩ := Gauge.exists_isFlat_holonomyHom_eq (I := 𝓡 3) (by simp) x₀ τ
    obtain ⟨A, hA, rfl⟩ := exists_gaugeConnection_eq e C
    exact ⟨⟨A, (hcrit A).2 ⟨hA, (isFlat_gaugeConnection_iff hA).1 hC⟩,
      (isIrreducible_gaugeConnection_iff hA).1 ((hT.isIrreducible_iff hC x₀).2 hτ)⟩, T, hT, rfl⟩
  have hflat : ∀ B : IrreducibleCriticalPoint P π, (gaugeConnection e B.2.1.1).IsFlat := fun B =>
    (isFlat_gaugeConnection_iff B.2.1.1).2 ((hcrit _).1 B.2.1).2
  have heq : ∀ (B B' : IrreducibleCriticalPoint P π)
      (T T' : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)),
      Gauge.IsTransport (gaugeConnection e B.2.1.1) T →
      Gauge.IsTransport (gaugeConnection e B'.2.1.1) T' →
      (IrreducibleCriticalClass.mk B = IrreducibleCriticalClass.mk B' ↔
        ∃ c, ∀ g, T'.holonomyHom x₀ g = c⁻¹ * T.holonomyHom x₀ g * c) := fun B B' T T' hT hT' => by
    rw [← hT.gaugeEquivalent_iff (hflat B) (hflat B') hT' x₀,
      gaugeEquivalent_gaugeConnection_iff B.2.1.1 B'.2.1.1]
    exact ⟨exists_gauge_of_mk_eq P π, fun h => Subtype.ext (Quot.sound h)⟩
  obtain ⟨B, T, hT, rfl⟩ := hpoint ρ hρ
  obtain ⟨B', T', hT', rfl⟩ := hpoint σ hσ
  refine Nat.card_eq_two_iff.2 ⟨.mk B, .mk B', fun h => hne ((heq _ _ _ _ hT hT').1 h),
    Set.eq_univ_of_forall fun c => ?_⟩
  obtain ⟨_, B₀, rfl⟩ := c
  obtain ⟨T₀, hT₀⟩ := Gauge.exists_isTransport _ (hflat B₀)
  refine (hall _ ((hT₀.isIrreducible_iff (hflat B₀) x₀).1
    ((isIrreducible_gaugeConnection_iff B₀.2.1.1).2 B₀.2.2))).imp (fun h => ?_) fun h => ?_
  · exact ((heq _ _ _ _ hT hT₀).2 h).symm
  · exact ((heq _ _ _ _ hT' hT₀).2 h).symm

/-- **The Poincaré sphere has two irreducible critical classes** without a perturbation. -/
theorem card_irreducibleCriticalClass
    {e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral)}
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    {P : PerturbationFamily e} {π : P.Element}
    (hcrit : ∀ A, A ∈ criticalSet P π ↔ IsConnection A ∧ starCurvature e A = 0) :
    Nat.card (IrreducibleCriticalClass P π) = 2 := by
  obtain ⟨x₀⟩ : Nonempty (Manifold3.SphereQuotient Quaternion.binaryIcosahedral) := inferInstance
  obtain ⟨φ⟩ := Manifold3.SphereQuotient.nonempty_fundamentalGroup_mulEquiv
    Quaternion.binaryIcosahedral x₀
  obtain ⟨ρ, σ, ⟨g, h, hρ⟩, ⟨g', h', hσ⟩, hne, hall⟩ := exists_two_homs
  refine card_eq_two x₀ hcrit (ρ := ρ.comp φ.toMonoidHom) (σ := σ.comp φ.toMonoidHom)
    ⟨φ.symm g, φ.symm h, by simpa⟩ ⟨φ.symm g', φ.symm h', by simpa⟩
    (fun ⟨c, hc⟩ => hne ⟨c, fun g => by simpa using hc (φ.symm g)⟩) fun τ ⟨a, b, hτ⟩ => ?_
  refine (hall (τ.comp φ.symm.toMonoidHom) ⟨φ a, φ b, by simpa⟩).imp
    (fun ⟨c, hc⟩ => ⟨c, fun g => ?_⟩) fun ⟨c, hc⟩ => ⟨c, fun g => ?_⟩ <;> simpa using hc (φ g)

end FurtherNotions.PoincareClasses

end
