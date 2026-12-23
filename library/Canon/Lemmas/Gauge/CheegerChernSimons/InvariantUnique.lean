/-
The flat connections of a representation of a compact three-manifold have one value.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.BoundaryIntegrality
import Canon.Lemmas.Gauge.CheegerChernSimons.BoundaryReduction
import Canon.Lemmas.Gauge.CheegerChernSimons.FlatConnectionValue
import Canon.Lemmas.Gauge.CheegerChernSimons.Transport
import Canon.Lemmas.Gauge.ChernSimons.GaugeInteger
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.SmoothLoopRepresentative

/-!
# Uniqueness of the Cheeger–Chern–Simons value

On a closed three-manifold gauge equivalent flat connections have one Cheeger–Chern–Simons value,
which is the independence of the section, and on a compact one, with or without boundary, the flat
connections of a boundary-unipotent representation have one value in `ℂ / 4π² ℤ`: a change of
section can be made constant along the boundary, where its cubic integral is integral.

## Main results

* `Gauge.cheegerChernSimons_eq_of_carries`: independence of the section.
* `Gauge.IsFlatConnectionValue.eq_of_compactSpace`: the value is unique.
-/

open scoped Manifold ContDiff Real Matrix.Norms.L2Operator
open Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

universe u

section Boundaryless

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- **Independence of the section.**  Flat connections of a closed three-manifold related by a
gauge transformation have the same Cheeger–Chern–Simons value. -/
theorem cheegerChernSimons_eq_of_carries (o : Manifold.Orientation (𝓡 3) N)
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (hG : G ≤ specialLinearMker n)
    {A A' : Connection (𝓡 3) N G} (hA : A.IsFlat) (hA' : A'.IsFlat)
    {g : GaugeTransformation (𝓡 3) N G} (hg : g.Carries A A') :
    cheegerChernSimons o A' = cheegerChernSimons o A := by
  obtain ⟨d, hd⟩ := exists_int_chernSimons_of_carries hG o hA hA' g hg
  refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨d, ?_⟩)
  rw [hd, zsmul_eq_mul]
  ring

end Boundaryless

section Transport

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {A : Connection (𝓡∂ 3) M (specialLinearMker n)}

/-- A holonomy representation, given on smooth loops, is that of the transport on every class. -/
theorem IsUnitTransport.holonomyHom_eq_hasHolonomy
    {τ : PathTransport M (Matrix (Fin n) (Fin n) ℂ)ˣ} (hA : A.IsFlat) (hτ : IsUnitTransport A τ)
    {x₀ : M} {σ : FundamentalGroup M x₀ →* specialLinearMker n} (hσ : A.HasHolonomy x₀ σ)
    (p : FundamentalGroup M x₀) :
    (σ p : Matrix (Fin n) (Fin n) ℂ) = (τ.holonomyHom x₀ p : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
  obtain ⟨δ, hδ, rfl⟩ := Manifold.exists_contMDiffOn_loop_homotopic (I := 𝓡∂ 3) p
  rw [PathTransport.holonomyHom_mk]
  exact hτ.coe_eq_of_hasHolonomy (exists_isUnitPrimitiveOn A hA) hσ δ hδ

end Transport

section Compact

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- **The value is unique mod `4π²`:** the flat connections of a boundary-unipotent representation
of a compact connected three-manifold, with or without boundary, have the same value. -/
theorem IsFlatConnectionValue.eq_of_compactSpace [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ}
    {v v' : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)}
    (h : IsFlatConnectionValue o ρ v) (h' : IsFlatConnectionValue o ρ v') :
    v = v' := by
  obtain ⟨-, A, σ, P, hA, hu, hσ, hP, rfl⟩ := h
  obtain ⟨-, A', σ', P', hA', hu', hσ', hP', rfl⟩ := h'
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨τ, hτ⟩ := exists_isUnitTransport A hA
  obtain ⟨τ', hτ'⟩ := exists_isUnitTransport A' hA'
  set Q := P' * P⁻¹
  have hQ : ∀ p, (σ' p : Matrix (Fin n) (Fin n) ℂ) = Q.1 * σ p * (Q⁻¹).1 := fun p => by
    rw [hP, hP', ← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg Subtype.val (by simp [Q, mul_inv_rev, mul_assoc]; rfl)
  obtain ⟨g, hg⟩ := hτ.exists_carries_of_conj hA hA' hτ' x₀
    (Matrix.SpecialLinearGroup.toGL Q⁻¹) (Q⁻¹).2 fun p => Units.ext (by
      rw [← hτ'.holonomyHom_eq_hasHolonomy hA' hσ' p, hQ p,
        hτ.holonomyHom_eq_hasHolonomy hA hσ p, Units.val_mul, Units.val_mul, ← map_inv, inv_inv]
      rfl)
  obtain ⟨g₁, hg₁, he⟩ := exists_cubicIntegral_eq_add_of_carries o hA hA' hu hu' hg
  obtain ⟨k, hk⟩ := exists_int_cubicIntegral_of_isConstantAlongBoundary o hg₁
  rw [hA.cheegerChernSimons_eq, hA'.cheegerChernSimons_eq]
  refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩)
  rw [he, hk, zsmul_eq_mul]
  ring

end Compact

end Gauge

end
