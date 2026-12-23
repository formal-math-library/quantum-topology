/-
The amplitude of the reversed bordism is the adjoint, in every dimension.
-/
import Canon.Bordism.Dual
import Canon.Lemmas.FiniteGauge.BundleIntegralLinear
import Canon.Lemmas.FiniteGauge.RestrictionIntegral
import Canon.Lemmas.Links2.FiniteGauge.AmplitudeLaws
import Canon.Lemmas.Links2.FiniteGauge.ProductState

/-!
# The amplitude of the reversed bordism

A bordism with the opposite orientation has the same flat bundles and the negatives of its
fundamental cycles, so that its action is the conjugate.  The inner products `⟪Φ u, v⟫` and
`⟪u, Ψ v⟫` for the amplitudes `Φ` and `Ψ` of the two bordisms are the same integral over all flat
bundles on the bordism.

## Main results

* `Published2.FiniteGauge.inner_apply_of_isAmplitude_reverse`: the amplitude of the reversed bordism
  is the adjoint.
* `Published2.FiniteGauge.inner_classAmplitude`: the same for classes of bordisms.
-/

open AlgebraicTopology BordismB CategoryTheory groupCohomology FiniteGauge
open scoped ComplexConjugate InnerProductSpace Manifold

namespace Published2.FiniteGauge

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α} {S S' : ClosedOrientedManifold d}

/-- **The amplitude of the reversed bordism is the adjoint** of the amplitude. -/
theorem inner_apply_of_isAmplitude_reverse {W : BordismB S S'}
    {Φ : StateSpace α hα S →ₗ[ℂ] StateSpace α hα S'}
    {Ψ : StateSpace α hα S' →ₗ[ℂ] StateSpace α hα S} (hΦ : IsAmplitude α hα W Φ)
    (hΨ : IsAmplitude α hα W.reverse Ψ) (u : StateSpace α hα S) (v : StateSpace α hα S') :
    ⟪Φ u, v⟫_ℂ = ⟪u, Ψ v⟫_ℂ := by
  obtain ⟨y, hy⟩ := S.exists_isFundamentalCycle
  obtain ⟨y', hy'⟩ := S'.exists_isFundamentalCycle
  obtain ⟨w, hw, hbd⟩ := W.exists_isFundamentalCycle_boundary_eq hy hy'
  rw [inner_eq_bundleIntegral _ _ hy', inner_eq_bundleIntegral _ _ hy]
  -- the integrand on the bordism
  let F : PathTransport W.carrier G → ℂ := fun ρ =>
    conj ((chainPhase (ρ.cochain α) w : ℂ) * u (ρ.comap W.inEnd) y) * v (ρ.comap W.outEnd) y'
  have hF : ∀ (ρ : PathTransport W.carrier G) (k : W.carrier → G), F (ρ.gauge k) = F ρ := by
    intro ρ k
    have g := amplitude_integrand_gauge_eq_prism_mul hα W u w y y' hy hbd ρ k
    have e1 : (ρ.gauge k).comap W.outEnd = (ρ.comap W.outEnd).gauge (k ∘ W.outEnd) :=
      PathTransport.ext' fun γ => rfl
    change conj ((chainPhase ((ρ.gauge k).cochain α) w : ℂ) *
      u ((ρ.gauge k).comap W.inEnd) y) * v ((ρ.gauge k).comap W.outEnd) y' = _
    rw [g, e1, v.2.2.1 _ _ y' hy', map_mul, ← Circle.coe_inv_eq_conj]
    change _ = conj ((chainPhase (ρ.cochain α) w : ℂ) * u (ρ.comap W.inEnd) y) *
      v (ρ.comap W.outEnd) y'
    have hne : ((chainPhase ((ρ.comap W.outEnd).prism α (k ∘ W.outEnd)) y' : Circle) : ℂ) ≠
        0 := Circle.coe_ne_zero _
    rw [Circle.coe_inv]
    field_simp
  have hL : ∀ τ' : PathTransport S'.carrier G, conj ((Φ u) τ' y') * v τ' y' =
      bundleIntegral (Set.range W.outEnd) {ρ | ρ.comap W.outEnd = τ'} F := by
    intro τ'
    rw [hΦ u τ' w y y' hw hy hy' hbd, conj_bundleIntegral, ← bundleIntegral_mul_const]
    refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
    have hρ' : ρ.comap W.outEnd = τ' := hρ
    change _ = conj ((chainPhase (ρ.cochain α) w : ℂ) * u (ρ.comap W.inEnd) y) *
      v (ρ.comap W.outEnd) y'
    rw [hρ']
  have hbd' : singularChainBoundary W.reverse.carrier (d + 1) (-w) =
      singularChainPush d W.reverse.outEnd y - singularChainPush d W.reverse.inEnd y' := by
    change singularChainBoundary W.carrier (d + 1) (-w) =
      singularChainPush d W.inEnd y - singularChainPush d W.outEnd y'
    rw [map_neg, hbd, neg_sub]
  have hΨ' : ∀ τ : PathTransport S.carrier G, (Ψ v) τ y =
      bundleIntegral (Set.range W.inEnd) {ρ : PathTransport W.carrier G | ρ.comap W.inEnd = τ}
        fun ρ => (chainPhase (ρ.cochain α) (-w) : ℂ) * v (ρ.comap W.outEnd) y' :=
    fun τ => hΨ v τ (-w) y' y (Manifold.IsFundamentalCycle.neg hw) hy' hy hbd'
  have hR : ∀ τ : PathTransport S.carrier G, conj (u τ y) * (Ψ v) τ y =
      bundleIntegral (Set.range W.inEnd) {ρ | ρ.comap W.inEnd = τ} F := by
    intro τ
    rw [hΨ' τ, mul_comm, ← bundleIntegral_mul_const]
    refine bundleIntegral_congr_of_mem _ _ fun ρ hρ => ?_
    have hρ' : ρ.comap W.inEnd = τ := hρ
    change (chainPhase (ρ.cochain α) (-w) : ℂ) * v (ρ.comap W.outEnd) y' * conj (u τ y) =
      conj ((chainPhase (ρ.cochain α) w : ℂ) * u (ρ.comap W.inEnd) y) *
        v (ρ.comap W.outEnd) y'
    rw [hρ', chainPhase_neg_right, Circle.coe_inv_eq_conj, map_mul]
    ring
  simp only [hL, hR]
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) S.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) S'.carrier
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ (d + 1)) W.carrier
  rw [← bundleIntegral_univ_eq_bundleIntegral_bundleIntegral hX W.outEnd
      (fun a b hab => (Prod.ext_iff.1 (W.injective_outCollar hab)).2) F hF,
    ← bundleIntegral_univ_eq_bundleIntegral_bundleIntegral hX W.inEnd
      (fun a b hab => (Prod.ext_iff.1 (W.injective_inCollar hab)).2) F hF]

/-- The amplitude of the reversed class of bordisms is the adjoint of the amplitude. -/
theorem inner_classAmplitude (f : S ⟶ S') (u : StateSpace α hα S) (v : StateSpace α hα S') :
    ⟪classAmplitude α hα f u, v⟫_ℂ = ⟪u, classAmplitude α hα (Hom.reverse f : S' ⟶ S) v⟫_ℂ := by
  induction f using Quotient.inductionOn with
  | _ W =>
    exact inner_apply_of_isAmplitude_reverse (isAmplitude_amplitude α hα W)
      (isAmplitude_amplitude α hα W.reverse) u v

end Published2.FiniteGauge
