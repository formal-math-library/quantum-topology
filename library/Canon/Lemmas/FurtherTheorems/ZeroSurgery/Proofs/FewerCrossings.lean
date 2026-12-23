/-
Pairs of sheets with fewer crossings.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossingRemoval
import Canon.Bridge.Proofs.Sutured.Hierarchy.ProductRim

/-!
# Pairs of sheets with fewer crossings

A transverse pair of sheets without spheres may have another such pair with the same values on the
edge, with fewer crossings and with no smaller sum of Euler characteristics.  A disc off the edge
that lies on one of the two sheets and ends on the other gives such a pair.

## Main definitions

* `FurtherTheorems.ZeroSurgery.HasFewerCrossings`

## Main results

* `FurtherTheorems.ZeroSurgery.hasFewerCrossings_of_disc`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff
open Canon Canon.Sutured Canon.Sutured.Piece

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ}

/-- Another transverse pair of sheets without spheres has the same values on the edge, fewer
crossings and no smaller sum of Euler characteristics. -/
def HasFewerCrossings (P : Piece N) (φ ψ : N → ℂ) : Prop :=
  ∃ φ' ψ' : N → ℂ, P.IsTransversePair φ' ψ' ∧ SphereFree (P.sheet φ') ∧ SphereFree (P.sheet ψ') ∧
    EqOn φ' φ P.edge ∧ EqOn ψ' ψ P.edge ∧
    eulerCharacteristic ↥(P.sheet φ) + eulerCharacteristic ↥(P.sheet ψ) ≤
      eulerCharacteristic ↥(P.sheet φ') + eulerCharacteristic ↥(P.sheet ψ') ∧
    P.crossings φ' ψ' < P.crossings φ ψ

/-- The number of crossings is symmetric. -/
theorem crossings_comm (P : Piece N) (φ ψ : N → ℂ) : P.crossings φ ψ = P.crossings ψ φ := by
  simp only [crossings, inter_comm]

/-- The condition is symmetric in the two sheets. -/
theorem HasFewerCrossings.symm (h : HasFewerCrossings P φ ψ) : HasFewerCrossings P ψ φ := by
  obtain ⟨φ', ψ', hp, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨ψ', φ', hp.symm, h2, h1, h4, h3, by linarith, by
    rwa [crossings_comm P ψ' φ', crossings_comm P ψ φ]⟩

/-- The second sheet of a transverse pair may be replaced by its conjugate. -/
theorem isTransversePair_conj (hp : P.IsTransversePair φ ψ) :
    P.IsTransversePair φ (starRingEnd ℂ ∘ ψ) where
  isSheet_left := hp.isSheet_left
  isSheet_right := hp.isSheet_right.conj
  regular x hx := by
    rw [sheet_conj_comp] at hx
    exact surjective_mfderiv_clm_comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ))
      (fun v => ⟨(v.1, -v.2), Prod.ext rfl (neg_neg v.2)⟩)
      ((hp.isSheet_left.contMDiff_im.prodMk_space hp.isSheet_right.contMDiff_im
        x).mdifferentiableAt (by simp)) (hp.regular x hx)
  transverse x hx := by
    rw [rim_conj_comp] at hx
    exact surjective_mfderiv_clm_comp
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)).prodMap
        (ContinuousLinearMap.id ℝ ℝ))
      (fun v => ⟨((v.1.1, -v.1.2), v.2), Prod.ext (Prod.ext rfl (neg_neg v.1.2)) rfl⟩)
      (((hp.isSheet_left.contMDiff_im.prodMk_space hp.isSheet_right.contMDiff_im).prodMk_space
        P.isCompactSide.contMDiff x).mdifferentiableAt (by simp)) (hp.transverse x hx)

/-- A pair with fewer crossings than the one with a conjugate gives one for the pair itself. -/
theorem HasFewerCrossings.of_conj (h : HasFewerCrossings P φ (starRingEnd ℂ ∘ ψ)) :
    HasFewerCrossings P φ ψ := by
  obtain ⟨φ', ψ', hp, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨φ', starRingEnd ℂ ∘ ψ', isTransversePair_conj hp, h1, by rwa [sheet_conj_comp], h3,
    fun x hx => by simp [h4 hx], ?_, ?_⟩
  · rwa [sheet_conj_comp] at h5 ⊢
  · simpa only [crossings, sheet_conj_comp] using h6

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **A disc on one of two sheets with its rim on the other** gives a pair with fewer crossings. -/
theorem hasFewerCrossings_of_disc (hN : IsOrientableManifold 3 N)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hp : P.IsTransversePair φ ψ)
    (hφ : SphereFree (P.sheet φ)) (hψ : SphereFree (P.sheet ψ)) {g : ℂ → N} (hg : IsDiscMap g)
    (hgP : MapsTo g (closedBall 0 1) {x | 0 < P.height x})
    (hrim : MapsTo g (sphere 0 1) (P.sheet φ ∩ P.sheet ψ))
    (h : MapsTo g (closedBall 0 1) (P.sheet φ) ∨ MapsTo g (closedBall 0 1) (P.sheet ψ)) :
    HasFewerCrossings P φ ψ := by
  have key : ∀ {φ ψ : N → ℂ}, P.IsTransversePair φ ψ → SphereFree (P.sheet φ) →
      SphereFree (P.sheet ψ) → MapsTo g (sphere 0 1) (P.sheet φ) →
      MapsTo g (closedBall 0 1) (P.sheet ψ) → HasFewerCrossings P φ ψ := by
    intro φ ψ hp hφ hψ h1 h2
    obtain ⟨φ', d, hp', hfree, hχ, hlt, hedge, -⟩ :=
      hp.exists_compressed_of_crossing hN hB hφ hg hgP h2 h1
    exact ⟨φ', ψ, hp', hfree, hψ, hedge, fun _ _ => rfl, by linarith, hlt⟩
  rcases h with h | h
  · exact (key hp.symm hψ hφ (fun z hz => (hrim hz).2) h).symm
  · exact key hp hφ hψ (fun z hz => (hrim hz).1) h

end FurtherTheorems.ZeroSurgery

end
