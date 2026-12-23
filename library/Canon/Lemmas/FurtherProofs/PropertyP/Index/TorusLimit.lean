/-
Connections of finite energy on torus ends tend to a connection on the tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.BoundedGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ExpLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Index.FlatModelIndex

/-!
# Limits on the torus ends

A connection of finite energy, which is anti-self-dual on the torus ends of a framed four-manifold,
has a transform which tends exponentially to a connection on the tori with a trivialisation.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_hasExpLimit`: the limit.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

open TorusSlices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [CommGroup G] [MulAction G M] {κ : Type}
  [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G} {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {j : OpenPartialHomeomorph (ℝ × TorusSlices Φ) M} {A : Fin 4 → M → ℍ[ℝ]}

/-- **The limit on the torus ends.** -/
theorem IsTorusTime.exists_hasExpLimit (h : IsTorusTime τ Φ) (ht : IsTwist e q)
    (hq : HasNoInvariants q) (hj : IsProductEnd G (frame Φ) e τ (turn Φ) j)
    (hjt : ∀ p, j p = tube Φ p) (hA : IsConnection I q A)
    (hE : Integrable (energyDensity he A) (frameVolume e))
    (hA0 : ∃ R, ∀ x, R ≤ τ x → ∀ i, selfDualCurvature he A i x = 0) :
    ∃ β T, IsConnection (𝓡 3) q β ∧ IsTrivialisation (𝓡 3) (frame Φ) q β univ T ∧
      ∃ g ∈ gaugeGroup I q, (∀ x, τ x ≤ 0 → g x = 1) ∧
        HasExpLimit τ (turn Φ) j (gaugeTransform e g A) β := by
  obtain ⟨σ, v, B, hB, g, hg, hg1, t₀, C, r, hr, hgB⟩ := h.exists_isFlatModel_exp ht hq hA hE hA0
  have hβ := isConnection_flatSlice hB.isSignedGauge ht.ne_zero
  refine ⟨_, _, hβ, isTrivialisation_flatSlice hB.isSignedGauge ht.ne_zero, g, hg, hg1,
    hj.hasExpLimit (K := C) (T := max t₀ 1) (fun i => (hA.gaugeTransform ht he hg i).1.continuous)
      (fun l => (hβ l).1.continuous) hr fun x hx i => ?_⟩
  rw [← hB.apply_eq_sum ht.ne_zero hj hjt ((le_max_right _ _).trans hx)]
  exact hgB x ((le_max_left _ _).trans hx) i

end FurtherProofs.PropertyP
