/-
On manifolds with torus ends the covariant derivative bounds twisted functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.EndGap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.FarGap

/-!
# The gap on manifolds with torus ends

On a framed four-manifold with torus ends which is connected up to its group and whose twist has no
invariants, the covariant derivative of a connection with small curvature on the ends bounds twisted
functions in `L²`.  The constant only depends on the time after which the curvature is small.

## Main results

* `FurtherProofs.PropertyP.IsEndSystem.exists_hasGap`: connections with small curvature.
* `FurtherProofs.PropertyP.IsEndSystem.exists_hasGap_of_integrable`: connections of finite energy
  which are anti-self-dual far out.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- **The gap**, with one constant for all connections with small curvature after the time `R`. -/
theorem IsEndSystem.exists_hasGap [Finite G] [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    [Nonempty κ] (h : IsEndSystem τ Φ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hq : HasNoInvariants q) :
    ∃ m : ℝ, 0 < m ∧ ∀ R : ℝ, ∃ C : ℝ≥0, ∀ A : Fin 4 → M → ℍ[ℝ], IsConnection I q A →
      (∀ x, R < τ x → ∀ i j, ‖curvature he A i j x‖ ≤ m) → HasGap (I := I) e q A C := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  obtain ⟨g, g', hg⟩ := (Φ k).exists_anticommute ht hq
  obtain ⟨m, C, hm, hC⟩ := h.exists_eLpNorm_restrict_le he ht hg
  refine ⟨m, hm, fun R => ?_⟩
  set R' := max R 0
  obtain ⟨D, hD⟩ := (h.isExhaustion he).exists_hasGap h.smul he ht (t := R' + 2)
    ⟨(Φ k).toFun (R' + 4, 0), by
      rw [h.height k _ _ (by positivity)]
      linarith⟩
  exact ⟨D * (1 + C), fun A hA hF => hD A C hA fun φ hφ => hC A hA R' (le_max_right _ _)
    (fun x hx => hF x ((le_max_left _ _).trans_lt hx)) φ hφ⟩

/-- **The gap of connections of finite energy** which are anti-self-dual far out. -/
theorem IsEndSystem.exists_hasGap_of_integrable [Finite G]
    [PreconnectedSpace (MulAction.orbitRel.Quotient G M)] [Nonempty κ] (h : IsEndSystem τ Φ)
    {he : IsLocalFrameOn I E ∞ e univ} (ht : IsTwist e q) (hq : HasNoInvariants q)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hint : Integrable (energyDensity he A) (frameVolume e))
    (hR : ∃ R, ∀ x, R < τ x → ∀ i, selfDualCurvature he A i x = 0) :
    ∃ C : ℝ≥0, HasGap (I := I) e q A C := by
  obtain ⟨m, hm, hC⟩ := h.exists_hasGap he ht hq
  obtain ⟨R, hR⟩ := h.exists_norm_curvature_le ht hq hA hint hR hm
  obtain ⟨C, hC⟩ := hC R
  exact ⟨C, hC A hA hR⟩

end FurtherProofs.PropertyP
