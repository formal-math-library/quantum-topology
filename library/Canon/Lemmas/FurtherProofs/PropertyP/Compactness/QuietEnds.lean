/-
Ends on which solutions with little energy are close to finitely many models.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Cut
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection

/-!
# Quiet ends

The compactness of the solutions of the perturbed equation of anti-self-duality on a manifold with
ends uses the following facts about the ends only: where a solution has little energy, it is close
to one of finitely many models and can be cut off; connections which are close to the models have a
gap and a bounded transform; and solutions which are close to each other in a slice are close to
each other at all points far out.  The facts about some of the ends are stated by themselves, so
that ends of different kinds can be put together.

## Main definitions

* `FurtherProofs.PropertyP.IsQuiet he q τ 𝓑 A t δ`: after the time `t` the connection `A` is close
  to one of the models.
* `FurtherProofs.PropertyP.IsQuietPart he P τ 𝓑`: the facts about some of the ends.
* `FurtherProofs.PropertyP.HasQuietEnds he P τ 𝓑`: the facts about all ends.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]}

/-- Where `t < τ`, the curvature of `A` is at most `δ`, and the transform of `A` by a twisted unit
function is within `δ` of one of the models in `𝓑`. -/
structure IsQuiet (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (τ : M → ℝ)
    (𝓑 : Set (Fin 4 → M → ℍ[ℝ])) (A : Fin 4 → M → ℍ[ℝ]) (t : ℝ) (δ : ℝ≥0) : Prop where
  energyDensity_le (x : M) : t < τ x → √(energyDensity he A x) ≤ δ
  exists_near : ∃ B ∈ 𝓑, ∃ w : M → ℍ[ℝ], IsTwisted q w ∧
    (∀ x, t < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1 ∧
      ‖toForm (gaugeTransform e w A - B) x‖ ≤ δ) ∧
    ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (toForm (gaugeTransform e w A - B)) p
      ((frameVolume e).restrict {x | t < τ x}) ≤ δ

section Mono

variable {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ} {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}
  {A : Fin 4 → M → ℍ[ℝ]} {t t' : ℝ} {δ δ' : ℝ≥0}

theorem IsQuiet.mono (h : IsQuiet he q τ 𝓑 A t δ) (ht : t ≤ t') : IsQuiet he q τ 𝓑 A t' δ := by
  obtain ⟨B, hB, w, hw, h1, h2⟩ := h.exists_near
  refine ⟨fun x hx => h.energyDensity_le x (ht.trans_lt hx), B, hB, w, hw, fun x hx =>
    h1 x (ht.trans_lt hx), fun p hp => (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx =>
      ht.trans_lt hx) le_rfl)).trans (h2 p hp)⟩

theorem IsQuiet.mono_right (h : IsQuiet he q τ 𝓑 A t δ) (hδ : δ ≤ δ') :
    IsQuiet he q τ 𝓑 A t δ' := by
  obtain ⟨B, hB, w, hw, h1, h2⟩ := h.exists_near
  exact ⟨fun x hx => (h.energyDensity_le x hx).trans hδ, B, hB, w, hw, fun x hx =>
    ⟨(h1 x hx).1, (h1 x hx).2.1, (h1 x hx).2.2.trans hδ⟩, fun p hp =>
      (h2 p hp).trans (ENNReal.coe_le_coe.2 hδ)⟩

end Mono

/-- The facts about the ends where the time `τ` is positive which compactness uses. -/
structure IsQuietPart (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (τ : M → ℝ) (𝓑 : Set (Fin 4 → M → ℍ[ℝ])) : Prop where
  finite : 𝓑.Finite
  continuous : ∀ B ∈ 𝓑, ∀ i, Continuous (B i)
  exists_norm_le : ∀ B ∈ 𝓑, ∃ K : ℝ, ∀ i x, 1 < τ x → ‖B i x‖ ≤ K
  /-- Far out the perturbation only depends on the class of the connection there. -/
  exists_toFun_eq (R : ℝ) : ∃ R' : ℝ, ∀ (A A' : Fin 4 → M → ℍ[ℝ]) (u : M → ℍ[ℝ]),
    IsConnection I q A → IsConnection I q A' → IsTwisted q u →
    (∀ x, R < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
      ∀ i, A' i x = gaugeTransform e u A i x) →
    ∀ x, R' < τ x → ∀ i, P.toFun A' i x = (u x)⁻¹ * P.toFun A i x * u x
  /-- Solutions with little energy on the ends are close to the models after some time. -/
  exists_isQuiet : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ δ : ℝ≥0, 0 < δ → ∃ T : ℝ,
    ∀ (A : Fin 4 → M → ℍ[ℝ]) (t : ℝ), IsConnection I q A → T ≤ t →
      (∀ x, t - T < τ x → ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) →
      ∫⁻ x in {x | t - T < τ x}, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ ε →
      IsQuiet he q τ 𝓑 A t δ
  /-- Solutions with little energy between two times are cut off at the second one, and are close to
  the models in between. -/
  exists_isCut : ∃ ε : ℝ≥0, 0 < ε ∧ ∃ T : ℝ≥0 → ℝ, ∀ η : ℝ≥0, 0 < η →
    ∀ (A : Fin 4 → M → ℍ[ℝ]) (t c : ℝ), IsConnection I q A → 0 ≤ t → t + T η ≤ c →
      (∀ x, t < τ x → τ x < c + T η → ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) →
      ∫⁻ x in {x | t < τ x ∧ τ x < c + T η}, ENNReal.ofReal (energyDensity he A x)
        ∂frameVolume e ≤ ε →
      ∃ A' : Fin 4 → M → ℍ[ℝ], IsCut he P A A' {x | c ≤ τ x} η ∧
        (∀ δ, η ≤ δ → IsQuiet he q τ 𝓑 A' (t + T δ) δ) ∧
        ∃ R, ∀ x, R < τ x → ∀ i, selfDualCurvature he A' i x + P.toFun A' i x = 0
  /-- The covariant derivatives of connections which are close to the models bound twisted functions
  far out. -/
  exists_eLpNorm_le : ∃ δ C : ℝ≥0, 0 < δ ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (t : ℝ), IsConnection I q A →
    1 ≤ t → IsQuiet he q τ 𝓑 A t δ → ∀ φ, IsTwistedTest I q φ →
      eLpNorm φ 2 ((frameVolume e).restrict {x | t + 2 < τ x}) ≤
        C * eLpNorm (covForm e A φ) 2 (frameVolume e)
  /-- Connections which are close to the models have transforms which are bounded far out. -/
  exists_mem_gaugeGroup : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (t : ℝ), IsConnection I q A →
    1 ≤ t → IsQuiet he q τ 𝓑 A t δ → ∃ g ∈ gaugeGroup I q, (∀ x, τ x ≤ 0 → g x = 1) ∧
      ∃ K R : ℝ, ∀ i x, R < τ x → ‖gaugeTransform e g A i x‖ ≤ K

/-- The facts about the ends, where `τ` is large, which compactness uses. -/
structure HasQuietEnds (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (τ : M → ℝ) (𝓑 : Set (Fin 4 → M → ℍ[ℝ])) : Prop extends IsQuietPart he P τ 𝓑 where
  /-- Connections which are close to the models have a gap. -/
  exists_hasGap : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ, ∃ C : ℝ≥0, ∀ A : Fin 4 → M → ℍ[ℝ],
    IsConnection I q A → IsQuiet he q τ 𝓑 A t δ → HasGap (I := I) e q A C
  /-- Connections which are close to the models have bounded transforms. -/
  exists_bounded : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (t : ℝ), IsConnection I q A →
    IsQuiet he q τ 𝓑 A t δ →
      ∃ g ∈ gaugeGroup I q, ∃ K : ℝ, ∀ i x, ‖gaugeTransform e g A i x‖ ≤ K
  /-- Small solutions of the equation in a slice tend to zero far out. -/
  tendsto_zero (A : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace) : IsConnection I q A →
    (∃ K : ℝ, ∀ i x, ‖A i x‖ ≤ K) →
    (∃ R, ∀ x, R < τ x → ∀ i, selfDualCurvature he A i x + P.toFun A i x = 0) →
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ w → IsConnection I q (components w) →
    MemLp w 2 (frameVolume e) → MemLp w 4 (frameVolume e) → sliceEquation he P A w = 0 →
    Tendsto w (cocompact M) (𝓝 0)

end FurtherProofs.PropertyP
