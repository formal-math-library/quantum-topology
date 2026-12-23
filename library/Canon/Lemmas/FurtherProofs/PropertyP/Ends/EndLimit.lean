/-
Anti-self-dual connections of finite energy on a framed four-manifold with torus ends have flat
limits.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndNear

/-!
# Limits of anti-self-dual connections

On the torus ends of a framed four-manifold every connection of finite energy which is
anti-self-dual there has a transform which converges exponentially to one of finitely many flat
models.  On ends of finite length the distance is bounded by two exponentials.

## Main results

* `FurtherProofs.PropertyP.IsModelSystem.exists_near_between`: between two times.
* `FurtherProofs.PropertyP.IsModelSystem.exists_near_after`: after a time.
* `FurtherProofs.PropertyP.IsModelSystem.exists_limit`: connections of finite energy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → TorusEnd e G} {𝓑 : Set (Fin 4 → M → ℍ[ℝ])}

namespace IsModelSystem

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [Finite κ] in
/-- The distance from the models for a bound which only depends on the time. -/
theorem exists_near_of_time (h𝓑 : IsModelSystem Φ he q 𝓑) (h : IsTorusTime τ Φ) :
    ∃ m > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (J : Set ℝ) (ρ : ℝ → ℝ),
      IsConnection I q A → IsOpen J → J.OrdConnected → J.Nonempty → J ⊆ Ioi 1 →
      (∀ x, τ x ∈ J → √(energyDensity he A x) ≤ m ∧ √(energyDensity he A x) ≤ ρ (τ x)) →
      ∃ B ∈ 𝓑, ∃ w : M → ℍ[ℝ], IsTwisted q w ∧ (∀ x, ‖w x‖ = 1) ∧ ∀ x, τ x ∈ J →
        ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ∀ i,
          ‖gaugeTransform e w A i x - B i x‖ ≤ C * ρ (τ x) := by
  obtain ⟨m, hm, C, hC⟩ := h𝓑.exists_near
  refine ⟨m, hm, |C|, fun A J ρ hA hJ hJc hJn hJ1 hρ => ?_⟩
  have hτ : ∀ k, ∀ y ∈ slab J, τ ((Φ k).coord y) = y 0 := fun k y hy =>
    h.apply_coord k (zero_lt_one.trans (hJ1 hy))
  obtain ⟨B, hB, w, hw, hw1, hwB⟩ := hC A (fun _ => J) (fun _ t => min m (ρ t)) hA
    (fun _ => ⟨hJ, hJc, hJn, hJ1⟩) (fun k y hy => by
      have h1 := hρ ((Φ k).coord y) (by rw [hτ k y hy]; exact hy)
      rw [hτ k y hy] at h1
      exact le_min h1.1 h1.2) fun _ _ _ => min_le_left _ _
  refine ⟨B, hB, w, hw, hw1, fun x hx => ?_⟩
  have h4 := (Real.sqrt_nonneg _).trans (le_min (hρ x hx).1 (hρ x hx).2)
  obtain ⟨k, y, hy, rfl⟩ := h.exists_coord_eq (x := x) (zero_lt_one.trans (hJ1 hx))
  obtain ⟨h2, h3⟩ := hwB k y (show y 0 ∈ J from hy ▸ hx)
  refine ⟨h2, fun i => (h3 i).trans ?_⟩
  rw [hy]
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) h4).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C))

/-- **Necks**: the distance from the models between two times. -/
theorem exists_near_between (h𝓑 : IsModelSystem Φ he q 𝓑) (h : IsTorusTime τ Φ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) :
    ∃ ε > 0, ∃ r > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (t₀ t₁ : ℝ), IsConnection I q A → 4 < t₀ →
      t₀ < t₁ → (∀ x, τ x ∈ Icc (t₀ - 4) (t₁ + 4) → ∀ i, selfDualCurvature he A i x = 0) →
      (∀ t ∈ Icc (t₀ - 2) (t₁ + 2), ∫ x in {x | τ x ∈ Icc (t - 1) (t + 1)},
        energyDensity he A x ∂frameVolume e ≤ ε) →
      ∃ B ∈ 𝓑, ∃ w : M → ℍ[ℝ], IsTwisted q w ∧ (∀ x, ‖w x‖ = 1) ∧ ∀ x, τ x ∈ Ioo t₀ t₁ →
        ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ∀ i, ‖gaugeTransform e w A i x - B i x‖ ≤
          C * (Real.exp (-r * (τ x - t₀)) + Real.exp (-r * (t₁ - τ x))) := by
  obtain ⟨m, hm, C, hC⟩ := h𝓑.exists_near_of_time h
  obtain ⟨ε, hε, r, hr, C', hC'⟩ := h.exists_energyDensity_le he ht hq hm
  refine ⟨ε, hε, r, hr, C * C', fun A t₀ t₁ hA ht₀ ht₁ h0 hen => ?_⟩
  obtain ⟨B, hB, w, hw, hw1, hwB⟩ := hC A (Ioo t₀ t₁)
    (fun t => C' * (Real.exp (-r * (t - t₀)) + Real.exp (-r * (t₁ - t)))) hA isOpen_Ioo
    ordConnected_Ioo (nonempty_Ioo.2 ht₁) (fun t ht => lt_trans (by linarith) ht.1)
    fun x hx => hC' A t₀ t₁ hA ht₀ h0 hen x (Ioo_subset_Icc_self hx)
  exact ⟨B, hB, w, hw, hw1, fun x hx => ⟨(hwB x hx).1, fun i => ((hwB x hx).2 i).trans_eq
    (mul_assoc _ _ _).symm⟩⟩

/-- **Ends**: the distance from the models after a time. -/
theorem exists_near_after (h𝓑 : IsModelSystem Φ he q 𝓑) (h : IsTorusTime τ Φ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) :
    ∃ ε > 0, ∃ r > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (t₀ : ℝ), IsConnection I q A → 4 < t₀ →
      (∀ x, t₀ - 4 ≤ τ x → ∀ i, selfDualCurvature he A i x = 0) →
      (∀ t, t₀ - 2 ≤ t → ∫ x in {x | τ x ∈ Icc (t - 1) (t + 1)},
        energyDensity he A x ∂frameVolume e ≤ ε) →
      ∃ B ∈ 𝓑, ∃ w : M → ℍ[ℝ], IsTwisted q w ∧ (∀ x, ‖w x‖ = 1) ∧ ∀ x, t₀ < τ x →
        ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ∀ i, ‖gaugeTransform e w A i x - B i x‖ ≤
          C * Real.exp (-r * (τ x - t₀)) := by
  obtain ⟨m, hm, C, hC⟩ := h𝓑.exists_near_of_time h
  obtain ⟨ε, hε, r, hr, C', hC'⟩ := h.exists_energyDensity_le_exp he ht hq hm
  refine ⟨ε, hε, r, hr, C * C', fun A t₀ hA ht₀ h0 hen => ?_⟩
  obtain ⟨B, hB, w, hw, hw1, hwB⟩ := hC A (Ioi t₀) (fun t => C' * Real.exp (-r * (t - t₀))) hA
    isOpen_Ioi ordConnected_Ioi nonempty_Ioi (Ioi_subset_Ioi (by linarith))
    fun x hx => hC' A t₀ hA ht₀ h0 hen x (le_of_lt hx)
  exact ⟨B, hB, w, hw, hw1, fun x hx => ⟨(hwB x hx).1, fun i => ((hwB x hx).2 i).trans_eq
    (mul_assoc _ _ _).symm⟩⟩

/-- **Connections of finite energy** which are anti-self-dual on the ends converge to one of the
models. -/
theorem exists_limit (h𝓑 : IsModelSystem Φ he q 𝓑) (h : IsTorusTime τ Φ) (ht : IsTwist e q)
    (hq : HasNoInvariants q) : ∃ r > 0, ∃ C, ∀ A : Fin 4 → M → ℍ[ℝ], IsConnection I q A →
      Integrable (energyDensity he A) (frameVolume e) →
      (∃ R, ∀ x, R ≤ τ x → ∀ i, selfDualCurvature he A i x = 0) →
      ∃ t₀, ∃ B ∈ 𝓑, ∃ w : M → ℍ[ℝ], IsTwisted q w ∧ (∀ x, ‖w x‖ = 1) ∧ ∀ x, t₀ < τ x →
        ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ∀ i, ‖gaugeTransform e w A i x - B i x‖ ≤
          C * Real.exp (-r * (τ x - t₀)) := by
  obtain ⟨ε, hε, r, hr, C, hC⟩ := h𝓑.exists_near_after h ht hq
  refine ⟨r, hr, C, fun A hA hint ⟨R, hR⟩ => ?_⟩
  obtain ⟨T, hT⟩ := h.exists_energy_le hint hε
  have h1 := le_max_left (5 : ℝ) (max (R + 4) (T + 2))
  have h2 := (le_max_left (R + 4) (T + 2)).trans (le_max_right 5 _)
  have h3 := (le_max_right (R + 4) (T + 2)).trans (le_max_right 5 _)
  exact ⟨max 5 (max (R + 4) (T + 2)), hC A _ hA (by linarith) (fun x hx => hR x (by linarith))
    fun t ht' => hT t (by linarith)⟩

end IsModelSystem

end FurtherProofs.PropertyP
