/-
Bounds for the curvature on a shell about a circle in terms of its energy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Rigid
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellCurvature

/-!
# Shells of small energy

On a shell about a circle the curvature of an anti-self-dual connection of small energy is bounded
by a function of the position along the axis, whose square has a mean bounded by the energy.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.exists_isShellBound`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless] (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The curvature on a shell of small energy.** -/
theorem exists_isShellBound : ∃ δ > 0, ∃ C : ℝ, ∀ {T : MetricFrame I M 4} {ℓ c ρ r ε : ℝ}
    (U : FlatTube T ℓ c (-1) ρ) (F : QuaternionBundle T) {A : M → FormSpace},
    0 < c → 0 < r → r ≤ ℓ → 32 * r < ρ → F.IsConnection A →
    (∀ x ∈ U.core (32 * r), x ∉ U.core (r / 2) → ∀ i, F.selfDualCurvature A i x = 0) → ε ≤ δ →
    ∫ x in U.core (32 * r) \ U.core (r / 2), F.energyDensity A x ∂T.volume ≤ ε →
    ∃ φ : ℝ → ℝ, U.IsShellBound F A r φ ∧ (∀ s, φ s ^ 2 ≤ C * ε) ∧
      r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s ^ 2 ≤ C * ε := by
  obtain ⟨δ, hδ, C, h⟩ := exists_energyDensity_le I M
  refine ⟨δ, hδ, 32 * |C|, ?_⟩
  intro T ℓ c ρ r ε U F A hc hr hrℓ hρ hA hsd hε he
  have hsub : U.map '' tubeDomain (r / 2) (64 * (r / 2)) ⊆ U.core (32 * r) \ U.core (r / 2) := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : ‖v.2‖ < 32 * r := hv.2.trans_eq (by ring)
    refine ⟨mem_image_of_mem _ hv'.le, fun h1 => not_le_of_gt hv.1 ?_⟩
    exact (U.map_mem_core_iff neg_one_lt_zero (by linarith)
      ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv'.trans hρ⟩).1 h1
  have hE := QuaternionBundle.continuous_energyDensity hA
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  have he' := (setIntegral_mono_set (hE.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).integrableOn (ae_of_all _ (F.energyDensity_nonneg A))
      hsub.eventuallyLE).trans he
  obtain ⟨φ, hφ, hφC, hφA, hφi⟩ := h F U hc (half_pos hr) (by linarith) (by linarith) (by linarith)
    A hA (fun v hv i => by
      have h1 := hsub (mem_image_of_mem _ hv)
      exact hsd _ h1.1 h1.2 i) (he'.trans hε)
  have hD (v : ℝ × EuclideanSpace ℝ (Fin 3)) (hv : r < ‖v.2‖) (hv' : ‖v.2‖ < 16 * r) :=
    hφA v ⟨by linarith, by linarith⟩
  have hφ0 (s : ℝ) : 0 ≤ φ s := by
    have h1 : ‖(EuclideanSpace.single 0 (2 * r) : EuclideanSpace ℝ (Fin 3))‖ = 2 * r := by
      simp [abs_of_pos hr]
    exact (mul_nonneg (by positivity) (F.energyDensity_nonneg A _)).trans
      (hD (s, EuclideanSpace.single 0 (2 * r)) (by rw [h1]; linarith) (by rw [h1]; linarith))
  have hsq (s : ℝ) : √(32 * φ s) ^ 2 = 32 * φ s := Real.sq_sqrt (by linarith [hφ0 s])
  have hCe : C * ∫ x in U.map '' tubeDomain (r / 2) (64 * (r / 2)), F.energyDensity A x ∂T.volume ≤
      |C| * ε :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
      (integral_nonneg fun x => F.energyDensity_nonneg A x)).trans
        (mul_le_mul_of_nonneg_left he' (abs_nonneg C))
  refine ⟨fun s => √(32 * φ s), ⟨(hφ.const_mul 32).sqrt, fun {v} hv hv' i j => ?_⟩, fun s => ?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖F.curvature A i j (U.map v)‖ ^ 2 ≤ 2 * F.energyDensity A (U.map v) := by
      rw [F.two_mul_energyDensity]
      exact (Finset.single_le_sum (f := fun j => ‖F.curvature A i j (U.map v)‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i => ∑ j, ‖F.curvature A i j (U.map v)‖ ^ 2)
            (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (c * r) ^ 4)
    linarith [hD v hv hv']
  · rw [hsq]
    linarith [hφC s]
  · simp only [hsq, intervalIntegral.integral_const_mul]
    have h1 : (r / 2)⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s = 2 * (r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s) := by
      rw [inv_div]
      ring
    rw [h1] at hφi
    have h2 : 0 ≤ r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s := by
      have := intervalIntegral.integral_nonneg (μ := volume) (hr.le.trans hrℓ) fun s _ => hφ0 s
      positivity
    linarith

end FurtherProofs.InstantonKnot.FlatTube
