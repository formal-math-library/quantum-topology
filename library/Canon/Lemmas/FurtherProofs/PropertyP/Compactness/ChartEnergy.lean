/-
The curvature of a connection in charts adapted to a frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FrameChart
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Energy

/-!
# The energy of a connection in adapted charts

In a chart adapted to a frame up to `θ`, the curvature of a connection is bounded by its energy
density, and its self-dual part is bounded by the self-dual curvature up to a small multiple of the
curvature.

## Main results

* `FurtherProofs.PropertyP.IsFrameChart.energyDensity_le`,
  `FurtherProofs.PropertyP.IsFrameChart.sum_norm_formCurvature_sq_le`: at every point.
* `FurtherProofs.PropertyP.IsFrameChart.setLIntegral_energyDensity_le`,
  `FurtherProofs.PropertyP.IsFrameChart.setLIntegral_curvatureSq_le`: the integrals.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {p : E₄ → M} {r : M → E₄} {R θ : ℝ}

namespace IsFrameChart

/-- The components of the curvature in the coordinates and in the frame, and the energy density. -/
theorem norm_formCurvature_sub_le_sqrt (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1) {y : E₄}
    (hy : y ∈ ball 0 R) {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (i j : Fin 4) :
    ‖formCurvature (formPullback he p A) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) - curvature he A i j (p y)‖ ≤
        48 * θ * √(energyDensity he A (p y)) := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (h.abs_sub_le 0 (mem_ball_self h.pos) 0 0)
  have h1 : ∑ i, ∑ j, ‖curvature he A i j (p y)‖ ≤ 16 * √(energyDensity he A (p y)) := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      Real.le_sqrt_of_sq_le (sq_norm_curvature_le he A i j _)).trans_eq ?_
    simp
    ring
  calc _ ≤ 3 * θ * ∑ i, ∑ j, ‖curvature he A i j (p y)‖ := h.norm_formCurvature_sub_le hθ hy hA i j
    _ ≤ 3 * θ * (16 * √(energyDensity he A (p y))) := by gcongr
    _ = _ := by ring

/-- The energy density is bounded by the square of the curvature in an adapted chart. -/
theorem energyDensity_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 256) {y : E₄}
    (hy : y ∈ ball 0 R) {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    energyDensity he A (p y) ≤ 4 * ∑ i, ∑ j, ‖formCurvature (formPullback he p A) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (h.abs_sub_le 0 (mem_ball_self h.pos) 0 0)
  set f : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j => formCurvature (formPullback he p A) y
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  set F : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j => curvature he A i j (p y)
  set D := energyDensity he A (p y)
  have hD0 : 0 ≤ D := energyDensity_nonneg he A _
  have h1 : θ ^ 2 * D ≤ (1 / 256) ^ 2 * D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ0 hθ 2) hD0
  have h2 (i j) : ‖F i j‖ ^ 2 ≤ 2 * ‖f i j‖ ^ 2 + 4608 * (θ ^ 2 * D) := by
    have h3 : ‖f i j - F i j‖ ≤ 48 * θ * √D :=
      h.norm_formCurvature_sub_le_sqrt (hθ.trans (by norm_num)) hy hA i j
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [mul_pow, Real.sq_sqrt hD0] at h4
    have h5 := norm_le_norm_add_norm_sub (f i j) (F i j)
    nlinarith [sq_nonneg (‖f i j‖ - ‖f i j - F i j‖), norm_nonneg (F i j), norm_nonneg (f i j),
      norm_nonneg (f i j - F i j)]
  have h3 : D = ∑ i : Fin 3, (‖F 0 i.succ‖ ^ 2 + ‖F (i + 1).succ (i + 2).succ‖ ^ 2) := rfl
  rw [Fin.sum_univ_three] at h3
  have h4 : D = ‖F 0 1‖ ^ 2 + ‖F 2 3‖ ^ 2 + (‖F 0 2‖ ^ 2 + ‖F 3 1‖ ^ 2) +
    (‖F 0 3‖ ^ 2 + ‖F 1 2‖ ^ 2) := h3
  have h5 := fun i j => sq_nonneg ‖f i j‖
  change D ≤ 4 * ∑ i, ∑ j, ‖f i j‖ ^ 2
  simp only [Fin.sum_univ_four]
  linarith [h2 0 1, h2 0 2, h2 0 3, h2 2 3, h2 3 1, h2 1 2, h5 0 0, h5 1 0, h5 1 1, h5 1 3, h5 2 0,
    h5 2 1, h5 2 2, h5 3 0, h5 3 2, h5 3 3, h5 0 1, h5 0 2, h5 0 3, h5 2 3, h5 3 1, h5 1 2]

/-- The square of the curvature in an adapted chart. -/
theorem sum_norm_formCurvature_sq_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 256) {y : E₄}
    (hy : y ∈ ball 0 R) {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    ∑ i, ∑ j, ‖formCurvature (formPullback he p A) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)‖ ^ 2 ≤ 34 * energyDensity he A (p y) ∧
      ∑ i, ‖selfDual (fun j l => formCurvature (formPullback he p A) y
        (EuclideanSpace.single j 1) (EuclideanSpace.single l 1)) i‖ ^ 2 ≤
          2 * ∑ i, ‖selfDualCurvature he A i (p y)‖ ^ 2 + (471 * θ) ^ 2 *
            ∑ i, ∑ j, ‖formCurvature (formPullback he p A) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)‖ ^ 2 := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (h.abs_sub_le 0 (mem_ball_self h.pos) 0 0)
  have h4 := h.energyDensity_le hθ hy hA
  set f : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j => formCurvature (formPullback he p A) y
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  set F : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j => curvature he A i j (p y)
  set D := energyDensity he A (p y)
  have hD0 : 0 ≤ D := energyDensity_nonneg he A _
  have hFD : ∀ i j, ‖F i j‖ ^ 2 ≤ D := fun i j => sq_norm_curvature_le he A i j _
  have hfF : ∀ i j, ‖f i j - F i j‖ ≤ 48 * θ * √D := fun i j =>
    h.norm_formCurvature_sub_le_sqrt (hθ.trans (by norm_num)) hy hA i j
  have hθ2 : θ ^ 2 ≤ (1 / 256) ^ 2 := pow_le_pow_left₀ hθ0 hθ 2
  have hsq : ∀ i j, ‖f i j - F i j‖ ^ 2 ≤ 2304 * θ ^ 2 * D := fun i j => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hfF i j) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hD0]
    ring
  have h2 : ∀ a b : ℍ[ℝ], ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖a - b‖ ^ 2 := fun a b => by
    have h3 := norm_le_norm_add_norm_sub' a b
    nlinarith [sq_nonneg (‖b‖ - ‖a - b‖), norm_nonneg a, norm_nonneg b, norm_nonneg (a - b)]
  have h3 : θ ^ 2 * D ≤ (1 / 256) ^ 2 * D := mul_le_mul_of_nonneg_right hθ2 hD0
  constructor
  · calc ∑ i, ∑ j, ‖f i j‖ ^ 2 ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (2 * D + 2 * (2304 * θ ^ 2 * D)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (h2 _ (F i j)).trans
            (by linarith [hFD i j, hsq i j])
      _ ≤ 34 * D := by
          simp
          linarith
  · have h5 : ∀ i, ‖selfDual f i‖ ^ 2 ≤ 2 * ‖selfDual F i‖ ^ 2 + 2 * (9216 * θ ^ 2 * D) :=
      fun i => by
        refine (h2 _ (selfDual F i)).trans ?_
        have h6 : ‖selfDual f i - selfDual F i‖ ≤ 2 * (48 * θ * √D) := by
          rw [selfDual, selfDual, add_sub_add_comm]
          exact (norm_add_le _ _).trans ((add_le_add (hfF _ _) (hfF _ _)).trans_eq (by ring))
        have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hD0] at h7
        linarith
    calc ∑ i, ‖selfDual f i‖ ^ 2
        ≤ ∑ i, (2 * ‖selfDual F i‖ ^ 2 + 2 * (9216 * θ ^ 2 * D)) :=
          Finset.sum_le_sum fun i _ => h5 i
      _ = 2 * ∑ i, ‖selfDual F i‖ ^ 2 + 55296 * θ ^ 2 * D := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
          ring
      _ ≤ 2 * ∑ i, ‖selfDual F i‖ ^ 2 + (471 * θ) ^ 2 * ∑ i, ∑ j, ‖f i j‖ ^ 2 := by
          have h6 : 0 ≤ ∑ i, ∑ j, ‖f i j‖ ^ 2 := by positivity
          have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg θ)
          have h8 := mul_nonneg (sq_nonneg θ) h6
          linarith

/-- The self-dual curvature in an adapted chart, where that in the frame is bounded up to a multiple
of the curvature. -/
theorem selfDualSq_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 256) {y : E₄}
    (hy : y ∈ ball 0 R) {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {Λ ν : ℝ}
    (hΛ : ∀ i, ‖selfDualCurvature he A i (p y)‖ ≤ Λ + ν * √(energyDensity he A (p y))) :
    selfDualSq (formPullback he p A) y ≤ (4 * Λ) ^ 2 +
      ((7 * ν) ^ 2 + (471 * θ) ^ 2) * curvatureSq (formPullback he p A) y := by
  set D := energyDensity he A (p y)
  have h1 (i) := pow_le_pow_left₀ (norm_nonneg _) (hΛ i) 2
  have h2 : D ≤ 4 * curvatureSq (formPullback he p A) y := h.energyDensity_le hθ hy hA
  have h3 : selfDualSq (formPullback he p A) y ≤ 2 * ∑ i, ‖selfDualCurvature he A i (p y)‖ ^ 2 +
      (471 * θ) ^ 2 * curvatureSq (formPullback he p A) y :=
    (h.sum_norm_formCurvature_sq_le hθ hy hA).2
  rw [Fin.sum_univ_three] at h3
  have h4 : (Λ + ν * √D) ^ 2 ≤ 2 * Λ ^ 2 + 2 * (ν ^ 2 * D) := by
    have h5 : ν ^ 2 * D = (ν * √D) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (energyDensity_nonneg he A _)]
    rw [h5]
    nlinarith [sq_nonneg (Λ - ν * √D)]
  nlinarith [h1 0, h1 1, h1 2, sq_nonneg Λ, mul_le_mul_of_nonneg_left h2 (sq_nonneg ν),
    mul_nonneg (sq_nonneg ν) (curvatureSq_nonneg (formPullback he p A) y)]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The energy is bounded by the energy in an adapted chart. -/
theorem setLIntegral_energyDensity_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 256) {s : Set E₄}
    (hs : MeasurableSet s) (hsR : s ⊆ ball 0 R) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    ∫⁻ x in p '' s, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤
      8 * ∫⁻ y in s, ENNReal.ofReal (curvatureSq (formPullback he p A) y) :=
  calc _ ≤ 2 * ∫⁻ y in s, ENNReal.ofReal (energyDensity he A (p y)) :=
        (h.setLIntegral_image_le hs hsR (f := fun x => ENNReal.ofReal (energyDensity he A x))
          (continuous_energyDensity he hA).measurable.ennreal_ofReal).1
    _ ≤ 2 * ∫⁻ y in s, 4 * ENNReal.ofReal (curvatureSq (formPullback he p A) y) := by
        gcongr 2 * ?_
        refine setLIntegral_mono' hs fun y hy => (ENNReal.ofReal_le_ofReal
          (h.energyDensity_le hθ (hsR hy) hA)).trans_eq ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        rfl
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc]
        norm_num

/-- **The energy in an adapted chart** is bounded by the energy. -/
theorem setLIntegral_curvatureSq_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 256) {s : Set E₄}
    (hs : MeasurableSet s) (hsR : s ⊆ ball 0 R) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    ∫⁻ y in s, ENNReal.ofReal (curvatureSq (formPullback he p A) y) ≤
      68 * ∫⁻ x in p '' s, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e :=
  calc _ ≤ ∫⁻ y in s, 34 * ENNReal.ofReal (energyDensity he A (p y)) := by
        refine setLIntegral_mono' hs fun y hy => (ENNReal.ofReal_le_ofReal
          (h.sum_norm_formCurvature_sq_le hθ (hsR hy) hA).1).trans_eq ?_
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ = 34 * ∫⁻ y in s, ENNReal.ofReal (energyDensity he A (p y)) :=
        lintegral_const_mul' _ _ (by norm_num)
    _ ≤ 34 * (2 * ∫⁻ x in p '' s, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e) := by
        gcongr 34 * ?_
        exact (h.setLIntegral_image_le hs hsR (f := fun x => ENNReal.ofReal (energyDensity he A x))
          (continuous_energyDensity he hA).measurable.ennreal_ofReal).2
    _ = _ := by
        rw [← mul_assoc]
        norm_num

/-- The energy in an adapted chart as an integral. -/
theorem integral_sum_norm_formCurvature_sq_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 256)
    {s : Set E₄} (hs : MeasurableSet s) (hsR : s ⊆ ball 0 R) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : ∫⁻ x in p '' s, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤
      ENNReal.ofReal ε) :
    ∫ y in s, ∑ i, ∑ j, ‖formCurvature (formPullback he p A) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)‖ ^ 2 ≤ 68 * ε := by
  by_cases hi : IntegrableOn (curvatureSq (formPullback he p A)) s
  swap
  · exact (integral_undef hi).trans_le (by positivity)
  change ∫ y in s, curvatureSq (formPullback he p A) y ≤ 68 * ε
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (curvatureSq_nonneg _))
    hi.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((h.setLIntegral_curvatureSq_le hθ hs hsR hA).trans ((mul_le_mul_right h1 _).trans_eq ?_))
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end IsFrameChart

end FurtherProofs.PropertyP
