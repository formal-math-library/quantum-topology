/-
The density of the energy in the gauges.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceTwist
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedEnergy

/-!
# The density of the energy

The density of the energy of a connection and the length of the self-dual part of its curvature are
the same in all gauges.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.energyDensity_localForm`: the energy.
* `FurtherProofs.InstantonKnot.QuaternionBundle.sum_norm_selfDualCurvature_localForm_sq`: the
  self-dual part.
* `FurtherProofs.InstantonKnot.QuaternionBundle.continuous_energyDensity`: continuity.
* `FurtherProofs.InstantonKnot.QuaternionBundle.setLIntegral_energyDensity_localForm`: the energy
  of a set in a gauge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {k : T.Index}

private theorem sum_norm_sq_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Φ : Fin 4 → Fin 4 → V} (h : ∀ i j, Φ i j = -Φ j i) : ∑ i, ∑ j, ‖Φ i j‖ ^ 2 =
      2 * ∑ i : Fin 3, (‖Φ 0 i.succ‖ ^ 2 + ‖Φ (i + 1).succ (i + 2).succ‖ ^ 2) := by
  have h0 (i) : Φ i i = 0 := by
    have h := h i i
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h
    exact h.resolve_left two_ne_zero
  have h1 (i j) : ‖Φ i j‖ = ‖Φ j i‖ := by rw [h, norm_neg]
  have e1 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have e2 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have e3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  have e4 : (1 : Fin 3) + 1 = 2 := rfl
  have e5 : (2 : Fin 3) + 1 = 0 := rfl
  have e6 : (1 : Fin 3) + 2 = 0 := rfl
  have e7 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [Fin.sum_univ_three, zero_add, e1, e2, e3, e4, e5, e6, e7, Fin.sum_univ_four, h0,
    h1 1 0, h1 2 0, h1 3 0, h1 2 1, h1 3 1, h1 3 2, norm_zero]
  ring

/-- The density of the energy as a sum over all pairs of vectors of the frame. -/
theorem two_mul_energyDensity (F : QuaternionBundle T) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
    (x : M) : 2 * F.energyDensity A x = ∑ i, ∑ j, ‖F.curvature A i j x‖ ^ 2 :=
  (sum_norm_sq_eq fun i j => F.curvature_swap A i j x).symm

variable [BoundarylessManifold I M]

/-- **The density of the energy in a gauge.** -/
theorem energyDensity_localForm {x : T.piece k} (hA : F.forms.IsDiffAt A x) :
    PropertyP.energyDensity (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) x =
      F.energyDensity A x := by
  have h := PropertyP.sum_norm_rotated_sq (Matrix.mem_specialOrthogonalGroup_iff.1
    (T.turn_mem k x)).1 fun i j => F.turn k x (F.curvature A i j x)
  have h1 (i j : Fin 4) : PropertyP.rotated (T.turn k x)
      (fun i j => F.turn k x (F.curvature A i j x)) i j =
        PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i j x :=
    sum_turn_curvature hA i j
  simp only [h1, LinearIsometryEquiv.norm_map, ← PropertyP.two_mul_energyDensity,
    ← two_mul_energyDensity] at h
  linarith

/-- **The length of the self-dual part of the curvature in a gauge.** -/
theorem sum_norm_selfDualCurvature_localForm_sq (hA : F.IsConnection A) (x : T.piece k) :
    ∑ i, ‖PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i x‖ ^ 2 =
      ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 := by
  have h1 := PropertyP.energyDensity_eq (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) x
  have h2 := F.energyDensity_eq A (x : M)
  rw [energyDensity_localForm (hA.1.isDiffAt _), chargeDensity_localForm hA] at h1
  linarith

/-- The self-dual part of the curvature vanishes in a gauge if and only if it vanishes. -/
theorem selfDualCurvature_localForm_eq_zero_iff (hA : F.IsConnection A) (x : T.piece k) :
    (∀ i, PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i x = 0) ↔
      ∀ i, F.selfDualCurvature A i x = 0 := by
  have h1 (v : Fin 3 → ℍ[ℝ]) : (∀ i, v i = 0) ↔ ∑ i, ‖v i‖ ^ 2 = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
    simp
  rw [h1, h1, sum_norm_selfDualCurvature_localForm_sq hA]

/-- The density of the energy is continuous. -/
theorem continuous_energyDensity (hA : F.IsConnection A) : Continuous (F.energyDensity A) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := PropertyP.continuous_energyDensity (T.isLocalFrameOn_gaugeFrame (T.index x))
    fun i => ((isConnection_iff.1 hA (T.index x)) i).1
  rw [show PropertyP.energyDensity _ _ = _ from
    funext fun _ => energyDensity_localForm (hA.1.isDiffAt _)] at h
  exact ((T.isOpen_source _).isOpenEmbedding_subtypeVal.continuousAt_iff
    (x := ⟨x, T.mem_source_index x⟩)).1 h.continuousAt

/-- **The energy of a set in a gauge.** -/
theorem setLIntegral_energyDensity_localForm [SigmaCompactSpace M] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace M] [BorelSpace M] (hA : F.IsConnection A) (k : T.Index)
    {s : Set M} (hs : MeasurableSet s) : ∫⁻ y : T.piece k in Subtype.val ⁻¹' s, ENNReal.ofReal
      (PropertyP.energyDensity (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) y)
        ∂frameVolume (T.gaugeFrame k) =
      ∫⁻ y in s ∩ T.source k, ENNReal.ofReal (F.energyDensity A y) ∂T.volume := by
  have hm : Measurable fun y => ENNReal.ofReal (F.energyDensity A y) :=
    (continuous_energyDensity hA).measurable.ennreal_ofReal
  rw [← Measure.restrict_restrict hs, ← T.map_frameVolume_gaugeFrame k,
    setLIntegral_map hs hm measurable_subtype_coe]
  simp only [energyDensity_localForm (hA.1.isDiffAt _)]

end FurtherProofs.InstantonKnot.QuaternionBundle
