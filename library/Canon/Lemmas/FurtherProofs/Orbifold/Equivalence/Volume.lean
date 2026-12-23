/-
Volumes under equivalences of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Spaces

/-!
# Volumes under equivalences of orbifolds

Let two orbifolds with bundles be equivalent, by a homeomorphism and an isomorphism of the bundles
which is an isometry off a compact set.  Then the first orbifold is isometric to the second one for
another metric, which is the given one off a compact set.  So the volumes are comparable.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsIsometry.measurePreserving`: isometries.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_stretch`: the other metric.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.exists_map_volume_le`: volumes.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.ae_iff`: null sets.
-/

open scoped ENNReal NNReal Quaternion Matrix MatrixOrder
open Set MeasureTheory
open FurtherProofs.InstantonKnot (formMap norm_formMap_le)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **The volume** does not depend on the frames. -/
theorem MetricFrame.volume_regauge [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [BorelSpace X] (T : MetricFrame I X n) {S : X → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel X] fun x => S x i j) :
    (T.regauge S hS hm).volume = T.volume :=
  congrArg (fun μ : Measure (Cover I X) => (μ.restrict (range lift)).map proj)
    (T.cover.volume_regauge (S := S ∘ proj) (fun y => hS (proj y)) fun i j =>
      (hm i j).comp continuous_proj.borel_measurable)

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}
  {j : OpenPartialHomeomorph X' X}

/-- **Isometries of the whole orbifolds** preserve the volume. -/
theorem MetricFrame.IsIsometry.measurePreserving [I.Boundaryless] [I'.Boundaryless]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E']
    [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X'] (h : T'.IsIsometry T j)
    (hs : j.source = univ) (ht : j.target = univ) : MeasurePreserving j T'.volume T.volume := by
  obtain ⟨S, hS, hm, h1, -⟩ := h.exists_regauge
  have h2 := h1.map_restrict
  rw [hs, ht, Measure.restrict_univ, Measure.restrict_univ, MetricFrame.volume_regauge] at h2
  exact ⟨(continuousOn_univ.1 (hs ▸ j.continuousOn)).measurable, h2⟩

end

/-- A positive matrix whose product with a rotation is the identity is the identity. -/
private theorem eq_one_of_mul_eq_one {G R : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (h : R * G = 1) : G = 1 := by
  have h1 : G = Rᵀ := by
    rw [← one_mul G, ← InstantonKnot.transpose_mul_of_mem hR, Matrix.mul_assoc, h, mul_one]
  have h2 : Gᵀ = G := by simpa using hG.isHermitian.eq
  have h3 : G * G = 1 := by
    nth_rewrite 1 [← h2]
    rw [h1, Matrix.transpose_transpose, ← h1, h]
  exact (CFC.sqrt_unique h3 hG.posSemidef.nonneg).symm.trans CFC.sqrt_one

namespace QuaternionBundle.IsEquivalence

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set X'} (h : F'.IsEquivalence F j U K)
include h

/-- **The other metric** for which an equivalence is an isometry. -/
theorem exists_stretch [T2Space X'] [I'.Boundaryless] [I.Boundaryless] : ∃ G : T.Stretch,
    T'.IsIsometry (T.stretch G)
    j ∧
    (∀ {B b}, F'.IsBundleMap F j U B b → ∀ x, ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      B x = R * G.toFun (j x)) ∧ ∀ y ∉ j '' K, G.toFun y = 1 := by
  obtain ⟨G, hG, hG'⟩ := MetricFrame.exists_isIsometry_stretch h.isPositive (φ := fun _ => 1)
    (isSmoothFunction_const 1) (fun _ => zero_le_one) (fun _ => le_rfl)
      (h.target_eq ▸ subset_univ _)
  have hj : T'.IsIsometry (T.stretch G) j := fun x hx => by
    obtain ⟨e, he, h1⟩ := hG'.2 isOpen_univ (fun _ _ => rfl) x ⟨hx, mem_univ x⟩
    exact ⟨e, he.of_eqOnSource ⟨(inter_univ _).symm, fun _ _ => rfl⟩, h1⟩
  have h1 {B b} (hb : F'.IsBundleMap F j U B b) (x : X') :
      ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, B x = R * G.toFun (j x) := by
    obtain ⟨e, W, C, c, he⟩ := hb.exists_lift (h.mem_source x)
    refine ⟨_, hj.derivMatrix_mem he.toIsLift he.lift_mem_source, ?_⟩
    rw [← he.derivMatrix_eq]
    refine T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _ i).symm.trans
        ((InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover (T.stretch G).cover e _ i).trans
          ?_)
    rw [InstantonKnot.sum_mul_smul]
    refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
    show ∑ q, G.toFun (proj (e (lift x))) l q • T.cover.frame q (e (lift x)) = _
    rw [he.apply_lift, proj_lift]
  refine ⟨G, hj, h1, fun y hy => ?_⟩
  obtain ⟨R, hR, h2⟩ := h1 h.isBundleMap (j.symm y)
  rw [h.matrix_eq_one fun hy' => hy ⟨_, hy', h.apply_symm_apply y⟩, h.apply_symm_apply] at h2
  exact eq_one_of_mul_eq_one (hG y).1 hR h2.symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X']

/-- **The volumes are comparable.** -/
theorem exists_map_volume_le [T2Space X'] [I'.Boundaryless] [I.Boundaryless] :
    ∃ C : ℝ≥0, 1 ≤ C ∧ T'.volume.map j ≤ (C : ℝ≥0∞) • T.volume := by
  obtain ⟨G, hG, -, hG'⟩ := h.exists_stretch
  obtain ⟨C, hC, h2, -⟩ := G.exists_volume_le (h.isCompact.image h.continuous) hG'
  exact ⟨C, hC, (hG.measurePreserving h.source_eq h.target_eq).map_eq.trans_le h2⟩

/-- The homeomorphism is measurable up to null sets. -/
theorem quasiMeasurePreserving [T2Space X'] [I'.Boundaryless] [I.Boundaryless] :
    Measure.QuasiMeasurePreserving j
    T'.volume
    T.volume := by
  obtain ⟨C, -, hC⟩ := h.exists_map_volume_le
  exact ⟨h.continuous.measurable, Measure.absolutelyContinuous_of_le_smul hC⟩

/-- **Null sets correspond.** -/
theorem ae_iff [I'.Boundaryless] [I.Boundaryless] [T2Space X'] [T2Space X] (p : X → Prop) :
    (∀ᵐ x ∂T'.volume, p (j x)) ↔ ∀ᵐ y ∂T.volume, p y := by
  refine ⟨fun h1 => ?_, h.quasiMeasurePreserving.ae⟩
  simpa only [h.apply_symm_apply] using h.symm.quasiMeasurePreserving.ae h1

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X'] in
/-- The derivatives are bounded. -/
private theorem exists_abs_matrix_le [I.Boundaryless] [T2Space X'] [I'.Boundaryless] {B b}
    (hb : F'.IsBundleMap F j U B b) :
    ∃ C : ℝ, ∀ x i l, |B x i l| ≤ C := by
  obtain ⟨G, -, hG, hG'⟩ := h.exists_stretch
  obtain ⟨C, hC⟩ := G.exists_abs_le (h.isCompact.image h.continuous)
  refine ⟨n * max 1 C, fun x i l => ?_⟩
  obtain ⟨R, hR, h1⟩ := hG hb x
  rw [h1, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (max 1 C)
    fun m _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (entry_norm_bound_of_unitary
    (Matrix.mem_specialOrthogonalGroup_iff.1 hR).1 i m)).trans ?_
  by_cases hx : j x ∈ j '' K
  · exact (hC _ hx m l).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    rw [hG' _ hx, Matrix.one_apply]
    split_ifs <;> simp

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace X'] [BorelSpace X'] in
/-- One-forms which correspond are bounded by the given ones. -/
theorem exists_opNorm_formMap_le [I.Boundaryless] [T2Space X'] [I'.Boundaryless] {B b}
    (hb : F'.IsBundleMap F j U B b) :
    ∃ C : ℝ≥0, ∀ x, ‖formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.exists_abs_matrix_le hb
  refine ⟨(√n * (n * (|C| * 1))).toNNReal, fun x => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  exact norm_formMap_le (abs_nonneg C) (fun i l => (hC x i l).trans (le_abs_self _))
    (U x).symm.toLinearIsometry.norm_toContinuousLinearMap_le

end QuaternionBundle.IsEquivalence

end FurtherProofs.Orbifold
