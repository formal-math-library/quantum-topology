/-
The volume of a framed covering.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.Cover
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CoverVolume

/-!
# Integrals over a framed covering

The volume of the covering is that of the manifold times the order of the group.

## Main results

* `FurtherProofs.InstantonKnot.TwistedCover.map_frameVolume`: the volumes.
* `FurtherProofs.InstantonKnot.TwistedCover.integral_comp`: integrals.
* `FurtherProofs.InstantonKnot.TwistedCover.sum_inner_pullForm`: inner products of one-forms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal Matrix
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.TwistedCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n}
  {G : Type*} [Group G] [MulAction G N] {e : Fin n → (x : N) → TangentSpace I' x}
  {F : QuaternionBundle T} {he : IsLocalFrameOn I' E ∞ e univ} {q : G → ℍ[ℝ]}
  (C : TwistedCover F he q)

theorem isLocalDiffeomorph : IsLocalDiffeomorph I' I ∞ C.toFun := fun x => by
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  exact ⟨⟨j.toPartialEquiv, j.open_source, j.open_target, h.contMDiffOn, h.contMDiffOn_symm⟩, hx,
    fun y _ => (congrFun hj y).symm⟩

/-- The number of points over a point. -/
theorem ncard_preimage (y : M) : (C.toFun ⁻¹' {y}).ncard = Nat.card G := by
  obtain ⟨x, rfl⟩ := C.surjective y
  have h : C.toFun ⁻¹' {C.toFun x} = range fun g : G => g • x := by
    ext z
    rw [mem_preimage, mem_singleton_iff, eq_comm, C.eq_iff]
    rfl
  rw [h, ← Nat.card_coe_set_eq]
  refine Nat.card_range_of_injective fun g k hgk => ?_
  have h1 := C.isTwist.eq_one_of_smul_eq (k⁻¹ * g) x (by
    rw [mul_smul, show g • x = k • x from hgk, inv_smul_smul])
  exact (inv_mul_eq_one.1 h1).symm

/-- The inner products of one-forms. -/
theorem sum_inner_pullForm (a b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : N) :
    ∑ i, ⟪C.pullForm a i x, C.pullForm b i x⟫ = ⟪a (C.toFun x), b (C.toFun x)⟫ := by
  have h (l m : Fin n) : ∑ i, C.turn x i l * C.turn x i m = if l = m then 1 else 0 := by
    rw [← Matrix.one_apply, ← transpose_mul_of_mem (C.turn_mem x)]
    rfl
  simp only [pullForm_apply, LinearIsometryEquiv.inner_map_map, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, PiLp.inner_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, h]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I' N]
  [SigmaCompactSpace N] [Finite G]

/-- **The volume of the covering.** -/
theorem map_frameVolume : (frameVolume e).map C.toFun = (Nat.card G : ℝ≥0∞) • T.volume := by
  have hd (x : N) : |((C.turn x)ᵀ).det| = 1 := by
    rw [Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 (C.turn_mem x)).2, abs_one]
  rw [← frameVolume_matrix_smul_of_abs_det_eq_one he hd]
  refine PropertyP.map_frameVolume_eq_nsmul C.isLocalDiffeomorph (fun x i => ?_)
    Nat.card_pos C.ncard_preimage
  rw [map_sum]
  simp only [map_smul, C.mfderiv_toFun]
  rw [← sum_mul_smul, transpose_mul_of_mem (C.turn_mem x)]
  simp [Matrix.one_apply]

/-- **Integrals over the covering.** -/
theorem integral_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    (hf : AEStronglyMeasurable f T.volume) :
    ∫ x, f (C.toFun x) ∂frameVolume e = (Nat.card G : ℝ) • ∫ y, f y ∂T.volume := by
  have h := C.map_frameVolume
  rw [← integral_map C.contMDiff_toFun.continuous.measurable.aemeasurable, h,
    integral_smul_measure, ENNReal.toReal_natCast]
  rw [h]
  exact hf.smul_measure _

end FurtherProofs.InstantonKnot.TwistedCover
