/-
Pairs on a cylinder at time zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineJets

/-!
# Pairs at time zero

The slice at time zero of a pair on the cylinder over a closed three-manifold is bounded in square
mean by the norm of the pair of class `L²_2`.  It depends smoothly on parameters if the pair does.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_spinor_ne_zero`: the spinors at time zero
  of pairs near a given one.
* `FurtherProofs.MonopoleKnot.SliceDatum.isSmoothFamily_symm_zero`: families of pairs.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs

/-- **Fields of linear maps** which carry smooth sections to smooth functions carry smooth families
of sections to smooth families of functions. -/
theorem InstantonKnot.MetricBundle.IsSmoothFamily.contMDiff_clm_apply {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : MetricBundle T V} {f : P → M → V} (hf : F.IsSmoothFamily univ f) {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → ContMDiff I 𝓘(ℝ, W) ∞ fun x => Y x (u x)) :
    ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞ fun z : P × M => Y z.2 (f z.1 z.2) := by
  rintro ⟨p, x⟩
  obtain ⟨k, hx⟩ : ∃ k, x ∈ T.source k := ⟨_, T.mem_source_index x⟩
  have h1 : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ (fun y =>
      Y y ∘L (F.turn k y).symm.toContinuousLinearEquiv.toContinuousLinearMap) x := by
    refine contMDiffAt_clm_of_apply fun v => ?_
    obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq hx v
    refine (hY u hu x).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    rw [← hy]
    simp [MetricBundle.read]
  have h2 := (hf k).contMDiffAt ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds
    (mk_mem_prod (mem_univ p) hx))
  refine ((h1.comp (p, x) contMDiffAt_snd).clm_apply h2).congr_of_eventuallyEq
    (.of_forall fun z => ?_)
  simp [MetricBundle.read]

namespace MonopoleKnot

/-- The spinors of pairs near a pair in square mean are not zero. -/
theorem exists_forall_snd_ne_zero {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (h0 : x.2 ≠ 0) :
    ∃ r > 0, ∀ z, IsSmoothField z → fieldNorm e 0 z < r → (x + z).2 ≠ 0 := by
  refine ⟨_, Real.sqrt_pos.2 (integral_norm_sq_pos he hx.2.continuous h0), fun z hz h h1 =>
    h.not_ge (Real.sqrt_le_iff.2 ⟨Real.sqrt_nonneg _, ?_⟩)⟩
  rw [fieldNorm_zero_sq, show x.2 = -z.2 from eq_neg_of_add_eq_zero_left h1]
  refine integral_mono (integrable_frameVolume he (hz.2.continuous.neg.norm.pow 2))
    (integrable_frameVolume he ((hz.2.continuous.norm.pow 2).add
      (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hz.1.continuous).pow 2)))
        fun y => ?_
  simpa using Finset.sum_nonneg fun i _ => sq_nonneg (z.1 y i)

namespace SliceDatum

open InstantonKnot

variable {D : SliceDatum} {u : ℝ × D.Slice → PairSpace}

variable (D) in
/-- **The slice at time zero** of a section of class `L²_2`. -/
theorem exists_fieldNorm_symm_zero_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : D.spinc.pairs.secondJets) w,
    D.spinc.pairs.IsSecondJet K.1 w → fieldNorm D.frame 0 ((D.pathEquiv.symm w).2 0) ≤ C * ‖K‖ := by
  refine (exists_fieldNorm_le_pathNormNat D.isLocalFrameOn 1).elim fun C hC => ?_
  refine (D.exists_pathNormNat_slices_le 2).elim fun C' hC' => ?_
  refine ⟨C * (C' * 3), mul_nonneg hC.1 (by positivity), fun K w hw => ?_⟩
  refine (fieldNorm_zero_le_one _).trans
    ((hC.2 _ (isSmoothFamily_slices hw.fst.isSmooth) 0 ⟨le_rfl, zero_le_one⟩).trans ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (MetricBundle.le_norm_of_le_eLpNorm_orderSize hw ?_) hC.1
  have h1 := hC' w hw.fst.isSmooth 0
  simp only [add_zero] at h1
  exact h1.trans (mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))

/-- **The spinors at time zero** of pairs which are near in `L²_2` are not zero. -/
theorem exists_forall_spinor_ne_zero (hu : D.spinc.pairs.IsSmooth u)
    (h0 : ((D.pathEquiv.symm u).2 0).2 ≠ 0) : ∃ r > 0, ∀ (K : D.spinc.pairs.secondJets) w,
      D.spinc.pairs.IsSecondJet K.1 w → ‖K‖ ≤ r → ((D.pathEquiv.symm (u + w)).2 0).2 ≠ 0 := by
  refine (exists_forall_snd_ne_zero D.isLocalFrameOn
    (isSmoothField_slice (isSmoothFamily_slices hu) 0) h0).elim fun r hr => ?_
  refine D.exists_fieldNorm_symm_zero_le.elim fun C hC => ?_
  refine ⟨r / (C + 1), div_pos hr.1 (by linarith [hC.1]), fun K w hw hK => ?_⟩
  refine ne_of_eq_of_ne (congrArg (fun z => (z.2 0).2) (map_add D.pathLinear.symm u w))
    (hr.2 _ (isSmoothField_slice (isSmoothFamily_slices hw.fst.isSmooth) 0)
      ((hC.2 K w hw).trans_lt ?_))
  have h1 := mul_le_mul_of_nonneg_left hK hC.1
  have h2 : C * (r / (C + 1)) < r := by
    have := hC.1
    have := hr.1
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  exact h1.trans_lt h2

/-- The value of a pair on the cylinder at a point determines those of the slices. -/
theorem exists_symm_eq (p : ℝ × D.Slice) : ∃ L : PairSpace →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ], ∀ v,
    L (v p) = (((D.pathEquiv.symm v).2 p.1).1 p.2, ((D.pathEquiv.symm v).2 p.1).2 p.2) := by
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero p.2
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun v => (fun i => 2 * v.fst i.succ, v.snd * star (r : ℍ[ℝ]))
      map_add' := fun v w => Prod.ext (funext fun i => mul_add _ _ _) (add_mul _ _ _)
      map_smul' := fun c v => Prod.ext (funext fun i => mul_left_comm _ _ _)
        (smul_mul_assoc _ _ _) }, fun v => ?_⟩
  obtain ⟨w, rfl⟩ := D.pathEquiv.surjective v
  rw [D.pathEquiv.symm_apply_apply]
  refine Prod.ext (funext fun i => mul_div_cancel₀ _ two_ne_zero) ?_
  refine (congrArg (· * star (r : ℍ[ℝ])) (hr _)).trans ?_
  rw [mul_assoc, Unitary.mul_star_self_of_mem r.2, mul_one]

/-- **The pairs at time zero** of a smooth family of sections are a smooth family. -/
theorem isSmoothFamily_symm_zero (hu : D.spinc.pairs.IsSmooth u) {k : ℕ}
    {W : (Fin k → ℝ) → ℝ × D.Slice → PairSpace} (hW : D.spinc.pairs.IsSmoothFamily univ W) :
    IsSmoothFamily fun s => (D.pathEquiv.symm (u + W s)).2 0 := by
  choose L hL using exists_symm_eq (D := D)
  have h := (hu.isSmoothFamily.add hW).contMDiff_clm_apply (Y := L) fun v hv => by
    simp only [hL]
    exact (isSmoothFamily_slices hv).1.prodMk_space (isSmoothFamily_slices hv).2
  have h1 := h.comp (contMDiff_fst.prodMk (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_snd))
  have h2 (p : (Fin k → ℝ) × D.Slice) := (hL (0, p.2) (u + W p.1)).symm
  exact ⟨(contDiff_fst.comp_contMDiff h1).congr fun p => congrArg Prod.fst (h2 p),
    (contDiff_snd.comp_contMDiff h1).congr fun p => congrArg Prod.snd (h2 p)⟩

end SliceDatum

end MonopoleKnot

end FurtherProofs
