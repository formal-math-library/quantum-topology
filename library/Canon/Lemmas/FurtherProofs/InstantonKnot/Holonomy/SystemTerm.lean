/-
Averages of invariant functions of holonomies are slice terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.BoxSmooth
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.HolonomyDerivative
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Averages of functions of holonomies

An average of a smooth invariant function of the holonomies around the loops of a system is a
bounded invariant function of the connection.  Its gradient is a finite sum of fields in boxes, so
that it is a smooth slice term.

## Main definition

* `FurtherProofs.InstantonKnot.LoopSystem.averageTerm`: the average as a slice term.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.integral_inner_sum_spread`: sums of fields in boxes.
* `FurtherProofs.InstantonKnot.LoopSystem.exists_sliceTerm`.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι) [Fintype ι] [DecidableEq ι]
  {f : (ι → ℍ[ℝ]) → ℝ} [T2Space N] [BoundarylessManifold I N] [SigmaCompactSpace N]

section Boxes

variable {κ : ι → Type*} [∀ k, Fintype (κ k)] {b : ∀ i : Σ k, κ k, Box T (S.loop i.1)}
  {χ : (Σ k, κ k) → ℝ × Plane → ℝ}

omit [SigmaCompactSpace N] in
/-- **The pairings of sums of fields in boxes** are integrals over the loops. -/
theorem integral_inner_sum_spread (hf : ContDiff ℝ ∞ f) (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hχc : ∀ i, HasCompactSupport (χ i)) (hχb : ∀ i, tsupport (χ i) ⊆ (b i).map.source)
    (hχt : ∀ i, ∀ p ∈ tsupport (χ i), p.1 ∈ Icc Real.pi (4 * Real.pi + S.width))
    (hχS : ∀ i, ∀ p ∈ tsupport (χ i), p.2 ∈ S.core) {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) (ha : F.IsConnection a) :
    ∫ x, ⟪∑ i, S.spread (b i) (fun p => χ i p • S.field f i.1 A p) x, a x⟫ ∂T.volume =
      ∑ k, ∫ p, (∑ j, χ ⟨k, j⟩ p) * ⟪S.field f k A p, S.form k a p⟫ := by
  have hfield (k : ι) : ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) => S.field f k A z.2 :=
    S.contDiff_field k hf (A := fun _ : ℝ => A) fun j => (hA.path.isSmooth j).mono fun z hz => hz.2
  have hfield' (k : ι) : Continuous (S.field f k A) :=
    ((hfield k).comp (contDiff_prodMk_right (0 : ℝ))).continuous
  have hsm (i) : F.forms.IsSmooth (S.spread (b i) fun p => χ i p • S.field f i.1 A p) :=
    (S.isSmoothFamily_spread_smul (b i) (hχ i) (hχc i) (hχb i) (fun p hp => S.mem_domain
      ⟨(neg_nonpos.2 S.width_pos.le).trans (Real.pi_pos.le.trans (hχt i p hp).1), (hχt i p hp).2⟩
        (hχS i p hp)) (w := fun _ : ℝ => S.field f i.1 A) (hfield i.1)).isSmooth (mem_univ 0)
  have h0 (i) : HasCompactSupport (S.spread (b i) fun p => χ i p • S.field f i.1 A p) :=
    HasCompactSupport.intro ((hχc i).isCompact.image (S.contMDiff_loop i.1).continuous)
      fun x hx => (b i).push_eq_zero (K := tsupport (χ i)) (fun p hp => by
        simp only [image_eq_zero_of_notMem_tsupport hp, zero_smul, map_zero]) hx
  have h1 (i) : ∫ x, ⟪S.spread (b i) (fun p => χ i p • S.field f i.1 A p) x, a x⟫ ∂T.volume =
      ∫ p, χ i p * ⟪S.field f i.1 A p, S.form i.1 a p⟫ := by
    rw [S.integral_inner_spread (b i) (fun p hp => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hp (hχb i h), zero_smul])
        (hsm i).stronglyMeasurable ha.1.stronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    by_cases hp : p ∈ tsupport (χ i)
    · have h3 : S.form i.1 a p = (S.gauge i.1).along a p := by
        rw [form, S.bump_eq_one ⟨(neg_nonpos.2 S.width_pos.le).trans (Real.pi_pos.le.trans
          (hχt i p hp).1), (hχt i p hp).2⟩ (hχS i p hp), one_smul]
      simp only [h3, real_inner_smul_left]
    · simp only [image_eq_zero_of_notMem_tsupport hp, zero_smul, inner_zero_left, zero_mul]
  have h4 (i) : Integrable fun p => χ i p * ⟪S.field f i.1 A p, S.form i.1 a p⟫ :=
    ((hχ i).continuous.mul ((hfield' i.1).inner
      (S.contDiff_form_const i.1 ha.1).continuous)).integrable_of_hasCompactSupport
        (hχc i).mul_right
  simp only [sum_inner]
  rw [integral_finsetSum _ fun i _ => ((hsm i).contMDiff_inner
    ha.1).continuous.integrable_of_hasCompactSupport ((h0 i).mono fun x hx hx' => hx (by
      simp only [hx', inner_zero_left])), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [h1, Finset.sum_mul]
  exact (integral_finsetSum _ fun j _ => h4 ⟨k, j⟩).symm

end Boxes

omit [CompleteSpace E] [Fintype ι] [DecidableEq ι] [SigmaCompactSpace N] in
/-- **Boxes** for a function with compact support. -/
theorem exists_boxes (k : ι) {ρ : ℝ × Plane → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρS : ∀ p ∈ tsupport ρ, p.2 ∈ S.core) : ∃ (κ : Type) (_ : Fintype κ)
      (b : κ → Box T (S.loop k)) (χ : κ → ℝ × Plane → ℝ), (∀ i, ContDiff ℝ ∞ (χ i)) ∧
        (∀ i, tsupport (χ i) ⊆ tsupport ρ ∩ (b i).map.source) ∧ ∀ p, ∑ i, χ i p = ρ p := by
  have hd : finrank ℝ (ℝ × Plane) = finrank ℝ E := by
    have h1 := finrank_eq_card_basis
      ((T.isLocalFrameOn _).toBasisAt (T.mem_source_index (S.loop k 0)))
    rw [show finrank ℝ E = _ from h1]
    simp
  have : (volume : Measure (ℝ × Plane)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  choose b hb using fun p : tsupport ρ => exists_box T (S.contMDiff_loop k) hd
    (S.injective_mfderiv k (S.norm_lt (hρS p p.2)).le) Filter.univ_mem
  obtain ⟨s, hs⟩ := hρc.isCompact.elim_finite_subcover (fun p => (b p).map.source)
    (fun p => (b p).map.open_source) fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, (hb _).1⟩
  obtain ⟨e, he⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × Plane)
    (isClosed_tsupport ρ) (fun p : s => (b p).map.source) (fun p => (b p).map.open_source)
      fun p hp => by simpa using hs hp
  refine ⟨s, inferInstance, fun i => b i, fun i p => e i p * ρ p, fun i =>
    (e i).contMDiff.contDiff.mul hρ, fun i => subset_inter tsupport_mul_subset_right
      (tsupport_mul_subset_left.trans (he i)), fun p => ?_⟩
  simp only [← Finset.sum_mul]
  by_cases hp : p ∈ tsupport ρ
  · rw [← finsum_eq_sum_of_fintype, e.sum_eq_one hp, one_mul]
  · simp only [image_eq_zero_of_notMem_tsupport hp, mul_zero]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [Fintype ι]
  [DecidableEq ι] [SigmaCompactSpace N] in
/-- **Invariant functions of the holonomies** are gauge invariant. -/
theorem apply_holonomy_gaugeTransform
    (hinv : ∀ u : ℍ[ℝ], ‖u‖ = 1 → ∀ x, f (fun k => u * x k * star u) = f x)
    {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A) {u : N → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup) {y : Plane} (hy : y ∈ S.core) :
    f (S.holonomy (F.gaugeTransform u A) y) = f (S.holonomy A y) := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨k⟩⟩
  · exact congrArg f (Subsingleton.elim _ _)
  set g := (S.gauge k).turn (0, y) (u (S.loop k (0, y)))
  have hg : ‖g‖ = 1 := ((S.gauge k).turn (0, y)).norm_map _ |>.trans (hu.2 _)
  have hgg : g * star g = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hg]
    simp
  rw [← hinv g hg]
  refine congrArg f (funext fun j => ?_)
  have h0 : F.defect A (F.gaugeTransform u A) u = 0 := funext fun x =>
    QuaternionBundle.defect_gaugeTransform (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x)
  have h1 := S.enorm_mul_holonomy_sub_le j hA (hA.gaugeTransform hu) hu.1 (C := 0)
    (fun p => by simp [h0, form, LoopGauge.along_apply]) k hy
  rw [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, enorm_eq_zero] at h1
  rw [sub_eq_zero.1 h1, mul_assoc, hgg, mul_one]

variable {ψ : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
  (hinv : ∀ u : ℍ[ℝ], ‖u‖ = 1 → ∀ x, f (fun k => u * x k * star u) = f x)
  (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ S.core)

/-- **The average of an invariant function** of the holonomies as a slice term, from a field with
the pairings of its gradient. -/
def averageTerm {B : ℝ≥0} (hB : ∀ x, ‖x‖ ≤ 1 → |f x| ≤ B) (Q : SliceField F)
    (hQ : ∀ A a, F.IsConnection A → F.IsConnection a → ∫ x, ⟪Q.toFun A x, a x⟫ ∂T.volume =
      ∑ k, ∫ p : ℝ × Plane, (GaugeAnalysis.timeCut S.width (p.1 - 2 * Real.pi) * ψ p.2) *
        ⟪S.field f k A p, S.form k a p⟫) : SliceTerm F :=
  .ofField Q (fun A => ∫ y, ψ y * f (S.holonomy A y)) ((∫ y, |ψ y|).toNNReal * B)
    (fun A hA => by
      have h1 : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
      have h2 : ‖∫ y, ψ y * f (S.holonomy A y)‖ ≤ ∫ y, |ψ y| * B :=
        norm_integral_le_of_norm_le (h1.abs.mul_const _) (ae_of_all _ fun y => ?_)
      · rw [integral_mul_const] at h2
        rw [NNReal.coe_mul]
        exact h2.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) B.2)
      · by_cases hy : y ∈ tsupport ψ
        · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB _ ?_) (norm_nonneg _))
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (S.norm_holonomy j hA (hψS hy)).le
        · simp [image_eq_zero_of_notMem_tsupport hy])
    (fun A hA u hu => integral_congr_ae (ae_of_all _ fun y => by
      by_cases hy : y ∈ tsupport ψ
      · simp only [S.apply_holonomy_gaugeTransform hinv hA hu (hψS hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]))
    fun A hA t => (S.hasDerivAt_integral_holonomy hf hinv hψ hψc hψS hA t).congr_deriv
      (hQ _ _ (hA.isConnection t) (hA.velocity.isConnection t)).symm

include hf hinv hψ hψc hψS

/-- **Averages of invariant functions of the holonomies** are slice terms.  Their majorants are
averages in the solid tori. -/
theorem exists_sliceTerm :
    ∃ P : SliceTerm F, (P.IsSmoothTerm ∧ DependsOn P.majorant.toFun S.tori) ∧
      ∀ A, P.function A = ∫ y, ψ y * f (S.holonomy A y) := by
  set ρ : ℝ × Plane → ℝ := fun p => GaugeAnalysis.timeCut S.width (p.1 - 2 * Real.pi) * ψ p.2
  have hρ : ContDiff ℝ ∞ ρ := ((GaugeAnalysis.contDiff_timeCut S.width).comp
    (contDiff_fst.sub contDiff_const)).mul (hψ.comp contDiff_snd)
  have hρK : tsupport ρ ⊆ Icc Real.pi (4 * Real.pi + S.width) ×ˢ tsupport ψ := by
    refine closure_minimal (fun p hp => ⟨?_, subset_tsupport _ fun h => hp ?_⟩)
      (isClosed_Icc.prod (isClosed_tsupport ψ))
    · by_contra h
      refine hp (mul_eq_zero_of_left (GaugeAnalysis.timeCut_eq_zero S.width_pos fun h' => h ?_) _)
      exact ⟨by linarith [h'.1, S.width_le], by linarith [h'.2]⟩
    · exact mul_eq_zero_of_right _ h
  have hρc : HasCompactSupport ρ :=
    (isCompact_Icc.prod hψc.isCompact).of_isClosed_subset (isClosed_tsupport ρ) hρK
  choose κ hκ b χ hχ hχb hχρ using fun k => S.exists_boxes k hρ hρc fun p hp => hψS (hρK hp).2
  have hχc (i : Σ k, κ k) : HasCompactSupport (χ i.1 i.2) :=
    hρc.isCompact.of_isClosed_subset (isClosed_tsupport _) fun p hp => (hχb i.1 i.2 hp).1
  have hχt (i : Σ k, κ k) (p) (hp : p ∈ tsupport (χ i.1 i.2)) := hρK (hχb i.1 i.2 hp).1
  choose P hPs hP using fun i : Σ k, κ k => S.exists_isSmoothTerm (b i.1 i.2) hf hinv
    (hχ i.1 i.2) (hχc i) (fun p hp => (hχb i.1 i.2 hp).2) (fun p hp => (hχt i p hp).1)
      fun p hp => hψS (hχt i p hp).2
  obtain ⟨Q, hQs, hQ⟩ := SliceField.IsSmoothTerm.exists_sum Finset.univ fun i _ => hPs i
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ι → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨S.averageTerm hf hinv hψ hψc hψS (B := B.toNNReal) (fun x hx => (hB x
    (mem_closedBall_zero_iff.2 hx)).trans (Real.le_coe_toNNReal B)) Q fun A a hA ha => ?_,
      ⟨SliceTerm.isSmoothTerm_ofField hQs.1, hQs.2⟩, fun A => rfl⟩
  simp only [hQ, hP, Finset.sum_apply]
  rw [S.integral_inner_sum_spread (b := fun i => b i.1 i.2) (χ := fun i => χ i.1 i.2) hf
    (fun i => hχ i.1 i.2) hχc (fun i p hp => (hχb i.1 i.2 hp).2) (fun i p hp => (hχt i p hp).1)
      (fun i p hp => hψS (hχt i p hp).2) hA ha]
  simp only [hχρ]
  rfl

end FurtherProofs.InstantonKnot.LoopSystem
