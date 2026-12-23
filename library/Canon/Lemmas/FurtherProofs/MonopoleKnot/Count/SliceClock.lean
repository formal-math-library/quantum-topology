/-
Clocks on the slices of an end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.SlabField
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseInvariants
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular

/-!
# Clocks

Smooth functions of invariant functions are invariant.  As invariant functions tell the classes of
critical points apart, there is for each class a function which is zero near it and one near all
others.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsInvariantFunction.comp`: functions of functions.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsInvariantFunction.exists_forall_mem`: values near a
  pair.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isClock`: clocks.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Smooth functions of invariant functions are invariant functions. -/
theorem IsInvariantFunction.comp {ι : Type*} [Fintype ι] {f : ι → MonopoleFloer.Field D.Slice → ℝ}
    (hf : ∀ i, D.IsInvariantFunction (f i)) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) :
    D.IsInvariantFunction fun x => F fun i => f i x where
  apply_gaugeField hx hg := congrArg F (funext fun i => (hf i).apply_gaugeField hx hg)
  exists_contDiff := by
    choose c hc h using fun i => (hf i).exists_contDiff
    exact ⟨fun w => F fun i => c i w, hF.comp (contDiff_pi.2 hc), fun x hx w hw =>
      congrArg F (funext fun i => h i x hx w hw)⟩

/-- The norm of a pair in `L²`. -/
theorem norm_toSection_le {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {w : Lp SlicePair 2 D.metric.volume} (hw : w =ᵐ[D.metric.volume] D.toSection (0, x)) :
    ‖w‖ ≤ fieldNorm D.frame 0 x := by
  have h0 : 0 ≤ fieldNorm D.frame 0 x := Real.sqrt_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) h0).1 ?_
  have hc : Continuous fun y => ‖x.2 y‖ ^ 2 + ∑ i, x.1 y i ^ 2 :=
    (hx.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      (continuous_pi_iff.1 hx.1.continuous i).pow 2)
  rw [fieldNorm_zero_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_mono_of_nonneg (μ := frameVolume D.frame)
    (ae_of_all _ fun y => real_inner_self_nonneg)
    (integrable_frameVolume D.isLocalFrameOn hc) ?_
  filter_upwards [hw] with y hy
  have h1 := inner_extendedSection (0, x) (0, x) y
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  rw [real_inner_self_eq_norm_sq, hy, norm_toSection, h1]
  have h2 : 0 ≤ ∑ i, x.1 y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [← sq, Pi.zero_apply]
  linarith

/-- **The values of an invariant function** near a pair are near that at the pair. -/
theorem IsInvariantFunction.exists_forall_mem {f : MonopoleFloer.Field D.Slice → ℝ}
    (hf : D.IsInvariantFunction f) {y : MonopoleFloer.Field D.Slice} (hy : IsSmoothField y)
    {U : Set ℝ} (hU : U ∈ 𝓝 (f y)) : ∃ δ > 0, ∀ x, IsSmoothField x → ∀ g ∈ gaugeGroup D.Slice,
      ∀ h ∈ gaugeGroup D.Slice, fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g x -
        gaugeField D.isLocalFrameOn D.field h y) ≤ δ → f x ∈ U := by
  obtain ⟨c, hc, h1⟩ := hf.exists_contDiff
  have hL {x} (hx : IsSmoothField x) : ∃ w : Lp SlicePair 2 D.metric.volume,
      w =ᵐ[D.metric.volume] D.toSection (0, x) :=
    ⟨_, ((D.isSmooth_toSection ⟨contMDiff_const, hx⟩).memLp 2 (.of_compactSpace _)).coeFn_toLp⟩
  obtain ⟨w, hw⟩ := hL hy
  rw [h1 y hy w hw] at hU
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (hc.continuous.continuousAt hU)
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  refine ⟨δ / 2, half_pos hδ, fun x hx g hg h hh hle => ?_⟩
  have hh' := inv_mem_gaugeGroup hh
  set x' := gaugeField D.isLocalFrameOn D.field (fun y => (h y)⁻¹)
    (gaugeField D.isLocalFrameOn D.field g x) with hx'
  have h3 : x' - y = turnField D.isLocalFrameOn D.field (fun y => (h y)⁻¹)
      (gaugeField D.isLocalFrameOn D.field g x - gaugeField D.isLocalFrameOn D.field h y) := by
    have h4 := gaugeField_add_smul (he := D.isLocalFrameOn) (u := D.field) (g := fun y => (h y)⁻¹)
      (gaugeField D.isLocalFrameOn D.field h y) (gaugeField D.isLocalFrameOn D.field g x -
        gaugeField D.isLocalFrameOn D.field h y) 1
    have h5 : (fun y => h y * (h y)⁻¹) = fun _ => 1 := funext fun y =>
      mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hh.2 y]))
    rw [one_smul, one_smul, add_sub_cancel, gaugeField_gaugeField D.field_ne_zero hh' hh, h5,
      gaugeField_one] at h4
    rw [hx', h4, add_sub_cancel_left]
  have hxs := isSmoothField_gaugeField hn hg hx
  have hxs' := isSmoothField_gaugeField hn hh' hxs
  obtain ⟨w', hw'⟩ := hL hxs'
  rw [← hf.apply_gaugeField hx hg, ← hf.apply_gaugeField hxs hh', h1 _ hxs' w' hw']
  refine h2 (Metric.mem_ball.2 ?_)
  rw [dist_eq_norm]
  have h4 : D.toSection (0, x' - y) + D.toSection (0, y) = D.toSection (0, x') := by
    rw [← toSection_add, Prod.mk_add_mk, add_zero, sub_add_cancel]
  have h5 : (w' - w : Lp SlicePair 2 D.metric.volume) =ᵐ[D.metric.volume]
      D.toSection (0, x' - y) := by
    filter_upwards [Lp.coeFn_sub w' w, hw, hw'] with z hz hz1 hz2
    rw [hz, Pi.sub_apply, hz1, hz2, ← h4, Pi.add_apply, add_sub_cancel_right]
  refine (norm_toSection_le ⟨hxs'.1.sub hy.1, hxs'.2.sub hy.2⟩ h5).trans_lt ?_
  rw [h3, fieldNorm_zero_turnField D.field_ne_zero hh']
  exact hle.trans_lt (half_lt_self hδ)

/-- A pair near a class is near a transform of each of its monopoles. -/
private theorem IsNear.exists_gaugeField {δ : ℝ} {x y : MonopoleFloer.Field D.Slice}
    {s : D.CriticalClass} (h : D.IsNear δ x s) (hy : s.IsRepresentedBy y) :
    ∃ g ∈ gaugeGroup D.Slice, ∃ h ∈ gaugeGroup D.Slice,
      fieldNorm D.frame 0 (gaugeField D.isLocalFrameOn D.field g x -
        gaugeField D.isLocalFrameOn D.field h y) ≤ δ := by
  obtain ⟨y', hy', g, hg, hle⟩ := h
  obtain ⟨h, hh, rfl⟩ := hy.iff.1 hy'
  exact ⟨g, hg, h, hh, hle⟩

/-- **There are clocks** for each class of critical points. -/
theorem exists_isClock [Finite D.CriticalClass] (s : D.CriticalClass) :
    ∃ f, D.IsInvariantFunction f ∧ D.IsClock f s := by
  classical
  have := Fintype.ofFinite D.CriticalClass
  choose y hys using fun s' : D.CriticalClass => s'.exists_isRepresentedBy
  have hy (s') := (hys s').isMonopole
  have h1 (i : {s' // s' ≠ s}) : ∃ f, D.IsInvariantFunction f ∧ f (y s) ≠ f (y i) :=
    exists_isInvariantFunction_ne (hy s).smooth (hy i).smooth fun g hg he =>
      i.2 ((hys i).eq ((hys s).iff.2 ⟨g, hg, he.symm⟩))
  choose f hf hne using h1
  let r (i : {s' // s' ≠ s}) (t : ℝ) : ℝ :=
    3 * (t - f i (y s)) ^ 2 / (f i (y i) - f i (y s)) ^ 2 - 1
  have hr (i) : ContDiff ℝ 2 (r i) := by fun_prop
  have h2 (i) : ∃ δ > 0, ∀ x, IsSmoothField x → (D.IsNear δ x s → r i (f i x) ≤ 0) ∧
      (D.IsNear δ x i → 1 ≤ r i (f i x)) := by
    have h3 : 0 < (f i (y i) - f i (y s)) ^ 2 := by
      have := sub_ne_zero.2 (hne i).symm
      positivity
    have h4 : r i (f i (y s)) < 0 := by simp [r]
    have h5 : 1 < r i (f i (y i)) := by
      simp only [r]
      rw [mul_div_assoc, div_self h3.ne']
      norm_num
    obtain ⟨δ, hδ, h4⟩ := (hf i).exists_forall_mem (hy s).smooth
      ((hr i).continuous.continuousAt (Iic_mem_nhds h4))
    obtain ⟨δ', hδ', h5⟩ := (hf i).exists_forall_mem (hy i).smooth
      ((hr i).continuous.continuousAt (Ici_mem_nhds h5))
    refine ⟨min δ δ', lt_min hδ hδ', fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨g, hg, k, hk, hle⟩ := h.exists_gaugeField (hys s)
      exact h4 x hx g hg k hk (hle.trans (min_le_left _ _))
    · obtain ⟨g, hg, k, hk, hle⟩ := h.exists_gaugeField (hys i)
      exact h5 x hx g hg k hk (hle.trans (min_le_right _ _))
  choose δ hδ h3 using h2
  obtain ⟨δ₀, h5, h4⟩ := ((Filter.eventually_all.2 fun i => Ioc_mem_nhdsGT (hδ i)).and
    self_mem_nhdsWithin).exists
  have hmono {δ δ'} {x} {s' : D.CriticalClass} (h : δ ≤ δ') (hx : D.IsNear δ x s') :
      D.IsNear δ' x s' := by
    obtain ⟨y, hy, g, hg, hle⟩ := hx
    exact ⟨y, hy, g, hg, hle.trans h⟩
  refine ⟨_, .comp hf (F := fun v => 1 - ∏ i, (1 - Real.smoothTransition (r i (v i)))) ?_, δ₀, h4,
    fun x hx => ⟨fun h => ?_, fun s' hs' h => ?_⟩⟩
  · refine contDiff_const.sub (contDiff_prod fun i _ => contDiff_const.sub ?_)
    exact (Real.smoothTransition.contDiff (n := 2)).comp ((hr i).comp (contDiff_apply ℝ ℝ i))
  · simp [Real.smoothTransition.zero_of_nonpos ((h3 _ x hx).1 (hmono (h5 _).2 h))]
  · refine (congrArg (1 - ·) (Finset.prod_eq_zero (Finset.mem_univ ⟨s', hs'⟩)
      (sub_eq_zero.2 ?_))).trans (sub_zero 1)
    exact (Real.smoothTransition.one_of_one_le ((h3 ⟨s', hs'⟩ x hx).2 (hmono (h5 _).2 h))).symm

end FurtherProofs.MonopoleKnot.SliceDatum
