/-
Riemannian manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion

/-!
# Cylindrical ends

A cylindrical end of a Riemannian manifold is an open set which is identified with one half of the
cylinder over a closed manifold: the half of positive times, or that of negative times.  So the
cylinder itself has two ends with the same slice, and no orientation has to be reversed.

A bundle over the slice belongs to a bundle over the manifold if its pull-back to the cylinder is
identified with the latter in the sense of
`FurtherProofs.InstantonKnot.MetricBundle.IsIdentification`.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.End`: cylindrical ends.
* `FurtherProofs.InstantonKnot.MetricFrame.End.pull`: functions on the end as functions on the
  cylinder.
* `FurtherProofs.InstantonKnot.IsEndSystem`: the ends make up the complement of a compact set,
  with an exhaustion which is the time on them.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.End.isSmooth_pull`,
  `FurtherProofs.InstantonKnot.MetricFrame.End.deriv_pull`: sections and their derivatives.
* `FurtherProofs.InstantonKnot.IsEndSystem.isExhaustion`: the exhaustion has bounded derivatives.
* `FurtherProofs.InstantonKnot.IsEndSystem.setIntegral_eq_sum`: integrals over the ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']

/-- A cylindrical end of a Riemannian manifold. -/
structure MetricFrame.End (J : ModelWithCorners ℝ E' H') (T : MetricFrame I M (n + 1)) where
  /-- The slice, a closed manifold. -/
  Slice : Type
  [topologicalSpace : TopologicalSpace Slice]
  [chartedSpace : ChartedSpace H' Slice]
  [isManifold : IsManifold J ∞ Slice]
  [compactSpace : CompactSpace Slice]
  [t2Space : T2Space Slice]
  /-- The metric of the slice. -/
  frame : MetricFrame J Slice n
  /-- The sign of the times on the end. -/
  sign : ℝ
  sign_mul_self : sign * sign = 1
  /-- The identification of one half of the cylinder with the end. -/
  map : OpenPartialHomeomorph (ℝ × Slice) M
  mem_source_map (p : ℝ × Slice) : p ∈ map.source ↔ 0 < sign * p.1
  isIdentification : frame.cylinder.IsIdentification T map

variable {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M (n + 1)}

namespace MetricFrame.End

variable (e : T.End J)

instance : TopologicalSpace e.Slice := e.topologicalSpace

instance : ChartedSpace H' e.Slice := e.chartedSpace

instance : IsManifold J ∞ e.Slice := e.isManifold

instance : CompactSpace e.Slice := e.compactSpace

instance : T2Space e.Slice := e.t2Space

instance : MeasurableSpace e.Slice := borel _

instance : BorelSpace e.Slice := ⟨rfl⟩

instance [FiniteDimensional ℝ E'] : SecondCountableTopology e.Slice :=
  have := J.secondCountableTopology
  ChartedSpace.secondCountable_of_sigmaCompact H' e.Slice

theorem abs_sign : |e.sign| = 1 := by
  have h := e.sign_mul_self
  rw [← abs_mul_abs_self] at h
  nlinarith [abs_nonneg e.sign]

section Pull

variable {V : Type*} [Zero V]

/-- A function on the end as one on the cylinder, with value zero at the other times. -/
def pull (u : M → V) : ℝ × e.Slice → V := e.map.source.indicator (u ∘ e.map)

variable {e} {p : ℝ × e.Slice} (u : M → V)

theorem pull_apply (hp : p ∈ e.map.source) : e.pull u p = u (e.map p) := indicator_of_mem hp _

theorem pull_norm_sq {W : Type*} [NormedAddCommGroup W] (u : M → W) :
    e.pull (fun x => ‖u x‖ ^ 2) = fun p => ‖e.pull u p‖ ^ 2 :=
  indicator_comp_of_zero (g := fun v : W => ‖v‖ ^ 2) (f := u ∘ e.map) (by simp)

theorem pull_eventuallyEq (hp : p ∈ e.map.source) : e.pull u =ᶠ[𝓝 p] u ∘ e.map := by
  filter_upwards [e.map.open_source.mem_nhds hp] with q hq using pull_apply u hq

/-- A function which vanishes at small times vanishes near all other times of the cylinder. -/
theorem pull_eventuallyEq_zero {u : M → V} {δ : ℝ}
    (h0 : ∀ p ∈ e.map.source, e.sign * p.1 ≤ δ → u (e.map p) = 0) (hp : e.sign * p.1 < δ) :
    e.pull u =ᶠ[𝓝 p] 0 := by
  have h1 : Continuous fun q : ℝ × e.Slice => e.sign * q.1 := by fun_prop
  filter_upwards [(isOpen_Iio.preimage h1).mem_nhds hp] with q hq
  by_cases hq' : q ∈ e.map.source
  · exact (pull_apply u hq').trans (h0 q hq' (le_of_lt hq))
  · exact indicator_of_notMem hq' _

end Pull

variable {e} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle e.frame.cylinder V}
  (hF : F'.IsIdentification F e.map) {u : M → V} (hu : F.IsSmooth u) {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ p ∈ e.map.source, e.sign * p.1 ≤ δ → u (e.map p) = 0)
include hF hu hδ h0

/-- A smooth section which vanishes at small times is smooth on the cylinder. -/
theorem isSmooth_pull : F'.IsSmooth (e.pull u) := MetricBundle.isSmooth_iff.2 fun p => by
  rcases lt_or_ge (e.sign * p.1) δ with hp | hp
  · exact (MetricBundle.isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq
      (pull_eventuallyEq_zero h0 hp)
  · have hp' := (e.mem_source_map p).2 (hδ.trans_le hp)
    refine MetricBundle.IsSmoothAt.congr_of_eventuallyEq ?_ (pull_eventuallyEq u hp')
    exact (hF.contMDiffAt_read_comp_iff hp' (T.mem_source_index _)
      (e.frame.cylinder.mem_source_index p)).2 (hu.isSmoothAt _)

/-- Its derivatives are those on the end. -/
theorem deriv_pull (i : Fin (n + 1)) : F'.deriv i (e.pull u) = e.pull (F.deriv i u) := by
  have hd {f g : ℝ × e.Slice → V} {p : ℝ × e.Slice} (h : f =ᶠ[𝓝 p] g) :
      F'.deriv i f p = F'.deriv i g p := by
    have h1 : F'.read (e.frame.cylinder.index p) f =ᶠ[𝓝 p]
      F'.read (e.frame.cylinder.index p) g := h.mono fun y hy => congrArg _ hy
    rw [MetricBundle.deriv, MetricBundle.deriv, frameDeriv, frameDeriv, h1.mfderiv_eq,
      h1.self_of_nhds]
  funext p
  by_cases hp : p ∈ e.map.source
  · rw [hd (pull_eventuallyEq u hp), hF.deriv_comp hp (hu.isDiffAt _), pull_apply _ hp]
  · rw [hd (pull_eventuallyEq_zero h0 ((not_lt.1 fun h => hp ((e.mem_source_map p).2 h)).trans_lt
      hδ)), pull, indicator_of_notMem hp]
    exact MetricBundle.deriv_eq_zero_of_notMem_tsupport i (by simp)

end MetricFrame.End

variable {κ : Type*}

/-- The ends `Φ k` are disjoint and make up the part of the manifold where the exhaustion `τ` is
positive, and `τ` is the time on them, up to the sign. -/
structure IsEndSystem (τ : M → ℝ) (Φ : κ → T.End J) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ τ
  isCompact_le (R : ℝ) : IsCompact {x | τ x ≤ R}
  apply_map (k : κ) (p : ℝ × (Φ k).Slice) :
    p ∈ (Φ k).map.source → τ ((Φ k).map p) = (Φ k).sign * p.1
  iUnion_target : ⋃ k, (Φ k).map.target = {x | 0 < τ x}
  disjoint : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target)

namespace IsEndSystem

variable {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
include h

/-- The points of the ends. -/
theorem exists_map_eq {x : M} (hx : 0 < τ x) : ∃ k, ∃ p ∈ (Φ k).map.source, (Φ k).map p = x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ hx : x ∈ ⋃ k, (Φ k).map.target)
  exact ⟨k, _, (Φ k).map.map_target hk, (Φ k).map.right_inv hk⟩

/-- **The exhaustion has bounded derivatives.** -/
theorem exists_frameDeriv_le [FiniteDimensional ℝ E] :
    ∃ B, ∀ x i, |frameDeriv T.frame i τ x| ≤ B := by
  obtain ⟨B, hB⟩ := (MetricBundle.isSmooth_trivial (T := T).2 h.contMDiff).exists_norm_deriv_le
    (h.isCompact_le 0)
  refine ⟨max B 1, fun x i => ?_⟩
  rcases le_or_gt (τ x) 0 with hx | hx
  · have h1 := hB x hx i
    rw [MetricBundle.deriv_trivial] at h1
    exact h1.trans (le_max_left _ _)
  · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx
    have h1 : τ ∘ (Φ k).map =ᶠ[𝓝 p] fun q => (Φ k).sign * q.1 := by
      filter_upwards [(Φ k).map.open_source.mem_nhds hp] with q hq
      exact h.apply_map k q hq
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun q : ℝ × (Φ k).Slice =>
        (Φ k).sign * q.1) p :=
      (contMDiffAt_const.mul contMDiffAt_fst).mdifferentiableAt (n := 1) one_ne_zero
    have h3 : frameDeriv T.frame i τ ((Φ k).map p) =
        frameDeriv (cylinderFrame (Φ k).frame.frame) i (fun q => (Φ k).sign * q.1) p := by
      rw [← (Φ k).isIdentification.frameDeriv_comp hp i (h.contMDiff.mdifferentiableAt (by simp)),
        frameDeriv, h1.mfderiv_eq]
      rfl
    rw [h3]
    refine le_trans ?_ (le_max_right _ _)
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [frameDeriv_cylinderFrame_zero h2]
      simpa using (Φ k).abs_sign.le
    · rw [frameDeriv_cylinderFrame_succ h2]
      show |frameDeriv _ i (fun _ => (Φ k).sign * p.1) p.2| ≤ 1
      rw [frameDeriv_fun_const, abs_zero]
      exact zero_le_one

theorem isExhaustion [FiniteDimensional ℝ E] : PropertyP.IsExhaustion T.frame τ :=
  ⟨h.contMDiff, h.isCompact_le, h.exists_frameDeriv_le⟩

/-- A function with compact support which vanishes at small times has compact support on the
cylinders. -/
theorem hasCompactSupport_pull {V : Type*} [Zero V] {u : M → V} (hu : HasCompactSupport u) {δ : ℝ}
    (hδ : 0 < δ) (h0 : ∀ x, τ x ≤ δ → u x = 0) (k : κ) : HasCompactSupport ((Φ k).pull u) := by
  set K : Set M := tsupport u ∩ ({x | δ ≤ τ x} ∩ (⋃ l ∈ {l | l ≠ k}, (Φ l).map.target)ᶜ)
  have hK : IsCompact K := hu.isCompact.inter_right
    ((isClosed_le continuous_const h.contMDiff.continuous).inter
      (isOpen_biUnion fun l _ => (Φ l).map.open_target).isClosed_compl)
  have hKk : K ⊆ (Φ k).map.target := fun x hx => by
    obtain ⟨l, p, hp, rfl⟩ := h.exists_map_eq (hδ.trans_le hx.2.1)
    rcases eq_or_ne l k with rfl | hl
    · exact (Φ l).map.map_source hp
    · exact absurd (mem_biUnion (show l ∈ {l | l ≠ k} from hl) ((Φ l).map.map_source hp)) hx.2.2
  refine HasCompactSupport.intro
    (hK.image_of_continuousOn ((Φ k).map.continuousOn_symm.mono hKk)) fun p hp => ?_
  by_contra hne
  have hpk : p ∈ (Φ k).map.source := mem_of_indicator_ne_zero hne
  have hu' : u ((Φ k).map p) ≠ 0 := fun h1 => hne ((MetricFrame.End.pull_apply u hpk).trans h1)
  refine hp ⟨(Φ k).map p, ⟨subset_tsupport u hu', le_of_lt (not_le.1 fun h1 => hu' (h0 _ h1)),
    fun h1 => ?_⟩, (Φ k).map.left_inv hpk⟩
  obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h1
  exact disjoint_left.1 (h.disjoint hl) hl' ((Φ k).map.map_source hpk)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [Fintype κ]

/-- **Integrals over the ends.** -/
theorem setIntegral_eq_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : M → W}
    (hf : Integrable f T.volume) : ∫ x in {x | 0 < τ x}, f x ∂T.volume =
      ∑ k, ∫ p, (Φ k).pull f p ∂(Φ k).frame.cylinder.volume := by
  rw [← h.iUnion_target, integral_iUnion_fintype
    (fun k => (Φ k).map.open_target.measurableSet) h.disjoint fun k => hf.integrableOn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (Φ k).isIdentification.integral_comp hf.aestronglyMeasurable,
    ← integral_indicator (Φ k).map.open_source.measurableSet]
  rfl

end IsEndSystem

end FurtherProofs.InstantonKnot
