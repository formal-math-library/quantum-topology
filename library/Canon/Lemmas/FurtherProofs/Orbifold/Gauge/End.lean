/-
Riemannian orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Cylindrical ends of orbifolds

A cylindrical end of a Riemannian orbifold is an open set which is identified with one half of the
cylinder over a closed orbifold: the half of positive times, or that of negative times.  So the
cylinder itself has two ends with the same slice, and no orientation has to be reversed.

A bundle over the slice belongs to a bundle over the orbifold if its pull-back to the cylinder is
identified with the latter in the sense of
`FurtherProofs.Orbifold.MetricBundle.IsIdentification`.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.End`: cylindrical ends.
* `FurtherProofs.Orbifold.MetricFrame.End.pull`: functions on the end as functions on the
  cylinder.
* `FurtherProofs.Orbifold.IsEndSystem`: the ends make up the complement of a compact set, with an
  exhaustion which is the time on them.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']

/-- A cylindrical end of a Riemannian orbifold. -/
structure MetricFrame.End (J : ModelWithCorners ℝ E' H') (T : MetricFrame I X (n + 1)) where
  /-- The slice, a closed orbifold. -/
  Slice : Type
  [topologicalSpace : TopologicalSpace Slice]
  [orbifoldSpace : OrbifoldSpace J Slice]
  [compactSpace : CompactSpace Slice]
  [t2Space : T2Space Slice]
  /-- The metric of the slice. -/
  frame : MetricFrame J Slice n
  /-- The sign of the times on the end. -/
  sign : ℝ
  sign_mul_self : sign * sign = 1
  /-- The identification of one half of the cylinder with the end. -/
  map : OpenPartialHomeomorph (ℝ × Slice) X
  mem_source_map (p : ℝ × Slice) : p ∈ map.source ↔ 0 < sign * p.1
  isIdentification : frame.cylinder.IsIdentification T map

variable {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I X (n + 1)}

namespace MetricFrame.End

variable (e : T.End J)

instance : TopologicalSpace e.Slice := e.topologicalSpace

instance : OrbifoldSpace J e.Slice := e.orbifoldSpace

instance : CompactSpace e.Slice := e.compactSpace

instance : T2Space e.Slice := e.t2Space

instance : MeasurableSpace e.Slice := borel _

instance : BorelSpace e.Slice := ⟨rfl⟩

instance : SecondCountableTopology e.Slice :=
  (isOpenQuotientMap_proj J e.Slice).isQuotientMap.secondCountableTopology isOpenMap_proj

theorem abs_sign : |e.sign| = 1 := by
  have h := e.sign_mul_self
  rw [← abs_mul_abs_self] at h
  nlinarith [abs_nonneg e.sign]

section Pull

variable {V : Type*} [Zero V]

/-- A function on the end as one on the cylinder, with value zero at the other times. -/
def pull (u : X → V) : ℝ × e.Slice → V := e.map.source.indicator (u ∘ e.map)

variable {e} {p : ℝ × e.Slice} (u : X → V)

theorem pull_apply (hp : p ∈ e.map.source) : e.pull u p = u (e.map p) := indicator_of_mem hp _

theorem pull_norm_sq {W : Type*} [NormedAddCommGroup W] (u : X → W) :
    e.pull (fun x => ‖u x‖ ^ 2) = fun p => ‖e.pull u p‖ ^ 2 :=
  indicator_comp_of_zero (g := fun v : W => ‖v‖ ^ 2) (f := u ∘ e.map) (by simp)

theorem pull_eventuallyEq (hp : p ∈ e.map.source) : e.pull u =ᶠ[𝓝 p] u ∘ e.map := by
  filter_upwards [e.map.open_source.mem_nhds hp] with q hq using pull_apply u hq

/-- A function which vanishes at small times vanishes near all other times of the cylinder. -/
theorem pull_eventuallyEq_zero {u : X → V} {δ : ℝ}
    (h0 : ∀ p ∈ e.map.source, e.sign * p.1 ≤ δ → u (e.map p) = 0) (hp : e.sign * p.1 < δ) :
    e.pull u =ᶠ[𝓝 p] 0 := by
  have h1 : Continuous fun q : ℝ × e.Slice => e.sign * q.1 := by fun_prop
  filter_upwards [(isOpen_Iio.preimage h1).mem_nhds hp] with q hq
  by_cases hq' : q ∈ e.map.source
  · exact (pull_apply u hq').trans (h0 q hq' (le_of_lt hq))
  · exact indicator_of_notMem hq' _

end Pull

variable {e} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [I.Boundaryless] [J.Boundaryless] {F : MetricBundle T V} {F' : MetricBundle e.frame.cylinder V}
  (hF : F'.IsIdentification F e.map) {u : X → V} (hu : F.IsSmooth u) {δ : ℝ} (hδ : 0 < δ)
  (h0 : ∀ p ∈ e.map.source, e.sign * p.1 ≤ δ → u (e.map p) = 0)
include hF hu hδ h0

/-- A smooth section which vanishes at small times is smooth on the cylinder. -/
theorem isSmooth_pull : F'.IsSmooth (e.pull u) := MetricBundle.isSmooth_iff.2 fun p => by
  rcases lt_or_ge (e.sign * p.1) δ with hp | hp
  · exact (MetricBundle.isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq
      (pull_eventuallyEq_zero h0 hp)
  · have hp' := (e.mem_source_map p).2 (hδ.trans_le hp)
    exact ((hF.isSmoothAt_comp_iff hp').2 (hu.isSmoothAt _)).congr_of_eventuallyEq
      (pull_eventuallyEq u hp')

/-- Its derivatives are those on the end. -/
theorem deriv_pull (i : Fin (n + 1)) : F'.deriv i (e.pull u) = e.pull (F.deriv i u) := by
  funext p
  by_cases hp : p ∈ e.map.source
  · rw [MetricBundle.deriv_congr_of_eventuallyEq (pull_eventuallyEq u hp),
      hF.deriv_comp hp (hu.isDiffAt _), pull_apply _ hp]
  · rw [MetricBundle.deriv_congr_of_eventuallyEq (pull_eventuallyEq_zero h0
      ((not_lt.1 fun h => hp ((e.mem_source_map p).2 h)).trans_lt hδ)), pull, indicator_of_notMem hp]
    exact MetricBundle.deriv_eq_zero_of_notMem_tsupport i (by simp)

end MetricFrame.End

variable {κ : Type*}

/-- The ends `Φ k` are disjoint and make up the part of the orbifold where the exhaustion `τ` is
positive, and `τ` is the time on them, up to the sign. -/
structure IsEndSystem (τ : X → ℝ) (Φ : κ → T.End J) : Prop where
  contMDiff : IsSmoothFunction I τ
  isCompact_le (R : ℝ) : IsCompact {x | τ x ≤ R}
  apply_map (k : κ) (p : ℝ × (Φ k).Slice) :
    p ∈ (Φ k).map.source → τ ((Φ k).map p) = (Φ k).sign * p.1
  iUnion_target : ⋃ k, (Φ k).map.target = {x | 0 < τ x}
  disjoint : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target)

namespace IsEndSystem

variable {τ : X → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
include h

/-- The points of the ends. -/
theorem exists_map_eq {x : X} (hx : 0 < τ x) : ∃ k, ∃ p ∈ (Φ k).map.source, (Φ k).map p = x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ hx : x ∈ ⋃ k, (Φ k).map.target)
  exact ⟨k, _, (Φ k).map.map_target hk, (Φ k).map.right_inv hk⟩

/-- **The exhaustion has bounded derivatives.** -/
theorem exists_frameDeriv_le [I.Boundaryless] : ∃ B, ∀ x i, |T.frameDeriv i τ x| ≤ B := by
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
    rw [← (Φ k).isIdentification.frameDeriv_comp hp i (h.contMDiff.isDiffFunctionAt _),
      (Φ k).frame.cylinder.frameDeriv_congr i h1]
    refine le_trans ?_ (le_max_right _ _)
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun q : ℝ × Cover J (Φ k).Slice =>
        (Φ k).sign * q.1) (p.1, lift p.2) :=
      (contMDiffAt_const.mul contMDiffAt_fst).mdifferentiableAt (n := 1) one_ne_zero
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (congrArg abs (InstantonKnot.frameDeriv_cylinderFrame_zero
        (e := (Φ k).frame.cover.frame) h2)).trans_le ?_
      simpa using (Φ k).abs_sign.le
    · refine (congrArg abs (InstantonKnot.frameDeriv_cylinderFrame_succ
        (e := (Φ k).frame.cover.frame) h2 i)).trans_le ?_
      show |frameDeriv _ i (fun _ => (Φ k).sign * p.1) (lift p.2)| ≤ 1
      rw [frameDeriv_fun_const, abs_zero]
      exact zero_le_one

theorem isExhaustion [I.Boundaryless] : T.IsExhaustion τ :=
  ⟨h.contMDiff, h.isCompact_le, h.exists_frameDeriv_le⟩

/-- A function with compact support which vanishes at small times has compact support on the
cylinders. -/
theorem hasCompactSupport_pull {V : Type*} [Zero V] {u : X → V} (hu : HasCompactSupport u) {δ : ℝ}
    (hδ : 0 < δ) (h0 : ∀ x, τ x ≤ δ → u x = 0) (k : κ) : HasCompactSupport ((Φ k).pull u) := by
  set K : Set X := tsupport u ∩ ({x | δ ≤ τ x} ∩ (⋃ l ∈ {l | l ≠ k}, (Φ l).map.target)ᶜ)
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

variable [I.Boundaryless] [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
  [BorelSpace X] [MeasurableSpace E'] [BorelSpace E'] [Fintype κ]

/-- **Integrals over the ends.** -/
theorem setIntegral_eq_sum {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : X → W}
    (hf : Integrable f T.volume) : ∫ x in {x | 0 < τ x}, f x ∂T.volume =
      ∑ k, ∫ p, (Φ k).pull f p ∂(Φ k).frame.cylinder.volume := by
  rw [← h.iUnion_target, integral_iUnion_fintype
    (fun k => (Φ k).map.open_target.measurableSet) h.disjoint fun k => hf.integrableOn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (Φ k).isIdentification.integral_comp hf.aestronglyMeasurable,
    ← integral_indicator (Φ k).map.open_source.measurableSet]
  rfl

end IsEndSystem

end FurtherProofs.Orbifold
