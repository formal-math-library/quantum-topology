/-
Families of sections over a cylinder which decay exponentially.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Decaying families

Sections over a cylinder which depend on a parameter may decay exponentially at both ends, together
with all their derivatives in the parameter, the time and the point of the slice.  This is read off
in charts and gauges of the slice.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsDecayingFamily F U f`: decaying families.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmoothFamily_of_localFamily`: smooth families.
* `FurtherProofs.InstantonKnot.MetricBundle.IsDecayingFamily.isSmoothFamily`: they are smooth.
* `FurtherProofs.InstantonKnot.IsParallel.isDecayingFamily`: parallel maps.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : Set P} {f : P → ℝ × N → V}

namespace MetricBundle

/-- A family of sections over the cylinder, in a gauge and a chart near the point `x` of the
slice. -/
def localFamily (F : MetricBundle T V) (f : P → ℝ × N → V) (x : N) (p : ℝ × P × E) : V :=
  F.turn (T.index x) ((extChartAt I x).symm p.2.2) (f p.2.1 (p.1, (extChartAt I x).symm p.2.2))

/-- **Decaying families**: the sections `f s` over the cylinder, with parameters in `U`, are smooth
in the parameter and the point together, and they tend to zero exponentially at both ends with all
derivatives. -/
def IsDecayingFamily (F : MetricBundle T V) (U : Set P) (f : P → ℝ × N → V) : Prop :=
  ∀ x : N, ∃ O : Set E, IsOpen O ∧ extChartAt I x x ∈ O ∧
    ContDiffOn ℝ ∞ (F.localFamily f x) (univ ×ˢ U ×ˢ O) ∧
      ∀ K ⊆ U ×ˢ O, IsCompact K → ∀ m : ℕ, ∃ C, ∃ δ > 0, ∀ t, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ m (F.localFamily f x) (t, p)‖ ≤ C * Real.exp (-δ * |t|)

variable {F : MetricBundle T V}

/-- A family is smooth if it is so in charts and gauges of the slice. -/
theorem isSmoothFamily_of_localFamily [FiniteDimensional ℝ V] [I.Boundaryless] (hU : IsOpen U)
    (hf : ∀ x : N, ∃ O : Set E, IsOpen O ∧ extChartAt I x x ∈ O ∧
      ContDiffOn ℝ ∞ (F.localFamily f x) (univ ×ˢ U ×ˢ O)) : F.cylinder.IsSmoothFamily U f := by
  rintro k ⟨s, t, y⟩ ⟨hs, hy⟩
  obtain ⟨O, hO, hyO, h⟩ := hf y
  have h1 := (h.contDiffAt ((isOpen_univ.prod (hU.prod hO)).mem_nhds
    (⟨mem_univ t, hs, hyO⟩ : (t, s, extChartAt I y y) ∈ univ ×ˢ U ×ˢ O))).contMDiffAt
  have h2 : ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod I)) I ∞ (fun z : P × ℝ × N => z.2.2)
    (s, t, y) := contMDiffAt_snd.comp _ contMDiffAt_snd
  have h3 : ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ × P × E) ∞
      (fun z : P × ℝ × N => (z.2.1, z.1, extChartAt I y z.2.2)) (s, t, y) :=
    (contMDiffAt_fst.comp _ contMDiffAt_snd).prodMk_space (contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (I := I) (x := y)).comp (s, t, y) h2))
  refine ((((F.contMDiffAt_change hy (T.mem_source_index y)).comp (s, t, y) h2).clm_apply
    (h1.comp (s, t, y) h3)).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h2.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) y)]
    with z hz
  simp only [Function.comp_apply, localFamily, (extChartAt I y).left_inv hz]
  exact congrArg (F.turn k z.2.2) ((F.turn (T.index y) z.2.2).symm_apply_apply _).symm

/-- Decaying families are smooth. -/
theorem IsDecayingFamily.isSmoothFamily [FiniteDimensional ℝ V] [I.Boundaryless] (hU : IsOpen U)
    (hf : F.IsDecayingFamily U f) : F.cylinder.IsSmoothFamily U f :=
  isSmoothFamily_of_localFamily hU fun x => (hf x).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end MetricBundle

/-- Parallel maps carry decaying families to decaying families. -/
theorem IsParallel.isDecayingFamily [FiniteDimensional ℝ V] [I.Boundaryless] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
    {L : V →ₗ[ℝ] W}
    (hL : IsParallel F F' L) (hU : IsOpen U) (hf : F.IsDecayingFamily U f) :
    F'.IsDecayingFamily U fun s p => L (f s p) := by
  intro x
  obtain ⟨O, hO, hxO, h, h'⟩ := hf x
  set O' := (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' T.source (T.index x)
  have hO' : IsOpen O' := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) (T.isOpen_source _)
  have hxO' : extChartAt I x x ∈ O' := ⟨mem_extChartAt_target x, by
    rw [mem_preimage, extChartAt_to_inv]
    exact T.mem_source_index x⟩
  have h1 : EqOn (F'.localFamily (fun s p => L (f s p)) x)
      (L.toContinuousLinearMap ∘ F.localFamily f x) (univ ×ˢ univ ×ˢ O') := fun p hp =>
    hL.turn hp.2.2.2 _
  refine ⟨O ∩ O', hO.inter hO', ⟨hxO, hxO'⟩, ?_, fun K hK hKc m => ?_⟩
  · refine (L.toContinuousLinearMap.contDiff.comp_contDiffOn (h.mono ?_)).congr fun p hp => ?_
    · exact prod_mono_right (prod_mono_right inter_subset_left)
    · exact h1 ⟨hp.1, mem_univ _, hp.2.2.2⟩
  · obtain ⟨C, δ, hδ, hC⟩ := h' K (hK.trans (prod_mono_right inter_subset_left)) hKc m
    refine ⟨‖L.toContinuousLinearMap‖ * C, δ, hδ, fun t p hp => ?_⟩
    have h2 : F'.localFamily (fun s p => L (f s p)) x =ᶠ[𝓝 (t, p)]
        L.toContinuousLinearMap ∘ F.localFamily f x :=
      h1.eventuallyEq_of_mem ((isOpen_univ.prod (isOpen_univ.prod hO')).mem_nhds
        ⟨mem_univ _, mem_univ _, (hK hp).2.2⟩)
    rw [(h2.iteratedFDeriv ℝ m).eq_of_nhds, mul_assoc]
    refine (L.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
      (((h.contDiffAt ((isOpen_univ.prod (hU.prod hO)).mem_nhds
        ⟨mem_univ t, (hK hp).1, (hK hp).2.1⟩)).of_le (mod_cast le_top))) le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_left (hC t p hp) (norm_nonneg _)

end FurtherProofs.InstantonKnot
