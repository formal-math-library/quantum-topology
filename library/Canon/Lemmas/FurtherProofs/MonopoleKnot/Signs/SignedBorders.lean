/-
Borders of switched operators have signs after a small exponential weight.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GluedPaths

/-!
# Signs of borders

The borders which orient monopoles frame operators on paths which decay late at some rate.  If the
rate is fixed and small, then they frame the same operators on the paths which decay at this rate.
So each of them has a sign after a small exponential weight.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_isFraming_zero`: framings for a small rate.
* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_exists_isSigned`: borders have signs.
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border TransportSign)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Paths with a faster decay are slow. -/
theorem slowPaths_le {δ δ' : ℝ} (h : δ ≤ δ') : slowPaths Y δ' ≤ slowPaths Y δ := fun _ hv =>
  ⟨hv.1, hv.2.1, hv.2.2.1.imp fun _ hr => ⟨h.trans_lt hr.1, hr.2⟩, hv.2.2.2⟩

/-- Slow paths decay at each small rate. -/
theorem eventually_mem_slowPaths {v : ExtendedPath Y} (hv : v ∈ slowPaths Y 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), v ∈ slowPaths Y δ := by
  obtain ⟨h1, h2, ⟨r, hr, h3⟩, h4⟩ := hv
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ using ⟨h1, h2, ⟨r, hδ.2, h3⟩, h4⟩

end Paths

/-- What holds for small numbers holds for all smaller ones. -/
private theorem eventually_forall_le {p : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), p δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ δ' > 0, δ' ≤ δ → p δ' := by
  obtain ⟨u, hu, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  filter_upwards [Ioo_mem_nhdsGT hu] with δ hδ δ' h2 h3 using h1 ⟨h2, h3.trans_lt hδ.2⟩

namespace SliceDatum

variable {D : SliceDatum}

attribute [local instance] normedSections innerSections

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp D.Slice}
  {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}
  (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)
  (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B)
  (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
    ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v)

include h₀ h₁ h h'

/-- **Switched operators** are realised over the cylinder by Fredholm operators after each small
exponential weight. -/
theorem eventually_realises_cylinderOperator : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (a b : EReal),
    (D.cylinderOperator B δ a b).IsFredholm ∧ (D.slowSpaces hδ (hasRates_mul δ)).Realises
      (switchedOperator D.isLocalFrameOn D.field q γ a b) (D.cylinderOperator B δ a b) := by
  filter_upwards [eventually_realises h h'] with δ h2 hδ a b
  rw [cylinderOperator_eq]
  obtain ⟨h3, h4⟩ := h2 hδ a b
  have h5 := switchedOperator_eq_iff (δ := δ) h₀ h₁ a b
  exact ⟨h3, h4 _ h5.1 h5.2⟩

/-- **Solutions of switched operators gain decay** up to each small rate. -/
theorem eventually_gains_switchedOperator : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a b : EReal,
    Gains (slowPaths D.Slice 0) (slowPaths D.Slice δ)
      (switchedOperator D.isLocalFrameOn D.field q γ a b) := by
  filter_upwards [eventually_gains h h'] with δ h2 a b
  exact h2 a b _ fun v w => ((switchedOperator_eq_iff (δ := 0) h₀ h₁ a b).2 v w).1

/-- **Framings for a small rate** are framings on all slow paths. -/
theorem eventually_isFraming_zero : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (a b : EReal)
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)},
    f.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ a b) (slowPaths D.Slice δ)
      (slowPaths D.Slice δ) (evalForms D.Slice) →
    f.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ a b) (slowPaths D.Slice 0)
      (slowPaths D.Slice 0) (evalForms D.Slice) := by
  filter_upwards [self_mem_nhdsWithin, eventually_forall_le
    ((eventually_realises_cylinderOperator h₀ h₁ h h').and
      (eventually_gains_switchedOperator h₀ h₁ h h'))] with δ hδ h2 a b f hf
  have h3 {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ) : f.IsFraming
      (switchedOperator D.isLocalFrameOn D.field q γ a b) (slowPaths D.Slice δ')
        (slowPaths D.Slice δ') (evalForms D.Slice) := by
    obtain ⟨h4, h5⟩ := (h2 δ' hδ' hle).1 hδ' a b
    exact h5.isFraming_of_le h4 (fun v hv => (h2 δ hδ le_rfl).2 a b v (slowPaths_le hδ'.le hv))
      (slowPaths_le hle) (denseRange_value hδ' _ hδ _)
        (fun l hl => ⟨fun v w => (isLinearMap_of_mem_evalForms hl).map_add v w,
          fun c v => (isLinearMap_of_mem_evalForms hl).map_smul c v⟩) hf
  refine ⟨fun j => slowPaths_le hδ.le (hf.1 j), hf.2.1, fun u _ v _ => funext fun i =>
    (isLinearMap_of_mem_evalForms (hf.2.1 i)).map_add u v, fun c u _ => funext fun i =>
      (isLinearMap_of_mem_evalForms (hf.2.1 i)).map_smul c u, fun g hg y => ?_⟩
  obtain ⟨δ', h4, h5⟩ := ((eventually_mem_slowPaths hg).and (Ioc_mem_nhdsGT hδ)).exists
  obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := (h3 h5.1 h5.2).2.2.2.2 g h4 y
  refine ⟨x, ⟨slowPaths_le h5.1.le hx, hx'⟩, fun z hz => hu z ⟨?_, hz.2⟩⟩
  refine (h2 δ' h5.1 h5.2).2 a b _ hz.1 ?_
  rw [eq_sub_of_add_eq (congrArg Prod.fst hz.2 : _ + ∑ j, z.2 j • f.ψ j = g)]
  exact sub_mem h4 (sum_mem fun j _ => Submodule.smul_mem _ _ ((h3 h5.1 h5.2).1 j))

/-- **Borders have signs** after each small exponential weight. -/
theorem eventually_exists_isSigned (a b : EReal)
    {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : f.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ a b) (slowPaths D.Slice 0)
      (slowPaths D.Slice 0) (evalForms D.Slice)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) σ,
      ∃ s, IsSigned hδ (D.cylinderOperator B δ a b) σ f s := by
  filter_upwards [eventually_realises_cylinderOperator h₀ h₁ h h',
    eventually_gains_switchedOperator h₀ h₁ h h',
    eventually_all.2 fun j => eventually_mem_slowPaths (hf.1 j)] with δ h2 h3 h4 hδ σ
  obtain ⟨h5, h6⟩ := h2 hδ a b
  obtain ⟨s, hs⟩ := h6.exists_hasSign h5 ((h3 a b).isFraming (slowPaths_le hδ.le) hf h4) σ
  exact ⟨s, hf.2.1, hs⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
