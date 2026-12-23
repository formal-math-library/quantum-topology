/-
Averages of functions of holonomies over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SystemTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.ExtendedTerm

/-!
# Functions of holonomies over an orbifold

In a window of an orbifold of dimension three let a system of loops be given.  An average of a
smooth invariant function of the holonomies around them is a smooth slice term over the orbifold.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsWindow.exists_sliceTerm`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (LoopSystem Plane)

noncomputable section

namespace FurtherProofs

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {S : InstantonKnot.MetricFrame I' N 3} {G : InstantonKnot.QuaternionBundle S}
  {ι : Type}

/-- The solid tori of finitely many loops are compact. -/
theorem InstantonKnot.LoopSystem.isCompact_tori [Finite ι] (L : LoopSystem G ι) :
    IsCompact L.tori := by
  have h1 : L.tori = ⋃ j, L.loop j '' Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 1 := by
    ext x
    refine ⟨fun ⟨j, p, hp, hx⟩ => mem_iUnion.2 ⟨j, ?_⟩, fun hx => ?_⟩
    · obtain ⟨t, ht, h⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => L.loop j (t, p.2))
        (fun t => L.loop_add j t p.2) Real.two_pi_pos p.1
      exact ⟨(t, p.2), ⟨Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hp⟩, h.symm.trans hx⟩
    · obtain ⟨j, p, hp, hx⟩ := mem_iUnion.1 hx
      exact ⟨j, p, mem_closedBall_zero_iff.1 hp.2, hx⟩
  rw [h1]
  exact isCompact_iUnion fun j => (isCompact_Icc.prod (isCompact_closedBall 0 1)).image
    (L.contMDiff_loop j).continuous

namespace Orbifold.MetricBundle.IsWindow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {e : N → X}
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [BoundarylessManifold I' N] [SigmaCompactSpace N]

/-- **Averages of invariant functions of the holonomies** around loops in a window are slice terms
over the orbifold.  Their majorants are averages in the solid tori. -/
theorem exists_sliceTerm (h : F.toMetricBundle.IsWindow G.toMetricBundle e) [Fintype ι]
    [DecidableEq ι] (L : LoopSystem G ι) {f : (ι → ℍ[ℝ]) → ℝ} {ψ : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (hinv : ∀ u : ℍ[ℝ], ‖u‖ = 1 → ∀ x, f (fun k => u * x k * star u) = f x)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψL : tsupport ψ ⊆ L.core) :
    ∃ P : SliceTerm F, (P.IsSmoothTerm ∧ DependsOn P.majorant.toFun (e '' L.tori)) ∧
      ∀ A, P.function A = ∫ y, ψ y * f (L.holonomy (A ∘ e) y) := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨P, ⟨h1, h2⟩, h3⟩ := L.exists_sliceTerm hf hinv hψ hψc hψL
  exact ⟨h.extendTerm P L.isCompact_tori h2, ⟨h.isSmoothTerm_extendField h1 L.isCompact_tori h2,
    h.dependsOn_extendField L.isCompact_tori h2⟩, fun A => h3 _⟩

end Orbifold.MetricBundle.IsWindow

end FurtherProofs
