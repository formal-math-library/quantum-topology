/-
The sections of the orientation operators as paths of smooth sections.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.GaugeAnalysis.AdmissiblePerturbedLinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.WeightedPairs

/-!
# Sections over the cylinder as weighted paths

The sections on which the orientation operators of an admissible bundle act, and the sections which
decay at both ends, are the paths of smooth sections which are bounded with all derivatives in every
order after an exponential weight.

## Main results

* `FurtherProofs.InstantonKnot.Official.mem_weightedSections_iff`: the bounds in the charts.
* `FurtherProofs.InstantonKnot.Official.isPathSpace_weightedSections`: the space of paths.
-/

open scoped Manifold ContDiff
open Set Manifold InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (weightedSections FramePairPath)
open FarTopology.InstantonClosed.Cylinder (weightExponent)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {u : FramePairPath A}

/-- **The sections of the orientation operators** in the charts. -/
theorem mem_weightedSections_iff (hu : ∀ t, u t ∈ pairForms P) : u ∈ weightedSections P ↔
    ∃ δ > 0, ∀ η > 0, IsWeightedPair (fun t => Real.exp (-weightExponent η δ t)) u := by
  simp only [isWeightedPair_weightExponent_iff]
  constructor
  · rintro ⟨-, hs, ⟨δ, hδ, h1⟩, h2⟩
    exact ⟨δ, hδ, fun η hη => ⟨hs, fun i C hC hCU k => ⟨h2 η hη i C hC hCU k, h1 i C hC hCU k⟩⟩⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨hu, (h 1 one_pos).1, ⟨δ, hδ, fun i C hC hCU k => ((h 1 one_pos).2 i C hC hCU k).2⟩,
      fun η hη i C hC hCU k => ((h η hη).2 i C hC hCU k).1⟩

variable [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A}
  (hB : P.IsConnection B)

omit [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M] in
variable (P) in
/-- The pair of forms at a time of a section of the orientation operators. -/
def atTime (t : ℝ) : weightedSubmodule (P := P) →ₗ[ℝ] pairForms P :=
  (LinearMap.proj t ∘ₗ (weightedSubmodule (P := P)).subtype).codRestrict (pairForms P)
    fun u => u.2.1 t

/-- A section of the orientation operators as a path of smooth sections. -/
def sectionPath : weightedSubmodule (P := P) →ₗ[ℝ]
    ℝ → SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs :=
  LinearMap.pi fun t => (pairEquiv g ho hA hB).toLinearMap ∘ₗ atTime P t

/-- **The sections of the orientation operators are a space of weighted paths.** -/
theorem isPathSpace_weightedSections {ι : Type*} [Fintype ι]
    {v : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin 3))}
    {T : Module.End ℝ (SmoothSection (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)}
    {a b} (h : (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.readings.IsDirac v T a b) :
    IsPathSpace h.solvableOperator (sectionPath g ho hA hB)
      (fun _ j : Ioi (0 : ℝ) => (j : ℝ)) fun i _ => (i : Ioi (0 : ℝ)).1 where
  injective u u' e := by
    have h1 (t : ℝ) : atTime P t u = atTime P t u' :=
      (pairEquiv g ho hA hB).injective (congrFun e t)
    exact Subtype.ext (funext fun t => congrArg Subtype.val (h1 t))
  mem_range_iff p := by
    have key (q : ℝ → pairForms P) {r s : ℝ} :
        (fun t => pairEquiv g ho hA hB (q t)) ∈ weightedPaths h.solvableOperator r s ↔
          IsWeightedPair (fun t => Real.exp (-weightExponent r s t)) fun t => (q t).1 :=
      (mem_weightedPaths_iff h).trans
        (isReadingPath_pairEquiv_iff g ho hA hB fun t => (Real.exp_pos _).le)
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨δ, hδ, hu⟩ := (mem_weightedSections_iff u.2.1).1 u.2
      exact ⟨⟨δ, hδ⟩, fun j => (key fun t => ⟨u.1 t, u.2.1 t⟩).2 (hu j j.2)⟩
    · rintro ⟨i, hi⟩
      let q : ℝ → pairForms P := fun t => (pairEquiv g ho hA hB).symm (p t)
      have hq : (fun t => pairEquiv g ho hA hB (q t)) = p :=
        funext fun t => (pairEquiv g ho hA hB).apply_symm_apply (p t)
      exact ⟨⟨fun t => (q t).1, (mem_weightedSections_iff fun t => (q t).2).2
        ⟨i, i.2, fun η hη => (key q).1 (hq ▸ hi ⟨η, hη⟩)⟩⟩, hq⟩

end FurtherProofs.InstantonKnot.Official
