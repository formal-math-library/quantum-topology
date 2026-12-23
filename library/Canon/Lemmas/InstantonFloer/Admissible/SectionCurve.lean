/-
Closed curves that meet every fibre of a map to the circle once.
-/
import Canon.InstantonFloer.Admissible.Orientation.AdmissibleCurve
import Canon.Lemmas.GaugeAnalysis.TwistedTorusLink
import Canon.Lemmas.InstantonFloer.TorusPhase

/-!
# Sections of maps to the circle

A closed curve that meets every fibre of a map from a connected manifold to the circle once is
admissible.  The example is a coordinate circle of the three-torus.

## Main results

* `InstantonFloer.Admissible.isAdmissibleCurve_of_isEmpty`: the manifold with no points.
* `InstantonFloer.Admissible.isAdmissibleCurve_range`: the sections.
* `GaugeAnalysis.TwistedTorus.isAdmissibleCurve_dualCircle`: the coordinate circle.
-/

open scoped Manifold ContDiff
open Set
open InstantonFloer.TorusAxis

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I M] (o : Manifold.Orientation I M)

/-- On the manifold with no points the empty curve is admissible. -/
theorem isAdmissibleCurve_of_isEmpty [IsEmpty M] (w : Set M) : IsAdmissibleCurve o w :=
  ⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, by
    simp [eq_empty_of_isEmpty], isEmptyElim⟩

/-- **A section of a map from a connected manifold to the circle is admissible**, if the map has the
regular value `1`. -/
theorem isAdmissibleCurve_range [ConnectedSpace M] (θ : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (c : C^∞⟮𝓡 1, Circle; I, M⟯) (h : ∀ z, θ (c z) = z)
    (hθ : ∀ x, θ x = 1 → mfderiv I (𝓡 1) θ x ≠ 0) : IsAdmissibleCurve o (range c) := by
  refine ⟨1, fun _ => c, fun _ => isEmbedding_of_section θ c h,
    fun k l hkl => absurd (Subsingleton.elim k l) hkl, (iUnion_const _).symm,
    fun y => ⟨θ, hθ, fun _ z _ => mfderiv_comp_ne_zero h z, ?_⟩⟩
  have e : {x ∈ range c | θ x = 1 ∧ x ∈ connectedComponent y} = {c 1} := by
    ext x
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    constructor
    · rintro ⟨⟨z, rfl⟩, hz, -⟩
      exact congrArg c ((h z).symm.trans hz)
    · rintro rfl
      exact ⟨⟨1, rfl⟩, h 1, mem_univ _⟩
  rw [e, ncard_singleton]
  exact odd_one

end InstantonFloer.Admissible

namespace GaugeAnalysis.TwistedTorus

/-- **A coordinate circle of the three-torus is admissible.** -/
theorem isAdmissibleCurve_dualCircle (o : Manifold.Orientation (𝓡 3) (Manifold.FlatTorus 3)) :
    InstantonFloer.Admissible.IsAdmissibleCurve o dualCircle := by
  have := connectedSpace
  have e : dualCircle = range (circle 2 0) := by
    rw [range_circle]
    ext q
    conv_lhs => rw [← Manifold.FlatTorus.proj_lift q, mem_dualCircle_proj]
    conv_rhs => rw [← Manifold.FlatTorus.proj_lift q]
    have hr (r : ℝ) : (r : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) ↔ ∃ n : ℤ, r = n := by
      rw [show ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 from rfl, AddCircle.coe_eq_zero_iff]
      simp [eq_comm]
    refine ⟨fun hq i hi => ?_, fun hq => ⟨(hr _).1 (hq 0 (by decide)), (hr _).1 (hq 1 (by decide))⟩⟩
    fin_cases i
    exacts [(hr _).2 hq.1, (hr _).2 hq.2, absurd rfl hi]
  rw [e]
  exact InstantonFloer.Admissible.isAdmissibleCurve_range o (phase 2)
    ⟨circle 2 0, (isSmoothEmbedding_circle 2 0).contMDiff⟩ (phase_circle 2)
    fun x _ => mfderiv_phase_ne_zero 2 x

end GaugeAnalysis.TwistedTorus
