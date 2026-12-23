/-
Two crossing families of curves on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.NICE.CellsChart
import Canon.Lemmas.Links2.Heegaard.Velocity
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published2.Heegaard.Diagram

/-!
# Crossing families of curves

The proofs about nice diagrams use pairs of families of closed curves on a surface,
`FloerAnalysis.Cells.CurvePair`: the curves are continuously differentiable, those of one family are
disjoint, and at the common points of two curves their velocities are independent.  The official
Heegaard diagrams with transverse circles, `Published2.Heegaard.IsSuturedDiagram`, are the smooth
pairs on a compact surface.

## Main results

* `Published2.Links.CurvePair.isSuturedDiagram_iff`
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

namespace Published2.Links.CurvePair

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The derivative of a smooth circle is injective where the velocity is not zero. -/
private theorem injective_mfderiv {c : Circle → S} (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {s : Circle}
    (hv : velocity c s ≠ 0) : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c s) :=
  (injective_iff_map_eq_zero _).2 fun u hu => by
    obtain ⟨r, rfl⟩ := Heegaard.exists_eq_smul_circleTangent s u
    have h : r • velocity c s = 0 :=
      (congrArg (r • ·) (Heegaard.mfderiv_circleTangent hc s)).symm.trans
        ((map_smul _ r _).symm.trans hu)
    exact (congrArg (· • _) ((smul_eq_zero.1 h).resolve_right hv)).trans (zero_smul ℝ _)

variable [RiemannSurface S] {d : ℕ} {α β : Fin d → Circle → S}

/-- **The smooth pairs of crossing families agree.** Two families of equally many closed curves on a
Riemann surface are officially a Heegaard diagram with transverse circles exactly when the surface
is compact, the curves are smooth, and they are the curves of a pair in the sense of the proofs. -/
theorem isSuturedDiagram_iff {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} :
    (Published2.Heegaard.IsSuturedDiagram o α β ∧
      ∀ i j, Manifold.Transverse (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) (α i) (β j)) ↔ CompactSpace S ∧
    (∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i)) ∧ (∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (β j)) ∧
      ∃ P : FloerAnalysis.Cells.CurvePair S d, P.curve false = α ∧ P.curve true = β := by
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  constructor
  · rintro ⟨h, ht⟩
    have ha := FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding h.3 h.7
    have hb := FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding h.4 h.8
    exact ⟨h.2, fun i => (h.3 i).contMDiff, fun j => (h.4 j).contMDiff,
      ⟨fun c => bif c then β else α, Bool.forall_bool.2 ⟨ha, hb⟩, fun i j =>
        (Heegaard.transverse_iff_velocity (h.3 i).contMDiff (h.4 j).contMDiff).1 (ht i j)⟩,
      rfl, rfl⟩
  · rintro ⟨hS, ha, hb, P, rfl, rfl⟩
    have key (c : Bool) (i : Fin d) (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (P.curve c i)) :
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (P.curve c i) :=
      Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hc ((P.isCurveFamily c).injective i)
        fun s => injective_mfderiv hc ((P.isCurveFamily c).velocity_ne_zero i s)
    exact ⟨⟨by simp, hS, fun i => key _ _ (ha i), fun j => key _ _ (hb j),
      fun _ _ => BoundarylessManifold.isInteriorPoint,
      fun _ _ => BoundarylessManifold.isInteriorPoint, (P.isCurveFamily false).disjoint,
      (P.isCurveFamily true).disjoint⟩,
      fun i j => (Heegaard.transverse_iff_velocity (ha i) (hb j)).2 (P.crosses i j)⟩

end Published2.Links.CurvePair
