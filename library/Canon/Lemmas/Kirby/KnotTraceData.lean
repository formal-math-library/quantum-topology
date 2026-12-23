/-
The data of a knot trace.
-/
import Canon.Kirby.KnotTrace
import Canon.Kirby.ZeroTrace

/-!
# The data of a knot trace

A knot trace is given by the data of `Kirby.IsZeroTraceData` for a tube with the framing.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- With one component the data of a 2-handlebody are those of a trace. -/
theorem isTwoHandlebodyData_fin_one {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] {o : Manifold.Orientation I W} (T : Knot.Tube K)
    (φ : Trace (attachingMap T) ≃ₜ W) (g : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin 1 → ℂ × ℂ → W) :
    IsTwoHandlebodyData o T φ g η ↔ IsZeroTraceData o T φ g (η 0) := by
  have hU : (⋃ i : Fin 1, (Subtype.val '' T.boundaryTorus i : Set (EuclideanSpace ℝ (Fin 4)))) =
      Subtype.val '' T.boundaryTorus 0 := by
    ext x
    simp [Fin.exists_fin_one]
  unfold IsTwoHandlebodyData IsZeroTraceData
  rw [hU]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2 0, h3, h4 0, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, Fin.forall_fin_one.2 h2, h3, Fin.forall_fin_one.2 h4, h5⟩

/-- An `n`-trace is a smooth manifold with the data of a trace of a tube of linking number `n`. -/
theorem isKnotTrace_iff {n : ℤ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) 1 W]
    {o : Manifold.Orientation (𝓡∂ 4) W} :
    IsKnotTrace K n W o ↔ IsManifold (𝓡∂ 4) ∞ W ∧
      ∃ T : Knot.Tube K, (T.corePair 0).sphereLinkingNumber 0 1 = n ∧
        ∃ (φ : Trace (attachingMap T) ≃ₜ W) (g : EuclideanSpace ℝ (Fin 4) → W) (η : ℂ × ℂ → W),
          IsZeroTraceData o T φ g η := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨T, hT, φ, g, η, h⟩
    exact ⟨T, hT 0, φ, g, η 0, (isTwoHandlebodyData_fin_one T φ g η).1 h⟩
  · rintro ⟨T, hT, φ, g, η, h⟩
    exact ⟨T, Fin.forall_fin_one.2 hT, φ, g, fun _ => η,
      (isTwoHandlebodyData_fin_one T φ g fun _ => η).2 h⟩

end Kirby

end
