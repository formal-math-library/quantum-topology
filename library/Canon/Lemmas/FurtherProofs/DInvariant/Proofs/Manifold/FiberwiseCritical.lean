import Canon.Lemmas.Manifold.Morse

/-!
# Critical points along the fibres of a map

Let `π : E → B` be a map of manifolds and `F` a normed space.  A *fibred chart* of `π` is a
diffeomorphism `Φ` between an open subset of `E` and an open subset of `B × F` that carries `π`
to the first projection; a local trivialisation of a smooth fibre bundle with fibre `F` is one.
In such a chart the restriction of a function `f : E → ℝ` to the fibre of `π` over `b` is the
function `w ↦ f (Φ⁻¹ (b, w))` of the fibre variable.  This file shows that whether a point is a
critical point, or a non-degenerate critical point, of the restriction of `f` to its fibre does
not depend on the fibred chart.

* `FurtherProofs.DInvariant.Manifold.isCriticalPoint_congr_of_eventuallyEq`,
  `FurtherProofs.DInvariant.Manifold.isNondegenerateCriticalPoint_congr_of_eventuallyEq`: critical
  points and non-degenerate critical points depend only on the germ of the function. -/

open scoped Manifold ContDiff Topology

open Set Filter

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

section Germ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two functions that agree near `x` have the same critical points at `x`. -/
theorem isCriticalPoint_congr_of_eventuallyEq {f g : M → ℝ} {x : M} (h : f =ᶠ[𝓝 x] g) :
    IsCriticalPoint I f x ↔ IsCriticalPoint I g x := by
  unfold IsCriticalPoint
  rw [h.mfderiv_eq]
  exact and_congr_left fun _ =>
    ⟨fun hf => hf.congr_of_eventuallyEq h.symm, fun hg => hg.congr_of_eventuallyEq h⟩

/-- Two functions that agree near `x` have the same non-degenerate critical points at `x`. -/
theorem isNondegenerateCriticalPoint_congr_of_eventuallyEq [FiniteDimensional ℝ E] [IsManifold I 2 M] {f g : M → ℝ} {x : M}
    (h : f =ᶠ[𝓝 x] g) :
    IsNondegenerateCriticalPointB I f x ↔ IsNondegenerateCriticalPointB I g x := by
  have ht : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
  have h1 : f ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      g ∘ (extChartAt I x).symm := ht.eventually h
  have h2 := h1.fderivWithin (𝕜 := ℝ)
  have hH : chartHessianB I f x = chartHessianB I g x :=
    h2.fderivWithin_eq (h2.self_of_nhdsWithin (mem_range_self _))
  refine isNondegenerateCriticalPoint_congr
    ⟨fun hf => hf.congr_of_eventuallyEq h.symm, fun hg => hg.congr_of_eventuallyEq h⟩
    (fun v => by rw [h.mfderiv_eq]; exact Iff.rfl) fun u v => by rw [hH]

end Germ

end FurtherProofs.DInvariant.Manifold
