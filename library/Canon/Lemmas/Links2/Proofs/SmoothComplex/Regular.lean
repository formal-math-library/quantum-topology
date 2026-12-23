import Canon.Lemmas.Links2.Proofs.SmoothComplex.Nondegenerate
import Canon.Topology.ThreeManifold.Moise.Proofs.Whitehead.Triangulation

/-!
# Maps that are regular on a simplex

`Canon.IsRegularOn` asks of a map from a simplex to a space with charts that it be strictly
differentiable within the simplex, in each chart, with a differential that is injective on the
directions of the simplex.  For continuous maps to a manifold these are the nondegenerate maps of
class `C¹`, `Published2.SmoothComplex.IsNondegenerateOn`.

## Main result

* `Published2.Links.SmoothComplex.isRegularOn_iff`.
-/

open Canon Filter Set Topology
open scoped Manifold

namespace Published2.Links.SmoothComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {M : Type*} [TopologicalSpace M] [ChartedSpace F M]

/-- In a chart of a manifold, the derivatives within a convex set of a map to the manifold and of
the map read in the chart have the same kernel among the directions of the set. -/
theorem apply_eq_zero_iff {φ : OpenPartialHomeomorph M F}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 M) {f : E → M} {v : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (v : Set E)) (hxφ : f x ∈ φ.source) {L A : E →L[ℝ] F}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (convexHull ℝ (v : Set E)) x L)
    (hA : HasFDerivWithinAt (fun y => φ (f y)) A (convexHull ℝ (v : Set E)) x) {w : E}
    (hw : w ∈ vectorSpan ℝ (v : Set E)) : L w = 0 ↔ A w = 0 := by
  have hd : φ.MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, F) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn one_ne_zero,
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn one_ne_zero⟩
  let D : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ (f x)
  have hD : Function.Injective D := hd.mfderiv_injective hxφ
  have h1 : HasFDerivWithinAt (fun y => φ (f y)) (D.comp L) (convexHull ℝ (v : Set E)) x :=
    ((hd.mdifferentiableAt hxφ).hasMFDerivAt.comp_hasMFDerivWithinAt x hL).hasFDerivWithinAt
  rw [← eq_of_mem_vectorSpan hx h1 hA hw]
  exact (map_eq_zero_iff D hD).symm

/-- A continuous map from a simplex to a manifold is regular in the charts of an atlas if and only
if it is of class `C¹` with differentials that are injective on the directions of the simplex. -/
theorem isRegularOn_iff [IsManifold 𝓘(ℝ, F) 1 M] {𝔄 : Set (OpenPartialHomeomorph M F)}
    (h𝔄 : 𝔄 ⊆ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 M) (hcov : ∀ p : M, ∃ φ ∈ 𝔄, p ∈ φ.source)
    {f : E → M} {v : Finset E} (hf : ContinuousOn f (convexHull ℝ (v : Set E))) :
    IsRegularOn 𝔄 f v ↔ Published2.SmoothComplex.IsNondegenerateOn 𝓘(ℝ, F) 1 f v := by
  constructor
  · intro h
    refine ⟨le_rfl, fun x hx => ?_, fun x hx L hL w hw h0 => ?_⟩
    · obtain ⟨φ, hφ, hxφ⟩ := hcov (f x)
      rw [contMDiffWithinAt_iff_target_of_mem_maximalAtlas (h𝔄 hφ) hxφ]
      refine ⟨hf x hx, (contDiffWithinAt_of_strictWithin hx ?_).contMDiffWithinAt⟩
      filter_upwards [self_mem_nhdsWithin,
        (hf x hx).preimage_mem_nhdsWithin (φ.open_source.mem_nhds hxφ)] with y hy hyφ
      exact (h φ hφ y hy hyφ).imp fun A hA => hA.1
    · obtain ⟨φ, hφ, hxφ⟩ := hcov (f x)
      obtain ⟨A, hA, hinj⟩ := h φ hφ x hx hxφ
      exact hinj w hw ((apply_eq_zero_iff (h𝔄 hφ) hx hxφ hL
        (HasFDerivAtFilter.mono hA (prod_mono le_rfl (pure_le_nhdsWithin hx))) hw).1 h0)
  · intro h φ hφ x hx hxφ
    have h1 := (contMDiffWithinAt_iff_target_of_mem_maximalAtlas (h𝔄 hφ) hxφ).1 (h.2.1 x hx)
    obtain ⟨A, hA, hA'⟩ := StrictWithin.of_contDiffWithinAt (convex_convexHull ℝ _) hx
      h1.2.contDiffWithinAt
    refine ⟨A, hA, fun w hw h0 => ?_⟩
    have hL := ((h.2.1 x hx).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
    exact h.2.2 x hx _ hL w hw ((apply_eq_zero_iff (h𝔄 hφ) hx hxφ hL hA' hw).2 h0)

end Published2.Links.SmoothComplex
