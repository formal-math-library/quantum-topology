import Canon.Geometry.Manifold.Jet.Transversality
import Canon.Manifold.Morse
import Canon.Other.Proofs.Manifold.Morse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Non-degenerate critical points

The predicate `Canon.IsNondegenerateCriticalPoint` asks that the point be interior, that the
differential vanish and that the second derivative in a chart be a non-degenerate bilinear form.
The predicate `Manifold.IsNondegenerateCriticalPoint` asks, for a smooth function, that its
`2`-jet lie in the stratum of critical jets with a Hessian of full rank; it admits points of the
boundary.  We prove that the two agree at interior points, and that they differ at the origin of a
half-space.  For functions that are twice continuously differentiable near the point, the first
predicate also agrees with `Manifold.IsNondegenerateCriticalPointB`.

## Main results

* `isNondegenerateCriticalPoint_iff`: for smooth functions, the first predicate says that the
  point is interior and that the second one holds.
* `isNondegenerateCriticalPoint_iff_of_boundarylessManifold`: without boundary the two agree.
* `isNondegenerateCriticalPoint_halfSpace`: the origin of a half-space separates them.
* `isNondegenerateCriticalPoint_iff_B`: comparison with `Manifold.IsNondegenerateCriticalPointB`.
-/

open Set
open scoped Manifold ContDiff Topology InnerProductSpace

namespace Published.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A bilinear form on a finite-dimensional space has corank zero exactly when no non-zero vector
pairs to zero with every vector. -/
theorem mem_corankLocus_zero_iff [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    (B : E →ₗ[ℝ] E →L[ℝ] ℝ) ∈ LinearMap.corankLocus ℝ E (E →L[ℝ] ℝ) 0 ↔
      ∀ u : E, (∀ v : E, B u v = 0) → u = 0 := by
  have hdual : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq
  have hker : LinearMap.ker (B : E →ₗ[ℝ] E →L[ℝ] ℝ) = ⊥ ↔
      ∀ u : E, (∀ v : E, B u v = 0) → u = 0 := by
    rw [LinearMap.ker_eq_bot']
    refine forall_congr' fun u => imp_congr_left ?_
    exact ⟨fun h v => by simpa using congrArg (fun φ : E →L[ℝ] ℝ => φ v) h,
      fun h => ContinuousLinearMap.ext h⟩
  rw [← hker, ← Submodule.finrank_eq_zero]
  have hsum := LinearMap.finrank_range_add_finrank_ker (B : E →ₗ[ℝ] E →L[ℝ] ℝ)
  simp only [LinearMap.corankLocus, mem_ofPred_eq, hdual, min_self, add_zero]
  omega

/-- The `2`-jet of a smooth function is a critical jet exactly when the differential vanishes. -/
theorem jet_mem_corankStratum_iff (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (x : M) :
    Manifold.jet I 𝓘(ℝ) 2 f x ∈ Manifold.JetSpace.corankStratum I M one_le_two 1 ↔
      mfderiv I 𝓘(ℝ) f x = 0 := by
  have h (φ : E →L[ℝ] ℝ) : Module.finrank ℝ (LinearMap.range (φ : E →ₗ[ℝ] ℝ)) + 1 = 1 ↔ φ = 0 := by
    rw [Nat.add_eq_right, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
      ← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_zero]
  exact h (Manifold.JetSpace.differential one_le_two (Manifold.jet I 𝓘(ℝ) 2 f x))

/-- A smooth function has a non-degenerate critical point at `x`, in the sense of jets, exactly
when its differential vanishes there and no non-zero vector pairs to zero with every vector under
the Hessian. -/
theorem isNondegenerateCriticalPoint_iff_hessian [FiniteDimensional ℝ E]
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (x : M) :
    Manifold.IsNondegenerateCriticalPoint I f x ↔
      mfderiv I 𝓘(ℝ) f x = 0 ∧ ∀ u : E, (∀ v : E, Manifold.hessian I f x u v = 0) → u = 0 := by
  rw [← jet_mem_corankStratum_iff, ← mem_corankLocus_zero_iff, ← exists_prop]
  exact Iff.rfl

/-- At an interior point the second derivative does not depend on whether derivatives are taken
within the range of the model. -/
theorem chartHessian_eq_chartHessianB (f : M → ℝ) {x : M} (hx : I.IsInteriorPoint x) :
    Canon.chartHessian I f x = Manifold.chartHessianB I f x := by
  have h : range I ∈ 𝓝 (extChartAt I x x) := range_mem_nhds_isInteriorPoint hx
  have h' : fderivWithin ℝ (f ∘ (extChartAt I x).symm) (range I) =ᶠ[𝓝 (extChartAt I x x)]
      fderiv ℝ (f ∘ (extChartAt I x).symm) := by
    filter_upwards [eventually_mem_nhds_iff.2 h] with y hy
    exact fderivWithin_of_mem_nhds hy
  rw [Canon.chartHessian, Manifold.chartHessianB, fderivWithin_of_mem_nhds h, h'.fderiv_eq]

/-- The two second derivatives taken within the range of the model are the same bilinear form. -/
theorem hessian_eq_chartHessianB (f : M → ℝ) (x : M) :
    Manifold.hessian I f x = Manifold.chartHessianB I f x := by
  simp only [Manifold.hessian, Manifold.chartHessianB, writtenInExtChartAt,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp]

/-- **Non-degenerate critical points.**  For a smooth function `f` the predicate
`Canon.IsNondegenerateCriticalPoint` says that `x` is an interior point and a non-degenerate
critical point in the sense of `Manifold.IsNondegenerateCriticalPoint`. -/
theorem isNondegenerateCriticalPoint_iff [FiniteDimensional ℝ E] (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (x : M) :
    Canon.IsNondegenerateCriticalPoint I f x ↔
      I.IsInteriorPoint x ∧ Manifold.IsNondegenerateCriticalPoint I f x := by
  rw [isNondegenerateCriticalPoint_iff_hessian]
  refine and_congr_right fun hx => ?_
  have h2 : ContMDiffAt I 𝓘(ℝ) 2 f x := contMDiffAt_infty.1 (f.contMDiff x) 2
  rw [chartHessian_eq_chartHessianB (f : M → ℝ) hx, ← hessian_eq_chartHessianB]
  exact ⟨fun h => ⟨h.2.1.2, h.2.2⟩, fun h => ⟨h2, ⟨h2.mdifferentiableAt two_ne_zero, h.1⟩, h.2⟩⟩

/-- On a manifold without boundary, `Canon.IsNondegenerateCriticalPoint` and
`Manifold.IsNondegenerateCriticalPoint` are the same predicate on smooth functions. -/
theorem isNondegenerateCriticalPoint_iff_of_boundarylessManifold [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (x : M) :
    Canon.IsNondegenerateCriticalPoint I f x ↔ Manifold.IsNondegenerateCriticalPoint I f x :=
  (isNondegenerateCriticalPoint_iff f x).trans
    (and_iff_right (BoundarylessManifold.isInteriorPoint (I := I)))

/-- For a function that is twice continuously differentiable near `x`, the predicate
`Canon.IsNondegenerateCriticalPoint` agrees with `Manifold.IsNondegenerateCriticalPointB`. -/
theorem isNondegenerateCriticalPoint_iff_B [FiniteDimensional ℝ E] [IsManifold I 2 M] (f : M → ℝ)
    (x : M) : Canon.IsNondegenerateCriticalPoint I f x ↔
      ContMDiffAt I 𝓘(ℝ) 2 f x ∧ Manifold.IsNondegenerateCriticalPointB I f x := by
  rw [Canon.IsNondegenerateCriticalPoint, Manifold.IsNondegenerateCriticalPointB, and_left_comm]
  refine and_congr_right fun _ => and_congr_right fun hx => and_congr_right fun _ => ?_
  rw [chartHessian_eq_chartHessianB f hx]
  exact forall_congr' fun u => by rw [← not_imp_not, not_forall]

/-- The square of the norm, as a smooth function on the half-space. -/
noncomputable def halfSpaceNormSq (n : ℕ) [NeZero n] :
    C^∞⟮𝓡∂ n, EuclideanHalfSpace n; 𝓘(ℝ), ℝ⟯ where
  val x := ‖(𝓡∂ n) x‖ ^ 2
  property := (contDiff_norm_sq ℝ).contMDiff.comp (𝓡∂ n).contMDiff

/-- The Hessian of the square of the norm at the origin of a half-space is twice the inner
product. -/
theorem hessian_halfSpaceNormSq (n : ℕ) [NeZero n] :
    Manifold.hessian (𝓡∂ n) (halfSpaceNormSq n) 0 = 2 • innerSL ℝ := by
  have hs : UniqueDiffOn ℝ (range (𝓡∂ n)) := (𝓡∂ n).uniqueDiffOn
  have h0 : (𝓡∂ n) 0 ∈ range (𝓡∂ n) := mem_range_self _
  have h1 : EqOn (fderivWithin ℝ (halfSpaceNormSq n ∘ (𝓡∂ n).symm) (range (𝓡∂ n)))
      (fun y => (2 • innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y)
      (range (𝓡∂ n)) := by
    intro y hy
    have he : EqOn (halfSpaceNormSq n ∘ (𝓡∂ n).symm) (fun y => ‖y‖ ^ 2) (range (𝓡∂ n)) :=
      fun z hz => congrArg (fun z => ‖z‖ ^ 2) ((𝓡∂ n).right_inv hz)
    rw [fderivWithin_congr he (he hy)]
    exact ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.hasFDerivWithinAt).fderivWithin (hs y hy)
  rw [hessian_eq_chartHessianB]
  change fderivWithin ℝ (fderivWithin ℝ (halfSpaceNormSq n ∘ (𝓡∂ n).symm) (range (𝓡∂ n)))
    (range (𝓡∂ n)) ((𝓡∂ n) 0) = _
  rw [fderivWithin_congr h1 (h1 h0)]
  exact ContinuousLinearMap.fderivWithin _ (hs _ h0)

/-- The origin is a non-degenerate critical point of the square of the norm on a half-space in the
sense of `Manifold.IsNondegenerateCriticalPoint`, which takes derivatives within the half-space,
but not in the sense of `Canon.IsNondegenerateCriticalPoint`, as it lies on the boundary. -/
theorem isNondegenerateCriticalPoint_halfSpace (n : ℕ) [NeZero n] :
    Manifold.IsNondegenerateCriticalPoint (𝓡∂ n) (halfSpaceNormSq n) 0 ∧
      ¬ Canon.IsNondegenerateCriticalPoint (𝓡∂ n) (halfSpaceNormSq n) 0 := by
  constructor
  · rw [isNondegenerateCriticalPoint_iff_hessian, hessian_halfSpaceNormSq]
    refine ⟨?_, fun u hu => ?_⟩
    · have h1 : MDifferentiableAt (𝓡∂ n) (𝓡 n) (𝓡∂ n) (0 : EuclideanHalfSpace n) :=
        (𝓡∂ n).contMDiff.mdifferentiableAt one_ne_zero
      have h2 : HasFDerivAt (𝕜 := ℝ) (fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2) 0
          ((𝓡∂ n) 0) := by
        simpa [modelWithCornersEuclideanHalfSpace_zero] using
          (hasStrictFDerivAt_norm_sq ((𝓡∂ n) 0)).hasFDerivAt
      exact (h2.hasMFDerivAt.comp _ h1.hasMFDerivAt).mfderiv.trans
        (ContinuousLinearMap.ext fun v => rfl)
    · have := hu u
      rw [smul_apply, smul_apply, innerSL_apply_apply] at this
      simpa using this
  · rintro ⟨h, -⟩
    rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at h
    exact lt_irrefl (0 : ℝ) h

end Published.Links
