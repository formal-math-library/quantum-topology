/-
The changes of charts of a Riemann surface with boundary preserve orientation.
-/
import Canon.Lemmas.Manifold.CoordChangeOrientation
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.RiemannSurface.Bordered
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Changes of charts of a Riemann surface with boundary preserve orientation

At interior points a change of charts is holomorphic, so that its differential has positive
determinant, and the sign of the determinant is locally constant.

## Main results

* `SkeinCount.det_tangentCoordChange_pos`: the determinants are positive.
-/

noncomputable section

open Set Module BorderedRiemannSurface
open scoped Manifold ContDiff Topology

namespace SkeinCount

/-- The complex coordinate `v 1 + i v 0` of the plane of the half-plane. -/
def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ⟨v 1, v 0⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun c v => by apply Complex.ext <;> simp
      invFun := fun z => WithLp.toLp 2 ![z.im, z.re]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }

/-- The complex coordinate of a vector of the plane. -/
theorem planeEquiv_apply (v : EuclideanSpace ℝ (Fin 2)) : planeEquiv v = ⟨v 1, v 0⟩ := rfl

/-- The complex coordinate gives back the point of the half-plane. -/
theorem ofComplex_planeEquiv (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanHalfSpace.ofComplex (planeEquiv v) = (𝓡∂ 2).symm v :=
  congrArg (𝓡∂ 2).symm (planeEquiv.symm_apply_apply v)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- At interior points the changes of coordinates are complex linear. -/
theorem det_tangentCoordChange_nonneg {x x₀ y : S}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hy₀ : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) (hi : (𝓡∂ 2).IsInteriorPoint y) :
    0 ≤ (tangentCoordChange (𝓡∂ 2) x x₀ y).det := by
  set e := chartAt (EuclideanHalfSpace 2) x
  set e' := chartAt (EuclideanHalfSpace 2) x₀
  set w : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) x y with hw
  let g : ℂ → ℂ := EuclideanHalfSpace.toComplex ∘ (e' ∘ e.symm) ∘ EuclideanHalfSpace.ofComplex
  have hw0 : 0 < w 0 := by
    have h := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := 𝓡∂ 2) (n := ∞) (by norm_num)
      (chart_mem_atlas (EuclideanHalfSpace 2) x) hy).1 hi
    have h' := interior_mono (OpenPartialHomeomorph.extend_target_subset_range e) h
    rw [interior_range_modelWithCornersEuclideanHalfSpace] at h'
    exact h'
  have hz : planeEquiv w ∈ {z : ℂ | 0 < z.im ∧
      EuclideanHalfSpace.ofComplex z ∈ (e.symm ≫ₕ e').source} := by
    refine ⟨hw0, ?_⟩
    rw [ofComplex_planeEquiv]
    have h : (𝓡∂ 2).symm w = e y := (𝓡∂ 2).left_inv (e y)
    rw [h]
    refine ⟨e.map_source hy, ?_⟩
    show e.symm (e y) ∈ e'.source
    rwa [e.left_inv hy]
  have hopen : IsOpen {z : ℂ | 0 < z.im ∧
      EuclideanHalfSpace.ofComplex z ∈ (e.symm ≫ₕ e').source} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      ((e.symm ≫ₕ e').open_source.preimage EuclideanHalfSpace.continuous_ofComplex)
  have hg : HasFDerivAt g ((fderiv ℂ g (planeEquiv w)).restrictScalars ℝ) (planeEquiv w) :=
    ((isHolomorphicInside e (chart_mem_atlas _ x) e' (chart_mem_atlas _ x₀)).differentiableAt
      (hopen.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ
  have hF : HasFDerivAt (extChartAt (𝓡∂ 2) x₀ ∘ (extChartAt (𝓡∂ 2) x).symm)
      ((planeEquiv.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (((fderiv ℂ g (planeEquiv w)).restrictScalars ℝ).comp
          (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) w := by
    refine (planeEquiv.symm.hasFDerivAt.comp w
      (hg.comp w planeEquiv.hasFDerivAt)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u => ?_)
    show (e' (e.symm ((𝓡∂ 2).symm u))).val =
      planeEquiv.symm (EuclideanHalfSpace.toComplex
        (e' (e.symm (EuclideanHalfSpace.ofComplex (planeEquiv u)))))
    rw [ofComplex_planeEquiv]
    exact (planeEquiv.symm_apply_apply _).symm
  rw [tangentCoordChange_def,
    hF.hasFDerivWithinAt.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ (mem_range_self _))]
  have h2 := LinearMap.det_conj ((fderiv ℂ g (planeEquiv w)).toLinearMap.restrictScalars ℝ)
    planeEquiv.symm.toLinearEquiv
  refine le_of_le_of_eq ?_ h2.symm
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-- All changes of coordinates preserve orientation. -/
theorem det_tangentCoordChange_pos {x x₀ y : S}
    (hy : y ∈ (chartAt (EuclideanHalfSpace 2) x).source)
    (hy₀ : y ∈ (chartAt (EuclideanHalfSpace 2) x₀).source) :
    0 < (tangentCoordChange (𝓡∂ 2) x x₀ y).det := by
  have h := Manifold.eventually_det_tangentCoordChange_mul_pos (I := 𝓡∂ 2) hy hy₀
  have ho := ((chartAt (EuclideanHalfSpace 2) x).open_source.mem_nhds hy)
  have ho₀ := ((chartAt (EuclideanHalfSpace 2) x₀).open_source.mem_nhds hy₀)
  obtain ⟨y', hy', hi⟩ := mem_closure_iff_nhds.1 ((𝓡∂ 2).dense_interior (M := S) y) _
    (Filter.inter_mem h (Filter.inter_mem ho ho₀))
  exact pos_of_mul_pos_right hy'.1 (det_tangentCoordChange_nonneg hy'.2.1 hy'.2.2 hi)

end SkeinCount
