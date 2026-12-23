/-
The derivative of a change of charts, and of a curve read in a chart.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Changes of charts

Two charts of the smooth structure of a manifold differ by a map whose derivative is invertible,
and a differentiable curve read in the one has the velocity read in the other, carried along by
this derivative.

## Main results

* `Published3.exists_hasFDerivAt_transition`: the change of charts has an invertible derivative.
* `Published3.differentiableAt_chart_comp`: a differentiable curve read in a chart is
  differentiable.
* `Published3.deriv_chart_comp`: the two readings of the velocity of a curve.
-/

open scoped Manifold ContDiff Topology

namespace Published3

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- The change of charts is differentiable. -/
theorem differentiableAt_transition (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {p : M} (hp : p ∈ e.source)
    (hp' : p ∈ e'.source) : DifferentiableAt ℝ (e' ∘ e.symm) (e p) := by
  have h1 := (contMDiffOn_of_mem_maximalAtlas he').comp' (contMDiffOn_symm_of_mem_maximalAtlas he)
  have h2 : e.target ∩ e.symm ⁻¹' e'.source ∈ 𝓝 (e p) :=
    (e.isOpen_inter_preimage_symm e'.open_source).mem_nhds
      ⟨e.map_source hp, by rwa [Set.mem_preimage, e.left_inv hp]⟩
  exact ((contMDiffOn_iff_contDiffOn.1 h1).contDiffAt h2).differentiableAt (by simp)

/-- The change between two charts of the smooth structure has an invertible derivative. -/
theorem exists_hasFDerivAt_transition (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {p : M} (hp : p ∈ e.source)
    (hp' : p ∈ e'.source) :
    ∃ D : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt (e' ∘ e.symm) (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (e p) := by
  have key : ∀ {f f' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
      (_ : f ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (_ : f' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
      (_ : p ∈ f.source) (_ : p ∈ f'.source),
      (fderiv ℝ (f' ∘ f.symm) (f p)).comp (fderiv ℝ (f ∘ f'.symm) (f' p)) =
        ContinuousLinearMap.id ℝ _ := by
    intro f f' hf hf' h h'
    have h1 : (f ∘ f'.symm) (f' p) = f p := congrArg f (f'.left_inv h')
    have h2 : HasFDerivAt (f' ∘ f.symm) (fderiv ℝ (f' ∘ f.symm) (f p)) ((f ∘ f'.symm) (f' p)) := by
      rw [h1]
      exact (differentiableAt_transition hf hf' h h').hasFDerivAt
    have h3 := h2.comp (f' p) (differentiableAt_transition hf' hf h' h).hasFDerivAt
    refine h3.unique ((hasFDerivAt_id (f' p)).congr_of_eventuallyEq ?_)
    have h4 : f'.target ∩ f'.symm ⁻¹' f.source ∈ 𝓝 (f' p) :=
      (f'.isOpen_inter_preimage_symm f.open_source).mem_nhds
        ⟨f'.map_source h', by rwa [Set.mem_preimage, f'.left_inv h']⟩
    filter_upwards [h4] with y hy
    simp only [Function.comp_apply, id]
    rw [f.left_inv hy.2, f'.right_inv hy.1]
  exact ⟨ContinuousLinearEquiv.equivOfInverse _ _
    (fun v => congrArg (fun A => A v) (key he' he hp' hp))
    (fun v => congrArg (fun A => A v) (key he he' hp hp')),
    (differentiableAt_transition he he' hp hp').hasFDerivAt⟩

/-- A differentiable curve read in a chart is differentiable. -/
theorem differentiableAt_chart_comp [IsManifold (𝓡 n) ∞ M]
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) {γ : ℝ → M} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t) (ht : γ t ∈ e.source) :
    DifferentiableAt ℝ (fun s => e (γ s)) t := by
  have h1 : MDifferentiableAt (𝓡 n) (𝓡 n) e (γ t) :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds ht)).mdifferentiableAt
      (by simp)
  exact mdifferentiableAt_iff_differentiableAt.1 (h1.comp t hγ)

/-- The velocity of a curve read in the chart `e'` is the one read in the chart `e`, carried along
by the derivative of the change of charts. -/
theorem deriv_chart_comp [IsManifold (𝓡 n) ∞ M] (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t) (ht : γ t ∈ e.source)
    {D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hD : HasFDerivAt (e' ∘ e.symm) D (e (γ t))) :
    HasDerivAt (fun s => e' (γ s)) (D (deriv (fun s => e (γ s)) t)) t := by
  have h1 := hD.comp_hasDerivAt t (differentiableAt_chart_comp he hγ ht).hasDerivAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hγ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds ht)] with s hs
  exact congrArg e' (e.left_inv hs).symm

end Published3
