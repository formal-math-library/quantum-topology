import Canon.Lemmas.Knot.SumPrinciple.CrossesAt
import Canon.Published3.Manifold.CrossesAt

/-!
# Box charts and transverse crossings in Euclidean three-space

A box chart `Knot.IsBoxChart S N τ` of a surface is the inverse of a slice chart whose range is all
of `ℝ³`; in addition it preserves the orientation and stays in `N`. Every surface has such charts
around its points, so a curve crosses a surface in the sense of `Knot.CrossesAt`, which reads its
velocity in a box chart, exactly when it crosses it in the official sense, which uses any slice
chart.

## Main results

* `Published3.Links.BoxCharts.isBoxChart_iff`: box charts are inverses of slice charts.
* `Published3.Links.BoxCharts.crossesAt_iff`: the two notions of crossing agree.
-/

open Set Published2.Submanifold
open scoped Manifold ContDiff Topology

namespace Published3.Links.BoxCharts

variable {S N : Set (EuclideanSpace ℝ (Fin 3))}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}

/-- A slice chart of a surface carries the surface to the plane `x₀ = 0`. -/
theorem mem_iff (he : IsSliceChart e S {0}) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ e.source) :
    x ∈ S ↔ e x 0 = 0 := by
  simpa using he.2 x hx

/-- **Box charts are the inverses of the slice charts with range `ℝ³`** and with domain in `N`, if
their Jacobian determinant is positive. -/
theorem isBoxChart_iff : Knot.IsBoxChart S N τ ↔ (∀ x, 0 < (fderiv ℝ τ x).det) ∧
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      IsSliceChart e S {0} ∧ e.target = univ ∧ e.source ⊆ N ∧ ⇑e.symm = τ := by
  constructor
  · intro h
    have hdet : ∀ x, (fderiv ℝ τ x).det ≠ 0 := fun x => (h.det_pos x).ne'
    let f : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph τ
        (.of_continuous_injective_isOpenMap h.contDiff.continuous h.injective
          (SmoothPush.isOpenMap_of_det_ne_zero h.contDiff hdet))
    have hf : ∀ x, f.symm (τ x) = x := fun x => f.left_inv (mem_univ x)
    refine ⟨h.det_pos, f.symm, ⟨?_, ?_⟩, rfl, fun _ hy => h.range_subset ?_, rfl⟩
    · refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn f.symm).2
        ⟨contMDiffOn_iff_contDiffOn.2 fun y hy => ContDiffAt.contDiffWithinAt ?_,
          contMDiffOn_iff_contDiffOn.2 h.contDiff.contDiffOn⟩
      refine f.contDiffAt_symm hy (f₀' := (fderiv ℝ τ (f.symm y)).toContinuousLinearEquivOfDetNeZero
        (hdet _)) ?_ h.contDiff.contDiffAt
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (h.contDiff.differentiable (by simp) _).hasFDerivAt
    · intro y hy
      obtain ⟨x, rfl⟩ : y ∈ range τ := by simpa [f] using hy
      rw [hf, h.mem_iff]
      simp
    · simpa [f] using hy
  · rintro ⟨hdet, e, he, htarget, hsource, rfl⟩
    have ht : ∀ x, x ∈ e.target := fun x => htarget ▸ mem_univ x
    refine ⟨?_, fun x y h => e.symm.injOn (ht x) (ht y) h, hdet, fun x => ?_, ?_⟩
    · have h := contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas he.1)
      rwa [htarget, contDiffOn_univ] at h
    · rw [mem_iff he (e.map_target (ht x)), e.right_inv (ht x)]
    · rintro _ ⟨x, rfl⟩
      exact hsource (e.map_target (ht x))

/-- The first coordinate of a curve in a slice chart changes by the differential of the chart. -/
theorem hasDerivAt_apply_zero (he : IsSliceChart e S {0}) {δ : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    {p v : EuclideanSpace ℝ (Fin 3)} (hp : δ s = p) (hs : p ∈ e.source) (hδ : HasDerivAt δ v s) :
    HasDerivAt (fun r => e (δ r) 0) (fderiv ℝ e p v 0) s := by
  have h1 : HasFDerivAt e (fderiv ℝ e p) p :=
    (((contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas he.1)).contDiffAt
      (e.open_source.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  exact (EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (h1.comp_hasDerivAt_of_eq s hδ hp.symm)

/-- The velocity of a curve that crosses a surface, read in a box chart, is not tangent to the plane
`x₀ = 0`. -/
theorem crossesAt_iff_of_isBoxChart {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hτ : Knot.IsBoxChart S N τ) {c : EuclideanSpace ℝ (Fin 3)} (hc : τ c = γ t) :
    CrossesAt 3 S γ t ↔ c 0 = 0 ∧ ∃ v, fderiv ℝ τ c v = deriv γ t ∧ v 0 ≠ 0 := by
  let L := (fderiv ℝ τ c).toContinuousLinearEquivOfDetNeZero (hτ.det_pos c).ne'
  -- the line through `c` in the direction `v` is carried to a curve through `γ t`
  have hline : ∀ v, HasDerivAt (fun s : ℝ => c + s • v) v 0 := fun v => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add c
  have hδ : ∀ v, HasDerivAt (fun s : ℝ => τ (c + s • v)) (fderiv ℝ τ c v) 0 := fun v =>
    (hτ.contDiff.differentiable (by simp) c).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline v) (by simp)
  have h0 : ∀ v, τ (c + (0 : ℝ) • v) = γ t := fun v => by rw [zero_smul, add_zero, hc]
  constructor
  · rintro ⟨hγ, hS, e, he, hte, h⟩
    have hc0 : c 0 = 0 := (hτ.mem_iff c).1 (hc ▸ hS)
    have hv : fderiv ℝ τ c (L.symm (deriv γ t)) = deriv γ t := L.apply_symm_apply _
    refine ⟨hc0, L.symm (deriv γ t), hv, fun hv0 => h ?_⟩
    -- otherwise this curve would stay on the surface
    generalize L.symm (deriv γ t) = v at hv hv0
    rw [(hasDerivAt_apply_zero he rfl hte
      (mdifferentiableAt_iff_differentiableAt.1 hγ).hasDerivAt).deriv, ← hv]
    refine (hasDerivAt_apply_zero he (h0 v) hte (hδ v)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(hδ v).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (h0 v ▸ hte))] with s hs
    exact (mem_iff he hs).1 ((hτ.mem_iff _).2 (by simp [hc0, hv0]))
  · rintro ⟨hc0, v, hv, hv0⟩
    obtain ⟨-, e, he, htarget, -, rfl⟩ := isBoxChart_iff.1 hτ
    have ht : ∀ x, x ∈ e.target := fun x => htarget ▸ mem_univ x
    have hte : γ t ∈ e.source := hc ▸ e.map_target (ht c)
    have hγ : DifferentiableAt ℝ γ t := differentiableAt_of_deriv_ne_zero fun h => hv0 (by
      rw [L.injective (hv.trans (h.trans (map_zero L).symm))]
      rfl)
    refine ⟨mdifferentiableAt_iff_differentiableAt.2 hγ, hc ▸ (hτ.mem_iff c).2 hc0, e, he, hte, ?_⟩
    have h1 := hasDerivAt_apply_zero he (h0 v) hte (hδ v)
    simp only [e.right_inv (ht _)] at h1
    rw [(hasDerivAt_apply_zero he rfl hte hγ.hasDerivAt).deriv, ← hv, h1.unique
      ((EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 (hline v))]
    exact hv0

/-- **The two notions of crossing agree.** -/
theorem crossesAt_iff (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Knot.CrossesAt S γ t ↔ CrossesAt 3 S γ t := by
  constructor
  · rintro ⟨κ, c, v, hκ, hc, hκc, hv, hv0⟩
    exact (crossesAt_iff_of_isBoxChart hκ hκc).2 ⟨hc, v, hv, hv0⟩
  · intro h
    obtain ⟨e, he, hte, -⟩ := h.2.2
    have himage : e '' (e.source ∩ S) = e.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
        exact ⟨e.map_source hx, (mem_iff he hx).1 hxS⟩
      · rintro ⟨hy, hy0⟩
        refine ⟨e.symm y, ⟨e.map_target hy, (mem_iff he (e.map_target hy)).2 ?_⟩, e.right_inv hy⟩
        rwa [e.right_inv hy]
    obtain ⟨κ, hκ, hκ0⟩ := Knot.IsSurfaceAt.exists_isBoxChart (S := S) (p := γ t)
      ⟨e, he.1, hte, himage⟩ h.2.1 isOpen_univ (mem_univ _)
    obtain ⟨hc, v, hv, hv0⟩ := (crossesAt_iff_of_isBoxChart hκ hκ0).1 h
    exact ⟨κ, 0, v, hκ, hc, hκ0, hv, hv0⟩

end Published3.Links.BoxCharts
