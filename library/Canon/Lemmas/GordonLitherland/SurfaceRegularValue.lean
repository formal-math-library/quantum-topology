/-
Regular values of a circle-valued map on a surface in Euclidean 3-space.
-/
import Canon.Lemmas.Analysis.CircleValuedSard
import Canon.Lemmas.Knot.GordonLitherland.TangentCone

/-!
# Regular values on a surface

For a circle-valued map `ψ`, smooth off a set `C`, and a surface `F` the class of almost every
real number is a value at which `ψ` is transverse to `F`: at the points of `F` off `C` with this
value the differential of a lift does not vanish on all tangent vectors of `F`.

## Main results

* `Knot.GordonLitherland.ae_exists_tangent_fderiv_ne_zero`: almost every value is such.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory AddCircle

namespace Knot.GordonLitherland

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Regular values on a surface.**  For almost every `c`, at the points of the surface `F` off
`C` with `ψ = c` a lift of `ψ` is not constant on the tangent plane of `F`. -/
theorem ae_exists_tangent_fderiv_ne_zero {F C : Set E3}
    (hF : ∀ p ∈ F \ C, IsSurfaceAt F p) {ψ : E3 → AddCircle (4 * Real.pi)}
    (hψ : HasSmoothLiftsOn ψ Cᶜ) :
    ∀ᵐ c : ℝ, ∀ p ∈ F \ C, ψ p = (c : AddCircle (4 * Real.pi)) → ∀ (U : Set E3) (f : E3 → ℝ),
      IsOpen U → p ∈ U → ContDiffOn ℝ ∞ f U →
      (∀ y ∈ U, (f y : AddCircle (4 * Real.pi)) = ψ y) →
        ∃ w ∈ tangentConeAt ℝ F p, fderiv ℝ f p w ≠ 0 := by
  have : Nonempty (OpenPartialHomeomorph E3 E3) := ⟨OpenPartialHomeomorph.refl E3⟩
  choose! φ hφ hpφ hFφ using hF
  obtain ⟨t, htF, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun p => (φ p).source) (s := F \ C)
    fun p hp => mem_nhdsWithin_of_mem_nhds ((φ p).open_source.mem_nhds (hpφ p hp))
  set ι : ℝ × ℝ →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (EuclideanSpace.single 1 1 : E3) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 2 1 : E3) with hι
  have hι0 : ∀ u, ι u 0 = 0 := fun u => by simp [hι]
  have hιsurj : ∀ y : E3, y 0 = 0 → ι (y 1, y 2) = y := fun y hy => by
    ext i
    fin_cases i <;> simp [hι, hy]
  set Ω : E3 → Set (ℝ × ℝ) :=
    fun p => ι ⁻¹' ((φ p).target ∩ (φ p).symm ⁻¹' Cᶜ) with hΩ
  have hh : ∀ p ∈ F \ C, HasSmoothLiftsOn (fun u => ψ ((φ p).symm (ι u))) (Ω p) := by
    intro p hp u hu
    obtain ⟨V, hV, huV, g, hg, hgψ⟩ := hψ _ hu.2
    refine ⟨ι ⁻¹' ((φ p).target ∩ (φ p).symm ⁻¹' V),
      ((φ p).isOpen_inter_preimage_symm hV).preimage ι.continuous, ⟨hu.1, huV⟩,
      fun u => g ((φ p).symm (ι u)), ?_, fun v hv => hgψ _ hv.2⟩
    have hs := contMDiffOn_symm_of_mem_maximalAtlas (hφ p hp)
    rw [contMDiffOn_iff_contDiffOn] at hs
    exact hg.comp (hs.comp ι.contDiff.contDiffOn fun v hv => hv.1) fun v hv => hv.2
  filter_upwards [(ae_ball_iff ht).2 fun p hp => ae_isRegularValueOn (hh p (htF hp))] with c hc
  intro q hq hqc U f hU hqU hf hfψ
  obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.1 (hcov hq)
  have hp := htF hpt
  have hflat : φ p q 0 = 0 := (hFφ p hp ▸ mem_image_of_mem (φ p)
    (show q ∈ (φ p).source ∩ F from ⟨hqp, hq.1⟩) : φ p q ∈ (φ p).target ∩ _).2
  set u : ℝ × ℝ := (φ p q 1, φ p q 2) with hu
  have hιu : ι u = φ p q := hιsurj _ hflat
  have hsu : (φ p).symm (ι u) = q := by rw [hιu, (φ p).left_inv hqp]
  have huΩ : u ∈ Ω p := ⟨by rw [hιu]; exact (φ p).map_source hqp,
    by rw [mem_preimage, hsu]; exact hq.2⟩
  have hs := contMDiffOn_symm_of_mem_maximalAtlas (hφ p hp)
  rw [contMDiffOn_iff_contDiffOn] at hs
  have hreg := hc p hpt u huΩ (show ψ ((φ p).symm (ι u)) = _ by rw [hsu, hqc])
    (ι ⁻¹' ((φ p).target ∩ (φ p).symm ⁻¹' U)) (fun v => f ((φ p).symm (ι v)))
    (((φ p).isOpen_inter_preimage_symm hU).preimage ι.continuous)
    ⟨by rw [hιu]; exact (φ p).map_source hqp, by rw [mem_preimage, hsu]; exact hqU⟩
    (hf.comp (hs.comp ι.contDiff.contDiffOn fun v hv => hv.1) fun v hv => hv.2)
    fun v hv => hfψ _ hv.2
  have hd : HasFDerivAt (fun v => f ((φ p).symm (ι v)))
      ((fderiv ℝ f q).comp ((fderiv ℝ (φ p).symm (φ p q)).comp ι)) u := by
    have h1 : HasFDerivAt (φ p).symm (fderiv ℝ (φ p).symm (φ p q)) (ι u) :=
      hιu ▸ (differentiableAt_chart_symm (hφ p hp) ((φ p).map_source hqp)).hasFDerivAt
    have h2 : HasFDerivAt f (fderiv ℝ f q) ((φ p).symm (ι u)) :=
      hsu.symm ▸ ((hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hqU)).hasFDerivAt
    exact h2.comp u (h1.comp u ι.hasFDerivAt)
  rw [hd.fderiv] at hreg
  obtain ⟨v, hv⟩ : ∃ v, ((fderiv ℝ f q).comp ((fderiv ℝ (φ p).symm (φ p q)).comp ι)) v ≠ 0 := by
    by_contra h
    push Not at h
    exact hreg (ContinuousLinearMap.ext h)
  refine ⟨fderiv ℝ (φ p).symm (φ p q) (ι v), ?_, hv⟩
  rw [mem_tangentConeAt_iff_of_surfaceChart (hφ p hp) (hFφ p hp) hqp hq.1,
    fderiv_chart_comp_symm (hφ p hp) hqp, hι0]

end Knot.GordonLitherland
