/-
Calculus with smooth vectors along maps into the product of a surface and the line.
-/
import Canon.Lemmas.Links2.Proofs.SkeinCategory.VectorsAlong
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch

/-!
# Calculus with vectors along maps into a thickened surface

Vectors along a map into `M × ℝ`, for a surface `M`, are smooth (`IsSmoothAlongAt`) after a smooth
change of the parameter, and the derivatives of a smooth map are smooth along it. Quotients of
determinants of smooth vectors are smooth functions, and smooth vectors are smooth curves of the
tangent bundle of `M × ℝ`.

## Main results

* `Published2.Links.SkeinCategory.isSmoothAlongAt_spaceDeriv`
* `Published2.Links.SkeinCategory.contDiffWithinAt_det3_div`
* `Published2.Links.SkeinCategory.IsSmoothAlongAt.contMDiffWithinAt`
-/

open Set Filter Function TopologicalSpace Bundle RibbonGraphB FurtherNotions.SurfaceDeformation
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.SkeinCategory

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → M × ℝ} {n a b c a' b' c' : E → ℝ × ℝ × ℝ} {S : Set E} {z₀ : E}

/-- A map into `M × ℝ` is smooth when its two components are. -/
theorem contMDiff_space_iff : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f ↔
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z => (f z).1) ∧ ContDiff ℝ ∞ fun z => (f z).2 :=
  (contMDiff_prod_iff f).trans (and_congr_right' contMDiff_iff_contDiff)

/-- The differential of a map of a product into `M × ℝ` in the directions of the second factor. -/
theorem spaceDeriv_slice {g : E × F → M × ℝ}
    (hg : ContMDiff 𝓘(ℝ, E × F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ g) (t : E) (q v : F) :
    spaceDeriv (fun q => g (t, q)) q v = spaceDeriv g (t, q) (0, v) :=
  spaceDeriv_comp (P := g) (g := fun q => (t, q)) (hg.mdifferentiableAt (by simp))
    (hasFDerivAt_prodMk_right t q) v

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- Smooth vectors stay smooth after a smooth change of the parameter. -/
theorem IsSmoothAlongAt.comp {g : F → E} {T : Set F} {y : F} (h : IsSmoothAlongAt f n S (g y))
    (hg : ContDiffWithinAt ℝ ∞ g T y) (hgS : MapsTo g T S) :
    IsSmoothAlongAt (fun y => f (g y)) (fun y => n (g y)) T y :=
  ⟨h.1.comp y hg.contMDiffWithinAt hgS, h.2.comp y hg hgS⟩

/-- The derivative of a smooth map in a direction is smooth along it. -/
theorem isSmoothAlongAt_spaceDeriv (hf : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f) (v : E) :
    IsSmoothAlongAt f (fun z => spaceDeriv f z v) S z₀ := by
  obtain ⟨h1, h2⟩ := contMDiff_space_iff.1 hf
  have h3 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun z : E => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, E) E) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  refine ⟨((h1.contMDiff_tangentMap (m := ∞) le_rfl).comp h3).contMDiffAt.contMDiffWithinAt, ?_⟩
  exact ((h2.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffWithinAt

/-- Quotients of determinants of smooth vectors are smooth. -/
theorem contDiffWithinAt_det3_div [IsOrientedAtlas M]
    (hf : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z => (f z).1) S z₀)
    (ha : IsSmoothAlongAt f a S z₀) (hb : IsSmoothAlongAt f b S z₀) (hc : IsSmoothAlongAt f c S z₀)
    (ha' : IsSmoothAlongAt f a' S z₀) (hb' : IsSmoothAlongAt f b' S z₀)
    (hc' : IsSmoothAlongAt f c' S z₀) (h0 : det3 (a' z₀) (b' z₀) (c' z₀) ≠ 0) :
    ContDiffWithinAt ℝ ∞
      (fun z => det3 (a z) (b z) (c z) / det3 (a' z) (b' z) (c' z)) S z₀ := by
  have hx := mem_chart_source (ℝ × ℝ) (f z₀).1
  set L : E → ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := fun z => mapDeriv (chartAt (ℝ × ℝ) (f z₀).1) (f z).1
  have h3 : ContDiff ℝ ∞ fun w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => det3 w.1 w.2.1 w.2.2 := by
    unfold det3
    fun_prop
  have hdet : ∀ {a b c : E → ℝ × ℝ × ℝ}, IsSmoothAlongAt f a S z₀ → IsSmoothAlongAt f b S z₀ →
      IsSmoothAlongAt f c S z₀ →
      ContDiffWithinAt ℝ ∞ (fun z => det3 (L z (a z)) (L z (b z)) (L z (c z))) S z₀ :=
    fun ha hb hc => h3.contDiffAt.comp_contDiffWithinAt z₀
      (((isSmoothAlongAt_iff hf hx).1 ha).prodMk (((isSmoothAlongAt_iff hf hx).1 hb).prodMk
        ((isSmoothAlongAt_iff hf hx).1 hc)))
  have key : ∀ z, (f z).1 ∈ (chartAt (ℝ × ℝ) (f z₀).1).source → ∃ d > 0, ∀ a b c : ℝ × ℝ × ℝ,
      det3 (L z a) (L z b) (L z c) = d * det3 a b c := fun z hz => by
    refine ⟨_, ?_, fun a b c => det3_mapDeriv _ _ a b c⟩
    have h := (det3_mapDeriv_chart_pos_iff hz (1, 0, 0) (0, 1, 0) (0, 0, 1)).2 (by norm_num [det3])
    rw [det3_mapDeriv] at h
    simpa [det3] using h
  obtain ⟨d, hd, he⟩ := key z₀ hx
  refine ((hdet ha hb hc).div (hdet ha' hb' hc') ?_).congr_of_eventuallyEq ?_ ?_
  · rw [he]
    exact mul_ne_zero hd.ne' h0
  · filter_upwards [hf.continuousWithinAt ((chartAt (ℝ × ℝ) (f z₀).1).open_source.mem_nhds hx)]
      with z hz
    obtain ⟨d, hd, he⟩ := key z hz
    rw [Pi.div_apply, he, he, mul_div_mul_left _ _ hd.ne']
  · rw [Pi.div_apply, he, he, mul_div_mul_left _ _ hd.ne']

/-- Smooth vectors along a smooth map are a smooth map to the tangent bundle of `M × ℝ`. -/
theorem IsSmoothAlongAt.contMDiffWithinAt (h : IsSmoothAlongAt f n S z₀)
    (hf : ContDiffWithinAt ℝ ∞ (fun z => (f z).2) S z₀) :
    ContMDiffWithinAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)).tangent ∞ (fun z =>
      (⟨f z, (((n z).1, (n z).2.1), (n z).2.2)⟩ :
        TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (M × ℝ))) S z₀ := by
  have hline : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ).tangent ∞
      (fun z => (⟨(f z).2, (n z).2.2⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) S z₀ := by
    rw [contMDiffWithinAt_totalSpace]
    refine ⟨hf.contMDiffWithinAt, ?_⟩
    simp only [TangentBundle.trivializationAt_apply, mfld_simps]
    simpa [chartAt_self_eq] using h.2.contMDiffWithinAt
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ × ℝ)) (M := M) (I' := 𝓘(ℝ, ℝ))
    (M' := ℝ)).contMDiffAt.comp_contMDiffWithinAt z₀ (h.1.prodMk hline)

end Published2.Links.SkeinCategory
