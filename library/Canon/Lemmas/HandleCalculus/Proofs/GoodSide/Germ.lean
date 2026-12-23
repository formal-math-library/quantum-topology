/-
Critical points read in parametrisations of a three-manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthCritical
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stability

/-!
# Critical points read in parametrisations

An injective map of an open set of space with bijective differentials is the inverse of a chart.
A critical point of a function at which its expression in such a map has a diagonal second
derivative without zero entries and two positive ones is non-degenerate and low.

## Main results

* `HandleCalculus.exists_chart_of_injOn`: the chart;
* `HandleCalculus.isCriticalPoint_iff_of_param`: critical points in a parametrisation;
* `HandleCalculus.isNondegenerate_isLow_of_param`: diagonal second derivatives.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A function whose derivative has the coordinates `G` near a point has there the second
derivative with the rows `G'`. -/
theorem fderiv_fderiv_eq_of_coordinates {F : E3 → ℝ} {G : Fin 3 → E3 → ℝ} {G' : Fin 3 → E3 →L[ℝ] ℝ}
    {y : E3}
    (hF : ∀ᶠ z in 𝓝 y, HasFDerivAt F (∑ l, G l z • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) z)
    (hG : ∀ l, HasFDerivAt (G l) (G' l) y) (u v : E3) :
    fderiv ℝ (fderiv ℝ F) y u v = ∑ l, G' l u * v l := by
  have he : fderiv ℝ F =ᶠ[𝓝 y]
      fun z => ∑ l, G l z • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) := hF.mono fun z hz => hz.fderiv
  have hs : HasFDerivAt (fun z => ∑ l, G l z • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ))
      (∑ l, (G' l).smulRight (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) y :=
    HasFDerivAt.fun_sum fun l _ => (hG l).smul_const (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)
  rw [he.fderiv_eq, hs.fderiv]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {Φ : E3 → M} {W : Set E3}

/-- An injective map of an open set of space with bijective differentials is the inverse of a
chart. -/
theorem exists_chart_of_injOn (hW : IsOpen W) (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ W)
    (hinj : InjOn Φ W) (hbij : ∀ y ∈ W, Bijective (mfderiv (𝓡 3) (𝓡 3) Φ y)) :
    ∃ ψ : OpenPartialHomeomorph M E3, ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      ψ.source = Φ '' W ∧ ψ.target = W ∧ (∀ y ∈ W, ψ (Φ y) = y) ∧ ⇑ψ.symm = Φ := by
  have hinv := fun y hy => map_nhds_and_contMDiffAt_invFunOn hW hΦ hinj hy (hbij y hy)
  set e : OpenPartialHomeomorph E3 M :=
    { toPartialEquiv := hinj.toPartialEquiv Φ W
      open_source := hW
      open_target := by
        refine isOpen_iff_mem_nhds.2 ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [← (hinv y hy).1]
        exact image_mem_map (hW.mem_nhds hy)
      continuousOn_toFun := hΦ.continuousOn
      continuousOn_invFun := by
        rintro _ ⟨y, hy, rfl⟩
        exact (hinv y hy).2.continuousAt.continuousWithinAt }
  refine ⟨e.symm, e.symm.mem_maximalAtlas_of_contMDiffOn ?_ hΦ, rfl, rfl, fun y hy => e.left_inv hy,
    rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (hinv y hy).2.contMDiffWithinAt

variable {f : M → ℝ}

/-- A point of a parametrised set is critical exactly if the expression of the function is. -/
theorem isCriticalPoint_iff_of_param (hW : IsOpen W) (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ W)
    (hinj : InjOn Φ W) (hbij : ∀ y ∈ W, Bijective (mfderiv (𝓡 3) (𝓡 3) Φ y))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {y : E3} (hy : y ∈ W) :
    IsCriticalPoint (𝓡 3) f (Φ y) ↔ fderiv ℝ (f ∘ Φ) y = 0 := by
  obtain ⟨ψ, hψ, hsrc, -, hval, hsymm⟩ := exists_chart_of_injOn hW hΦ hinj hbij
  rw [isCriticalPoint_iff_fderiv_extend_eq_zero hψ (hsrc ▸ mem_image_of_mem Φ hy)
    BoundarylessManifold.isInteriorPoint (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq, comp_apply, id_eq,
    hval y hy, hsymm]

/-- A point where the expression of the function is critical with a diagonal second derivative
without zero entries is non-degenerate, and low exactly if two of the entries are positive. -/
theorem isNondegenerate_isLow_iff_of_param (hW : IsOpen W)
    (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ W)
    (hinj : InjOn Φ W) (hbij : ∀ y ∈ W, Bijective (mfderiv (𝓡 3) (𝓡 3) Φ y))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {y : E3} (hy : y ∈ W) {F : E3 → ℝ}
    (hev : f ∘ Φ =ᶠ[𝓝 y] F) (h0 : fderiv ℝ F y = 0) {d : Fin 3 → ℝ} (hd : ∀ l, d l ≠ 0)
    (h2 : ∀ u v, fderiv ℝ (fderiv ℝ F) y u v = ∑ l, d l * u l * v l) :
    IsNondegenerateCriticalPoint (𝓡 3) f (Φ y) ∧
      (IsLowCritical f (Φ y) ↔ ∃ i j, i ≠ j ∧ 0 < d i ∧ 0 < d j) := by
  obtain ⟨ψ, hψ, hsrc, -, hval, hsymm⟩ := exists_chart_of_injOn hW hΦ hinj hbij
  have hm : Φ y ∈ ψ.source := hsrc ▸ mem_image_of_mem Φ hy
  have hf2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 2 f (Φ y) :=
    hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hc : IsCriticalPoint (𝓡 3) f (Φ y) :=
    (isCriticalPoint_iff_of_param hW hΦ hinj hbij hf hy).2 (by rw [hev.fderiv_eq, h0])
  obtain ⟨T, hT⟩ := exists_chartHessian_eq_of_mem_maximalAtlas hψ hm hf2 hc
  have hH : ∀ u v, chartHessian (𝓡 3) f (Φ y) u v = ∑ l, d l * T u l * T v l := fun u v => by
    rw [hT, hval y hy, hsymm, hev.fderiv.fderiv_eq, h2]
  have hiff := exists_plane_pos_iff (H := chartHessian (𝓡 3) f (Φ y)) (T := T)
    (fun v => ?_) hd
  refine ⟨⟨BoundarylessManifold.isInteriorPoint, hf2, hc, fun u hu => ?_⟩,
    ⟨fun h => hiff.1 h.2, fun h => ⟨hc, hiff.2 h⟩⟩⟩
  · have hTu : T u = 0 := by
      ext l
      have := hu (T.symm (EuclideanSpace.single l 1))
      rw [hH, Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)] at this
      simpa [hd l] using this
    simpa using hTu
  · rw [hH]
    exact Finset.sum_congr rfl fun l _ => by ring

/-- A point where the expression of the function is critical with a diagonal second derivative
without zero entries and with two positive ones is non-degenerate and low. -/
theorem isNondegenerate_isLow_of_param (hW : IsOpen W) (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ W)
    (hinj : InjOn Φ W) (hbij : ∀ y ∈ W, Bijective (mfderiv (𝓡 3) (𝓡 3) Φ y))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {y : E3} (hy : y ∈ W) {F : E3 → ℝ}
    (hev : f ∘ Φ =ᶠ[𝓝 y] F) (h0 : fderiv ℝ F y = 0) {d : Fin 3 → ℝ} (hd : ∀ l, d l ≠ 0)
    (h2 : ∀ u v, fderiv ℝ (fderiv ℝ F) y u v = ∑ l, d l * u l * v l)
    (hpos : ∃ i j, i ≠ j ∧ 0 < d i ∧ 0 < d j) :
    IsNondegenerateCriticalPoint (𝓡 3) f (Φ y) ∧ IsLowCritical f (Φ y) :=
  ⟨(isNondegenerate_isLow_iff_of_param hW hΦ hinj hbij hf hy hev h0 hd h2).1,
    (isNondegenerate_isLow_iff_of_param hW hΦ hinj hbij hf hy hev h0 hd h2).2.2 hpos⟩

end HandleCalculus

end
