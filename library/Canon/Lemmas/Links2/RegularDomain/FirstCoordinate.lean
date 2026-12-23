import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.FiniteSetChart
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Charts with a given first coordinate

Let `M` be a smooth manifold of dimension `n ≥ 1`.  A smooth function is the first coordinate of a
chart near each point where its differential is not zero, and every point has small charts whose
first coordinate is positive.

## Main results

* `Manifold.exists_mem_maximalAtlas_apply_zero_eq`: a function with nonzero differential.
* `Manifold.exists_mem_maximalAtlas_apply_zero_pos`: a positive first coordinate.
-/

open Set Function
open scoped ContDiff Manifold

namespace Manifold

variable {n : ℕ} [NeZero n]

/-- A nonzero linear form on `ℝⁿ` is the first coordinate of a linear automorphism. -/
theorem exists_continuousLinearEquiv_apply_zero_eq {D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hD : D ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∀ y, L y 0 = D y := by
  obtain ⟨v, hv⟩ : ∃ v, D v = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, D w ≠ 0 := by
      by_contra! h
      exact hD (ContinuousLinearMap.ext h)
    exact ⟨(D w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  have hv0 : v ≠ 0 := fun h => one_ne_zero (hv.symm.trans (by rw [h, map_zero]))
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he : e 0 = 1 := by simp [e]
  obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ) hv0
    (show e ≠ 0 from fun h => one_ne_zero (he.symm.trans (by rw [h]; rfl)))
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.toLinearMap + (D.toLinearMap -
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).toLinearMap.comp A.toLinearMap).smulRight e
  have hT : ∀ y, T y = A y + (D y - A y 0) • e := fun y => rfl
  have hT0 : ∀ y, T y 0 = D y := fun y => by
    rw [hT, PiLp.add_apply, PiLp.smul_apply, he, smul_eq_mul]
    ring
  have hi : Injective T := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 : D y = 0 := by rw [← hT0, hy]; rfl
    have h1 : A y = A (A y 0 • v) := by
      rw [map_smul, hA]
      rw [hT, h0, zero_sub, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hy
      exact hy
    have h2 := A.injective h1
    have h3 : A y 0 = 0 := by
      rw [h2, map_smul, hv, smul_eq_mul, mul_one] at h0
      exact h0
    rw [h2, h3, zero_smul]
  exact ⟨(LinearEquiv.ofInjectiveEndo T hi).toContinuousLinearEquiv, hT0⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {U : Set M} {x : M}

/-- A smooth function is the first coordinate of a chart near each point where its differential is
not zero. -/
theorem exists_mem_maximalAtlas_apply_zero_eq (hU : IsOpen U) (hx : x ∈ U) {f : M → ℝ}
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ f U) (hdf : mfderiv (𝓡 n) 𝓘(ℝ) f x ≠ 0) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, x ∈ e.source ∧ e.source ⊆ U ∧
      ∀ y ∈ e.source, e y 0 = f y := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  let V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.isOpen_inter_preimage_symm hU
  have hxV : c x ∈ V := ⟨mem_chart_target _ x, by
    rw [mem_preimage, c.left_inv (mem_chart_source _ x)]
    exact hx⟩
  let g := f ∘ c.symm
  have hg : ContDiffOn ℝ ∞ g V := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hf.comp ((contMDiffOn_chart_symm (I := 𝓡 n) (x := x)).mono inter_subset_left)
      fun y hy => hy.2
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mfderiv (𝓡 n) 𝓘(ℝ) f x
  have hD : HasFDerivAt g D (c x) := by
    have h := ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.2
    refine hasFDerivWithinAt_univ.mp ?_
    simp only [writtenInExtChartAt, chartAt_self_eq, mfld_simps] at h
    exact h
  obtain ⟨L, hL⟩ := exists_continuousLinearEquiv_apply_zero_eq hdf
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he : e 0 = 1 := by simp [e]
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => L y + (g y - D y) • e
  have hG : ContDiffOn ℝ ∞ G V :=
    L.contDiff.contDiffOn.add ((hg.sub D.contDiff.contDiffOn).smul contDiffOn_const)
  have hGd : HasFDerivAt G (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (c x) := by
    refine (L.hasFDerivAt.add ((hD.sub D.hasFDerivAt).smul_const e)).congr_fderiv ?_
    rw [sub_self, ContinuousLinearMap.zero_smulRight, add_zero]
  obtain ⟨Γ, hxΓ, hΓV, hΓG, hΓ, hΓs⟩ := exists_openPartialHomeomorph_contDiffOn hV hxV hG hGd
  refine ⟨c.trans Γ, ?_, ⟨mem_chart_source _ x, hxΓ⟩, ?_, ?_⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Γ Γ.source := contMDiffOn_iff_contDiffOn.mpr hΓ
      exact h1.comp ((contMDiffOn_chart (I := 𝓡 n) (x := x)).mono fun y hy => hy.1)
        fun y hy => hy.2
    · have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ Γ.symm Γ.target := contMDiffOn_iff_contDiffOn.mpr hΓs
      exact (contMDiffOn_chart_symm (I := 𝓡 n) (x := x)).comp (h1.mono fun y hy => hy.1)
        fun y hy => hy.2
  · rintro y ⟨hy, hyΓ⟩
    have h1 : c.symm (c y) ∈ U := (hΓV hyΓ).2
    rwa [c.left_inv hy] at h1
  · rintro y ⟨hy, hyΓ⟩
    change Γ (c y) 0 = f y
    rw [hΓG]
    change (L (c y) + (f (c.symm (c y)) - D (c y)) • e) 0 = f y
    rw [PiLp.add_apply, PiLp.smul_apply, he, hL, c.left_inv hy, smul_eq_mul]
    change D (c y) + _ = _
    ring

/-- Every point of an open set has a chart in this set whose first coordinate is positive. -/
theorem exists_mem_maximalAtlas_apply_zero_pos (hU : IsOpen U) (hx : x ∈ U) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, x ∈ e.source ∧ e.source ⊆ U ∧
      ∀ y ∈ e.source, 0 < e y 0 := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  let a : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1 - c x
  have hφ := StructureGroupoid.trans_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) (n := ∞) x) (addRight_mem_contDiffGroupoid ∞ a)
  set φ := c.trans (Homeomorph.addRight a).toOpenPartialHomeomorph
  have hx0 : φ x 0 = 1 := by
    change (c x + a) 0 = 1
    simp [a]
  have hc : ContinuousOn (fun y => φ y 0) φ.source :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).continuous.comp_continuousOn φ.continuousOn
  have hxφ : x ∈ φ.source := ⟨mem_chart_source _ x, trivial⟩
  have hV : IsOpen (φ.source ∩ (fun y => φ y 0) ⁻¹' Ioi 0 ∩ U) :=
    (hc.isOpen_inter_preimage φ.open_source isOpen_Ioi).inter hU
  refine ⟨φ.restr _, restr_mem_maximalAtlas _ hφ hV, ?_, ?_, ?_⟩
  · rw [φ.restr_source' _ hV]
    exact ⟨hxφ, ⟨hxφ, by simp [hx0]⟩, hx⟩
  · rw [φ.restr_source' _ hV]
    exact fun y hy => hy.2.2
  · rw [φ.restr_source' _ hV]
    exact fun y hy => hy.2.1.2

end Manifold
