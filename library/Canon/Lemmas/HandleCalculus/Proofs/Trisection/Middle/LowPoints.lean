/-
Critical points with second derivative positive on a space of dimension three.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior

/-!
# Low points of functions on four-manifolds

A critical point of a function on a four-manifold is low if the second derivative there is
positive on some space of dimension three: its index is then at most one.

## Main definitions and results

* `HandleCalculus.Trisect.IsLowPoint f p`.
* `HandleCalculus.Trisect.chartHessian_eq_morseForm`: the second derivative at the centre of a
  Morse chart.
* `HandleCalculus.Trisect.IsLowPoint.index_le_one`: the index of a low point.
-/

noncomputable section

open Set Filter Module Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {f : M → ℝ} {p : M} {j : ℕ}

/-- The second derivative of `f` at `p` is positive on a space of dimension three. -/
def IsLowPoint (f : M → ℝ) (p : M) : Prop :=
  ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E4, ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 4) f p (L v) (L v)

omit [IsManifold (𝓡 4) ∞ M] in
/-- Lowness only depends on the second derivative. -/
theorem IsLowPoint.congr (h : IsLowPoint f p) {g : M → ℝ}
    (hH : chartHessian (𝓡 4) g p = chartHessian (𝓡 4) f p) : IsLowPoint g p := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun v hv => by rw [hH]; exact hL v hv⟩

/-- At the centre of a Morse chart the second derivative is twice the diagonal form in linear
coordinates. -/
theorem chartHessian_eq_morseForm (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    {χ : OpenPartialHomeomorph M E4} (hχ : IsMorseChart f p j χ) :
    ∃ A : E4 ≃L[ℝ] E4, ∀ v, chartHessian (𝓡 4) f p v v = 2 * morseForm j (A v) := by
  obtain ⟨hχa, hχp, hχ0, -⟩ := id hχ
  have ht : (0 : E4) ∈ χ.target := hχ0 ▸ χ.map_source hχp
  have hs : χ.symm 0 = p := hχ0 ▸ χ.left_inv hχp
  have hld : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ χ.symm 0 :=
    ⟨⟨χ.symm.toPartialEquiv, χ.open_target, χ.open_source,
      contMDiffOn_symm_of_mem_maximalAtlas hχa, contMDiffOn_of_mem_maximalAtlas hχa⟩, ht,
      fun _ _ => rfl⟩
  have hf2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) 2 f p := (hf p).of_le (WithTop.coe_le_coe.2 le_top)
  have hfc : IsCriticalPoint (𝓡 4) f p := (hχ.isNondegenerateCriticalPoint hf2).2.2.1
  set D : E4 ≃L[ℝ] E4 := hld.mfderivToContinuousLinearEquiv (by simp)
  refine ⟨D.symm, fun v => ?_⟩
  have h := chartHessian_comp_isLocalDiffeomorphAt hld BoundarylessManifold.isInteriorPoint
    (hs.symm ▸ hf2) (hs.symm ▸ hfc) (D.symm v) (D.symm v)
  have hDv : differential (𝓡 4) (𝓡 4) χ.symm 0 (D.symm v) = v := D.apply_symm_apply v
  rw [hDv, hs] at h
  rw [← h]
  set w := D.symm v
  have e : chartHessian (𝓡 4) (f ∘ χ.symm) (0 : E4) w w =
      fderiv ℝ (fderiv ℝ (f ∘ χ.symm)) 0 w w := by
    simp [chartHessian, extChartAt, chartAt_self_eq]
  rw [e]
  have hev : f ∘ χ.symm =ᶠ[𝓝 (0 : E4)] fun w => f p + morseForm j w := by
    simpa using hχ.eventuallyEq
  rw [hev.fderiv.fderiv_eq, morseForm, Finset.mul_sum]
  have hu : w = ∑ l, w l • EuclideanSpace.single l (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w).symm
  conv_lhs => arg 2; rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  erw [fderiv_fderiv_morseForm j (f p) 0 w l]
  ring

/-- A low point has index at most one. -/
theorem IsLowPoint.index_le_one (h : IsLowPoint f p) (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f)
    {χ : OpenPartialHomeomorph M E4} (hχ : IsMorseChart f p j χ) (hj : j ≤ 4) : j ≤ 1 := by
  classical
  obtain ⟨L, hL⟩ := h
  obtain ⟨A, hA⟩ := chartHessian_eq_morseForm hf hχ
  set P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] E4 := (A : E4 →L[ℝ] E4).toLinearMap.comp L.toLinearMap
  have hpos : ∀ v, v ≠ 0 → 0 < morseForm j (P v) := fun v hv => by
    have h1 : 0 < chartHessian (𝓡 4) f p (L v) (L v) := hL v hv
    rw [hA] at h1
    have h2 : 0 < morseForm j (A (L v)) := by linarith
    exact h2
  have hinj : Function.Injective P := by
    refine (injective_iff_map_eq_zero P).2 fun v hv => by_contra fun hne => ?_
    have h1 := hpos v hne
    rw [hv] at h1
    simp [morseForm] at h1
  set N : Submodule ℝ E4 := coordSubspace {l : Fin 4 | (l : ℕ) < j}
  have hbot : N ⊓ LinearMap.range P = ⊥ := eq_bot_iff.2 fun w ⟨hwN, v, hv⟩ => by
    subst hv
    by_contra hw
    have hv0 : v ≠ 0 := fun e => hw (by simp [e])
    refine (hpos v hv0).not_ge (Finset.sum_nonpos fun l _ => ?_)
    rcases lt_or_ge (l : ℕ) j with hl | hl
    · simp [morseSign, hl, sq_nonneg]
    · simp [hwN l (by simp [hl])]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq N (LinearMap.range P)
  rw [hbot, finrank_bot, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
    finrank_coordSubspace, Fintype.card_subtype] at h1
  have h2 := Submodule.finrank_le (N ⊔ LinearMap.range P)
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : (Finset.univ.filter fun l : Fin 4 => l ∈ {l : Fin 4 | (l : ℕ) < j}).card = j := by
    interval_cases j <;> rfl
  omega

end HandleCalculus.Trisect

end
