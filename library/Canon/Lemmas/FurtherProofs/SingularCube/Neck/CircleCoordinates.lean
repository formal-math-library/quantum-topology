/-
Coordinates near a circle in a three-manifold.
-/
import Canon.Lemmas.Manifold.BumpEmbedding
import Canon.Lemmas.Manifold.EmbeddedFactor
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Coordinates near a circle

The angle on a circle in a three-manifold extends to the manifold.  Together with an equation of the
circle it gives coordinates near the circle.

## Main results

* `FurtherProofs.SingularCube.exists_angle`
* `FurtherProofs.SingularCube.isLocalDiffeomorphAt_prodMk`
-/

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.SingularCube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- The angle on a circle in a manifold extends to the manifold. -/
theorem exists_angle {c : Circle → M} (hc : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c) :
    ∃ g : M → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧ ∀ a, g (c a) = a := by
  obtain ⟨N, j, U, hj, -, hcU, hinj, himm, -⟩ := exists_bumpMap_of_isCompact (I := 𝓡 3)
    (isCompact_range hc.contMDiff.continuous) fun _ _ => BoundarylessManifold.isInteriorPoint
  have he := hj.comp hc.contMDiff
  obtain ⟨g, hg, hgc⟩ := exists_contDiff_factor he (he.continuous.isClosedEmbedding fun a b h =>
    hc.isEmbedding.injective (hinj _ (hcU ⟨b, rfl⟩) _ h)) (fun a => by
      rw [mfderiv_comp a (hj.mdifferentiableAt (by simp))
        (hc.contMDiff.mdifferentiableAt (by simp))]
      exact (himm _ (hcU ⟨a, rfl⟩)).comp (hc.isImmersion.injective_mfderiv (by simp) a))
    (contMDiff_circle_coe (n := ∞))
  exact ⟨g ∘ j, hg.contMDiff.comp hj, hgc⟩

omit [T2Space M] in
/-- An angle and an equation of a circle are coordinates near it. -/
theorem isLocalDiffeomorphAt_prodMk {c : Circle → M} (hc : ContMDiff (𝓡 1) (𝓡 3) ∞ c)
    {f : M → ℂ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (hf0 : ∀ a, f (c a) = 0) {φ : M → Circle}
    {a : Circle} (hφ : ∀ᶠ y in 𝓝 (c a), ContMDiffAt (𝓡 3) (𝓡 1) ∞ φ y)
    (hφc : ∀ a, φ (c a) = a) (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (c a))) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (fun y => (φ y, f y)) (c a) := by
  have hφ' := hφ.self_of_nhds.mdifferentiableAt (by simp)
  have hf' := hf.mdifferentiableAt (x := c a) (by simp)
  have hc' := hc.mdifferentiableAt (x := a) (by simp)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (hφ.mono fun y hy => hy.prodMk hf.contMDiffAt) ?_
  rw [mfderiv_prodMk hφ' hf']
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1),
    A = mfderiv (𝓡 3) (𝓡 1) φ (c a) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ,
    B = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (c a) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3),
    C = mfderiv (𝓡 1) (𝓡 3) c a := ⟨_, rfl⟩
  have h1 : Surjective (A.comp C) := by
    have h := mfderiv_comp a hφ' hc'
    rw [show φ ∘ c = id from funext hφc, mfderiv_id] at h
    intro w
    rw [hA, hC]
    exact ⟨w, (DFunLike.congr_fun h w).symm⟩
  have h2 (w : EuclideanSpace ℝ (Fin 1)) : B (C w) = 0 := by
    have h := mfderiv_comp a hf' hc'
    rw [show f ∘ c = fun _ => 0 from funext hf0, mfderiv_const] at h
    rw [hB, hC]
    exact (DFunLike.congr_fun h w).symm
  have h3 : Surjective (A.prod B) := by
    rintro ⟨p, q⟩
    obtain ⟨v, hv⟩ : ∃ v, B v = q := hB ▸ hs q
    obtain ⟨w, hw⟩ := h1 (p - A v)
    refine ⟨C w + v, ?_⟩
    rw [map_add, ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply, h2, hv]
    exact Prod.ext (by simpa [eq_sub_iff_add_eq] using hw) (zero_add q)
  have h4 : Bijective (A.prod B : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Complex.finrank_real_complex])).2 h3, h3⟩
  rw [← hA, ← hB]
  exact h4

end FurtherProofs.SingularCube
