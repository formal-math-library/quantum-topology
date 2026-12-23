import Canon.Kirby.Dotted
import Canon.Other.Proofs.Lemmas.Manifold.HalfLine

/-!
# Local diffeomorphisms up to the boundary, through a collar

A map of a subset of a vector space into a manifold with boundary is a local diffeomorphism up to
the boundary as soon as a collar turns it into a local diffeomorphism to the product with the line
whose last coordinate is not negative on the subset.

## Main results

* `Published2.Links.RokhlinTrace.isLocalDiffeomorphWithinAt_collar`
-/

noncomputable section

open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Published2.Links.RokhlinTrace

open Canon.Manifold

/-- The differential of the inclusion of the half line in itself is bijective. -/
theorem exists_hasMFDerivWithinAt_halfLineMk {t : ℝ} (ht : 0 ≤ t) :
    ∃ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1),
      HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) t A ∧ Bijective A := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1),
      HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 1) halfLineMk (Ici 0) t A :=
    ⟨_, ((contMDiffOn_halfLineMk (n := ∞) t ht).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt⟩
  obtain ⟨B, hB⟩ : ∃ B : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ,
      HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord (halfLineMk t) B :=
    ⟨_, ((contMDiff_halfLineCoord (n := ∞)).mdifferentiable (by simp) _).hasMFDerivAt⟩
  have h : B.comp A = ContinuousLinearMap.id ℝ ℝ :=
    (uniqueDiffOn_Ici 0 t ht).uniqueMDiffWithinAt.eq (hB.comp_hasMFDerivWithinAt t hA)
      ((hasMFDerivWithinAt_id (I := 𝓘(ℝ)) (Ici 0) t).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu => max_eq_left hu) (max_eq_left ht))
  have hi : Injective A := LeftInverse.injective fun v => DFunLike.congr_fun h v
  exact ⟨A, hA, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp)).1 hi⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]

/-- A map is a local diffeomorphism up to the boundary if it is a local diffeomorphism of a vector
space after a smooth map with bijective differential. -/
theorem isLocalDiffeomorphWithinAt_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {k : Y → W} {F : X → Y} {G : X → W} {S : Set X} {x : X} (hx : x ∈ S)
    (hk : IsLocalDiffeomorphAt 𝓘(ℝ, Y) I ∞ k (F x)) (hF : ContDiffAt ℝ ∞ F x)
    (hb : Bijective (fderiv ℝ F x)) (hG : ∀ᶠ y in 𝓝[S] x, G y = k (F y)) :
    Kirby.IsLocalDiffeomorphWithinAt I G S x := by
  have hGx := hG.self_of_nhdsWithin hx
  have hGe : G =ᶠ[𝓝[S] x] k ∘ F := hG
  have h1 : Bijective (mfderiv 𝓘(ℝ, Y) I k (F x)) :=
    (hk.mfderivToContinuousLinearEquiv (by simp)).bijective
  exact ⟨(hk.contMDiffAt.comp_contMDiffWithinAt x
    hF.contMDiffAt.contMDiffWithinAt).congr_of_eventuallyEq hGe hGx, _,
    ((hk.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt x
      (hF.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
        ).congr_of_eventuallyEq hGe hGx, h1.comp hb⟩

/-- Let `k` be a local diffeomorphism of the product of a manifold with the half line, and `(F, h)`
a smooth map with bijective differential into the product with the line. If `h` is not negative on a
set, then `k ∘ (F, h)` is a local diffeomorphism up to the boundary on this set. -/
theorem isLocalDiffeomorphWithinAt_collar {k : N × EuclideanHalfSpace 1 → W} {F : X → N}
    {h : X → ℝ} {G : X → W} {S : Set X} {x : X} (hx : x ∈ S)
    (hk : IsLocalDiffeomorphAt (J.prod (𝓡∂ 1)) I ∞ k (F x, halfLineMk (h x)))
    (hF : ContMDiffAt 𝓘(ℝ, X) J ∞ F x) (hh : ContDiffAt ℝ ∞ h x)
    (hb : Bijective fun v : X => ((mfderiv 𝓘(ℝ, X) J F x v : E), fderiv ℝ h x v))
    (hG : ∀ᶠ y in 𝓝[S] x, 0 ≤ h y ∧ G y = k (F y, halfLineMk (h y))) :
    Kirby.IsLocalDiffeomorphWithinAt I G S x := by
  have hGx := hG.self_of_nhdsWithin hx
  have hS : h ⁻¹' Ici 0 ∈ 𝓝[S] x := hG.mono fun y hy => hy.1
  obtain ⟨A, hA, hAb⟩ := exists_hasMFDerivWithinAt_halfLineMk hGx.1
  have hGe : G =ᶠ[𝓝[S] x] k ∘ fun y => (F y, halfLineMk (h y)) := hG.mono fun y hy => hy.2
  constructor
  · refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ hGe hGx.2
    refine hk.contMDiffAt.comp_contMDiffWithinAt x (hF.contMDiffWithinAt.prodMk ?_)
    exact ((contMDiffOn_halfLineMk _ hGx.1).comp' x
      hh.contMDiffAt.contMDiffWithinAt).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hS)
  · have h1 : HasMFDerivWithinAt 𝓘(ℝ, X) (𝓡∂ 1) (halfLineMk ∘ h) S x (A.comp (fderiv ℝ h x)) := by
      refine HasMFDerivWithinAt.mono_of_mem_nhdsWithin (s := S ∩ h ⁻¹' Ici 0) ?_
        (inter_mem self_mem_nhdsWithin hS)
      exact hA.comp x (hh.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
        inter_subset_right
    have h2 := hk.mdifferentiableAt (by simp)
    refine ⟨_, (h2.hasMFDerivAt.comp_hasMFDerivWithinAt x
      ((hF.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt.prodMk
        h1)).congr_of_eventuallyEq hGe hGx.2, ?_⟩
    have h3 : Bijective (mfderiv (J.prod (𝓡∂ 1)) I k (F x, halfLineMk (h x))) :=
      (hk.mfderivToContinuousLinearEquiv (by simp)).bijective
    have h4 : Bijective (Prod.map (id : E → E) A) := bijective_id.prodMap hAb
    exact h3.comp (h4.comp hb)

end Published2.Links.RokhlinTrace
