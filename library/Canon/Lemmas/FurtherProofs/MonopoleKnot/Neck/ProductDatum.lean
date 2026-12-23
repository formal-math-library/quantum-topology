/-
Data for the monopole groups of the product of a surface with the circle.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.ChernValue
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Degree
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Exact
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.SurfaceFrame
import Canon.Lemmas.Surface.TypeCompact

/-!
# The product of a surface with the circle

The product of a surface of genus `g` with the circle has a metric with a parallel unit field.  For
a constant exact perturbation there are no critical points in spin-c structures whose first Chern
class takes a value greater than `2g - 2` on the surface, and one class for the value `2g - 2`.

## Main results

* `FurtherProofs.MonopoleKnot.IsParallelUnit.exists_not_isCriticalPoint`: above the top degree.
* `FurtherProofs.MonopoleKnot.exists_exactPerturbation_of_product`: in top degree.
-/

open scoped Manifold ContDiff Real
open Set Quaternion Manifold Manifold.FrameHodge MeasureTheory SeibergWitten MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open PropertyP (IsCircleMap)

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {N : Y → ℍ[ℝ]}

/-- The perturbation along a parallel field is constant and exact. -/
theorem IsParallelUnit.exists_productPerturbation_eq (hN : IsParallelUnit he N) :
    ∃ ξ : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ ∧
      productPerturbation he N (chernFlux he (fieldOf e N) N / (frameVolume e).real univ) =
        exactPerturbation he ξ := by
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hv : (frameVolume e).real univ ≠ 0 :=
    (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)).ne'
  obtain ⟨ξ, hξ, h⟩ := hN.exists_frameCurl_eq
    (c := chernFlux he (fieldOf e N) N / (frameVolume e).real univ) (by
      rw [integral_add (integrable_const _) (integrable_frameVolume he
        ((contMDiff_quarterScalar he).continuous.const_mul 2)), integral_const_mul, integral_const,
        smul_eq_mul, mul_div_cancel₀ _ hv, hN.chernFlux_fieldOf])
  exact ⟨ξ, hξ, funext fun x => Prod.ext (funext fun y => funext fun k => (h y k).symm) rfl⟩

/-- **Above the top degree** some exact perturbation has no critical points. -/
theorem IsParallelUnit.exists_not_isCriticalPoint (hN : IsParallelUnit he N)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu : ∀ x, u x ≠ 0)
    (hκ : 0 ≤ chernFlux he (fieldOf e N) N)
    (hflux : chernFlux he (fieldOf e N) N < |chernFlux he u N|) :
    ∃ ξ : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ ∧
      ∀ p, ¬ IsCriticalPoint he u (exactPerturbation he ξ) p := by
  wlog h0 : 0 ≤ chernFlux he u N generalizing N
  · have h1 : chernFlux he (fieldOf e (-N)) (-N) = chernFlux he (fieldOf e N) N := by
      linarith [hN.chernFlux_fieldOf, hN.neg.chernFlux_fieldOf]
    exact this hN.neg (by rwa [h1]) (by rwa [h1, chernFlux_neg, abs_neg])
      (by rw [chernFlux_neg]; linarith)
  rw [abs_of_nonneg h0] at hflux
  obtain ⟨ξ, hξ, h⟩ := hN.exists_productPerturbation_eq
  refine ⟨ξ, hξ, fun p => ?_⟩
  rw [← h]
  refine hN.not_isCriticalPoint hu (contMDiff_direction he u hus hu) (div_nonneg hκ
    measureReal_nonneg) ?_
  linarith [hN.chernFlux_fieldOf]

end

variable {S Y : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {k : ℤ} {η : Y → ℂ}
  {g : ℕ} (hS : Surface.IsOfType S g 0 0) {f : S × ℝ → Y} (hη : IsCircleMap η)
  (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f) (hper : ∀ p t, f (p, t + 1) = f (p, t))
  (hbij : BijOn f (univ ×ˢ Ico 0 1) univ)
  (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * π * t * .I))

include hS hη hf hper hbij hηf

/-- **The product in top degree**: for one exact perturbation the critical points of all spin-c
structures with the value `2g - 2` on the surface are irreducible and non-degenerate, and there
is one class of them, in one structure. -/
theorem exists_exactPerturbation_of_product (hg : 2 ≤ g) :
    ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (ξ : Y → Fin 3 → ℝ)
      (v : (x : Y) → TangentSpace (𝓡 3) x)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ ∧
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) Y)) ∧
      HasChernValue o (Manifold.VectorFieldClass.mk v hv) η (2 * g - 2) ∧
      (∀ θ : Y → ℂ, IsCircleMap θ → (∀ p t, θ (f (p, t)) = θ (f (p, 0))) →
        HasChernValue o (Manifold.VectorFieldClass.mk v hv) θ 0) ∧
      Nonempty (CriticalClass he v (exactPerturbation he ξ)) ∧
      ∀ (u : (x : Y) → TangentSpace (𝓡 3) x)
        (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)) →
        HasChernValue o (Manifold.VectorFieldClass.mk u hu) η (2 * g - 2) →
        Subsingleton (CriticalClass he u (exactPerturbation he ξ)) ∧
        ∀ p, IsCriticalPoint he u (exactPerturbation he ξ) p → p.radius ≠ 0 ∧
          IsNondegenerate he u (exactPerturbation he ξ) p ∧
          Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv := by
  have := hS.connectedSpace
  have : ConnectedSpace Y := Function.Surjective.connectedSpace
    (fun y => (hbij.surjOn (mem_univ y)).imp fun _ h => h.2) hf.contMDiff.continuous
  obtain ⟨e, he, N, ho, hN, hNη, hdeg, hdeg0⟩ := exists_parallel_frame o hS hη hf hper hbij hηf
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have h2 : chernFlux he (fieldOf e N) N = 2 * π * (2 * g - 2) := by
    rw [chernFlux_eq ho hη.contMDiff hNη hN.contMDiff_fieldOf hN.fieldOf_ne_zero, hdeg]
    ring
  have hc : 0 < chernFlux he (fieldOf e N) N / (frameVolume e).real univ := by
    have h3 : (2 : ℝ) ≤ g := by exact_mod_cast hg
    have h4 : (0 : ℝ) < 2 * g - 2 := by linarith
    rw [h2]
    exact div_pos (by positivity)
      (ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _))
  obtain ⟨ξ, hξ, h⟩ := hN.exists_productPerturbation_eq
  refine ⟨e, he, ξ, fieldOf e N, hN.isRelativeVectorField_fieldOf, ho, hξ, hN.contMDiff_fieldOf,
    ⟨e, he, fieldOf e N, _, ho, rfl, hN.contMDiff_fieldOf, hη.contMDiff, hη.norm_eq_one, ?_⟩,
    fun θ hθ hθf => ⟨e, he, fieldOf e N, _, ho, rfl, hN.contMDiff_fieldOf, hθ.contMDiff,
      hθ.norm_eq_one, by rw [hdeg0 θ hθ hθf, mul_zero, Int.cast_zero]⟩,
    h ▸ hN.nonempty_criticalClass (contMDiff_direction he _ hN.contMDiff_fieldOf hN.fieldOf_ne_zero)
      hc hN.imQ_direction, fun u hu hus hk => ?_⟩
  · rw [hdeg]
    push_cast
    ring
  · have hdir := contMDiff_direction he u hus hu.2.1
    have h3 : chernFlux he u N = chernFlux he (fieldOf e N) N := by
      have h4 := hasChernValue_eq_degree hk he ho hu rfl hus
      push_cast at h4
      rw [h2, h4, chernFlux_eq ho hη.contMDiff hNη hus hu.2.1]
      ring
    have hflux := hN.chernFlux_fieldOf.ge
    rw [← h3] at hflux
    rw [← h]
    refine ⟨hN.subsingleton_criticalClass hu.2.1 hdir hc hflux, fun p hp => ?_⟩
    obtain ⟨h5, h6⟩ := hN.isNondegenerate hu.2.1 hdir hc hflux hp
    exact ⟨h5, h6, Quotient.sound (hN.homologous_fieldOf hus hu.2.1 hc hflux hp)⟩

end FurtherProofs.MonopoleKnot
