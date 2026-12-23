/-
Sheared structures on products with an extension of a manifold.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Shear
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedPath

/-!
# Sheared structures over an extension

A manifold `X` extends the manifold `M` with its charts.  The structures on the product of `X` with
a base that are extended from `M` on the fibres restrict to structures of this kind on the product
with `M`, and these extend to the product with `X`.

## Main definitions and results

* `Manifold.IsChartExtension.restrictPath`: the restriction of a path of structures.
* `SeidelSmith.IsSheared.restrict`, `SeidelSmith.IsSheared.extend`: sheared structures.
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.IsChartExtension

variable {d : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {j : M → X}

/-- The restriction of a path of structures to `M`. -/
def restrictPath (j : M → X) (A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M := fun s x => (A s (j x) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)

variable (hj : IsChartExtension (Fin d → ℂ) j) {A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

include hj

/-- The inclusion of `M` carries the restriction to the path. -/
theorem intertwinesPaths_restrictPath : SeidelSmith.IntertwinesPaths j (restrictPath j A) A := by
  intro s _ x v
  rw [hj.mfderiv_eq]
  rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The coefficients do not change. -/
theorem coefficients_restrictPath (x₀ : M) {q : ℝ × (Fin d → ℂ)}
    (hq : q.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    coefficients (restrictPath j A) x₀ q = coefficients A (j x₀) q := by
  have hq' : q.2 ∈ (chartAt (Fin d → ℂ) x₀).target := by simpa using hq
  set x := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm q.2 with hx
  have hxs : x ∈ (chartAt (Fin d → ℂ) x₀).source := (chartAt (Fin d → ℂ) x₀).map_target hq'
  have hs : (extChartAt 𝓘(ℝ, Fin d → ℂ) (j x₀)).symm =ᶠ[nhds q.2]
      j ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm := by
    filter_upwards [(chartAt (Fin d → ℂ) x₀).open_target.mem_nhds hq'] with z hz
    exact hj.chartAt_symm_apply x₀ hz
  have h1 : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (j x₀)) (j x) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) x := by
    refine (hj.mfderiv_comp (mdifferentiableAt_extChartAt ?_)).symm.trans
      (Filter.EventuallyEq.mfderiv_eq ?_)
    · rw [hj.source_eq]
      exact mem_image_of_mem j hxs
    · filter_upwards [(chartAt (Fin d → ℂ) x₀).open_source.mem_nhds hxs] with y hy
      exact hj.chartAt_apply x₀ y hy
  have h2 : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (j x₀)).symm q.2 =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm q.2 := by
    have h3 := (hj.hasMFDerivAt (I := 𝓘(ℝ, Fin d → ℂ)) x).comp q.2
      (mdifferentiableAt_atlas_symm (chart_mem_atlas _ x₀) hq').hasMFDerivAt
    exact (h3.congr_of_eventuallyEq hs).mfderiv
  have key (y : X) (hy : y = j x) :
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (j x₀)) y :
        (Fin d → ℂ) →L[ℝ] Fin d → ℂ).comp ((A q.1 y : (Fin d → ℂ) →L[ℝ] Fin d → ℂ).comp
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) (j x₀)).symm q.2)) =
      coefficients (restrictPath j A) x₀ q := by
    subst hy
    exact congrArg₂ (fun P Q : (Fin d → ℂ) →L[ℝ] Fin d → ℂ =>
      P.comp ((A q.1 (j x) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ).comp Q)) h1 h2
  exact (key _ hs.self_of_nhds).symm

/-- **The restriction consists of almost complex structures.** -/
theorem isAlmostComplexPath_restrictPath (hA : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) A) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (restrictPath j A) := by
  refine FloerAnalysis.isAlmostComplexPath_of_contDiffOn_coefficients
    (fun s hs x v => hA.1 s hs (j x) v) fun x₀ => ?_
  have h := (FloerAnalysis.isAlmostComplexPath_iff_contDiffOn_coefficients.1 hA).2 (j x₀)
  have ht : (extChartAt 𝓘(ℝ, Fin d → ℂ) (j x₀)).target =
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := by
    simpa using hj.target_eq x₀
  rw [ht] at h
  exact h.congr fun q hq => hj.coefficients_restrictPath x₀ hq.2

end Manifold.IsChartExtension

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

open Manifold.IsChartExtension (restrictPath)

/-- The product of the complex structures. -/
theorem shearedMap_complexStructurePath {d n : ℕ} {M B : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] (s : ℝ)
    (p : M × B) : shearedMap (complexStructurePath (d := d) M s p.1) 0 =
      (complexStructurePath (d := d + n) (M × B) s p :
        (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
  refine (shearedMap_joinEquiv _ _ a t).trans ?_
  rw [zero_apply, add_zero]
  exact joinEquiv_smul Complex.I (a, t)

variable {d n : ℕ} {M X B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {j : M → X} (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
  [Nonempty M] {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}

/-- **Structures on the product with the extension restrict** to structures on the product with the
manifold. -/
theorem IsSheared.restrict {O : Set (X × B)} {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (X × B)}
    (hA : IsSheared (fun b => hj.extendPath (J b)) O A) :
    IsSheared J (Prod.map j id ⁻¹' O) (restrictPath (Prod.map j id) A) where
  isAlmostComplexPath :=
    (isChartExtension_prodMap hj).isAlmostComplexPath_restrictPath hA.isAlmostComplexPath
  exists_shear s hs p := by
    obtain ⟨b, hb⟩ := hA.exists_shear s hs (Prod.map j id p)
    exact ⟨b, hb.trans (congrArg (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => shearedMap T b)
      (hj.extendPath_apply p.1))⟩
  eq_product s hs p hp := (hA.eq_product s hs _ hp).trans
    (congrArg (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => shearedMap T 0) (hj.extendPath_apply p.1))

/-- **Structures on the product with the manifold extend**, if they are multiplication by `i` off
a subset of the manifold that is closed in the extension. -/
theorem IsSheared.extend [Nonempty B] {O : Set (M × B)} {K : Set M}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} (hA : IsSheared J O A)
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hB : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) (complexStructurePath (d := n) B))
    (hK : IsClosed (j '' K)) (hO : ∀ p ∈ O, p.1 ∈ K)
    (hJ : ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, J b s x = complexStructurePath (d := d) M s x) :
    IsSheared (fun b => hj.extendPath (J b)) (Prod.map j id '' O)
      ((isChartExtension_prodMap (B := B) hj).extendPath A) := by
  set hj' := isChartExtension_prodMap (n := n) (B := B) hj
  have hv (s : ℝ) (x : M) (b : B) : (hj.extendPath (J b) s (j x) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) =
      J b s x := hj.extendPath_apply x
  have hout (s : ℝ) (q : X × B) (hq : q ∉ range (Prod.map j id)) :
      hj'.extendPath A s q = shearedMap (hj.extendPath (J q.2) s q.1) 0 := by
    have h1 : q.1 ∉ range j := fun ⟨x, hx⟩ => hq ⟨(x, q.2), Prod.ext hx rfl⟩
    exact (hj'.extendPath_of_notMem hq).trans ((shearedMap_complexStructurePath s q).symm.trans
      (congrArg (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => shearedMap T 0)
        (hj.extendPath_of_notMem h1).symm))
  refine ⟨hj'.isAlmostComplexPath_extendPath (K := K ×ˢ univ) ?_ ?_ hA.isAlmostComplexPath
    fun s hs p hp => ?_, fun s hs q => ?_, fun s hs q hq => ?_⟩
  · rw [prodMap_image_prod, image_id]
    exact hK.prod isClosed_univ
  · rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath hX hB
  · have h1 : p.1 ∉ K := fun h => hp ⟨h, mem_univ _⟩
    exact (hA.eq_product s hs p fun h => h1 (hO p h)).trans
      ((congrArg (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => shearedMap T 0)
        (hJ p.2 s hs p.1 h1)).trans (shearedMap_complexStructurePath s p))
  · by_cases hq : q ∈ range (Prod.map j (id : B → B))
    · obtain ⟨p, rfl⟩ := hq
      obtain ⟨b, hb⟩ := hA.exists_shear s hs p
      exact ⟨b, (hj'.extendPath_apply p).trans (hb.trans
        (congrArg (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => shearedMap T b) (hv s p.1 p.2).symm))⟩
    · exact ⟨0, hout s q hq⟩
  · by_cases hq' : q ∈ range (Prod.map j (id : B → B))
    · obtain ⟨p, rfl⟩ := hq'
      exact (hj'.extendPath_apply p).trans ((hA.eq_product s hs p fun h =>
        hq (mem_image_of_mem _ h)).trans (congrArg
          (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => shearedMap T 0) (hv s p.1 p.2).symm))
    · exact hout s q hq'

end SeidelSmith
