/-
Paths of almost complex structures on an extension of a manifold.
-/
import Canon.Lemmas.FloerAnalysis.Stab.PushPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductStructure
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OpenExtension

/-!
# Structures on an extension

A manifold `X` extends the manifold `M` with its charts.  A path of almost complex structures on
`M` that is multiplication by `i` off a subset which is closed in `X` is continued to `X` by
multiplication by `i`.

## Main definitions and results

* `Manifold.IsChartExtension.extendPath`: the continued path.
* `Manifold.IsChartExtension.isAlmostComplexPath_extendPath`: it consists of almost complex
  structures.
* `Manifold.IsChartExtension.tendsto_extendPath`: it depends continuously on the path.
* `SeidelSmith.isChartExtension_prodMap`: products of extensions with a manifold.
-/

open Set Filter HeegaardFloer FloerAnalysis.Stab
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.IsChartExtension

variable {d : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {j : M → X}
  (hj : IsChartExtension (Fin d → ℂ) j) [Nonempty M]

/-- The path of structures on `X` that is `J` on `M` and multiplication by `i` elsewhere. -/
def extendPath (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X :=
  pushPath (hj.isOpenEmbedding.toOpenPartialHomeomorph j) (complexStructurePath X) J

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {s : ℝ}

theorem extendPath_of_notMem {q : X} (hq : q ∉ range j) :
    hj.extendPath J s q = complexStructurePath X s q :=
  pushPath_of_notMem (by simpa using hq)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

theorem mdifferentiable : (hj.isOpenEmbedding.toOpenPartialHomeomorph j).MDifferentiable
    𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
  ⟨((hj.contMDiff ∞).mdifferentiable (by simp)).mdifferentiableOn,
    ((hj.contMDiffOn_symm ∞).mdifferentiableOn (by simp)).mono (by simp)⟩

/-- On `M` the continued path is `J`. -/
theorem extendPath_apply (x : M) : hj.extendPath J s (j x) = J s x := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := mfderiv_apply_pushPath (c := complexStructurePath X) (J := J) hj.mdifferentiable s
    (x := x) (by simp) v
  have h1 : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (hj.isOpenEmbedding.toOpenPartialHomeomorph j) x = ContinuousLinearMap.id ℝ (Fin d → ℂ) :=
    hj.mfderiv_eq x
  rw [h1] at h
  exact h.symm

/-- The inclusion of `M` carries `J` to the continued path. -/
theorem intertwinesPaths_extendPath (x : M) (v : Fin d → ℂ) :
    hj.extendPath J s (j x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) j x v) =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) j x (J s x v) := by
  rw [hj.extendPath_apply, hj.mfderiv_eq]
  rfl

variable {K : Set M} (hK : IsClosed (j '' K))

/-- Where `J` is multiplication by `i`, so is the continued path. -/
theorem extendPath_eq (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, J s x = complexStructurePath M s x)
    (hs : s ∈ Icc (0 : ℝ) 1) {q : X} (hq : q ∉ j '' K) :
    hj.extendPath J s q = complexStructurePath X s q := by
  by_cases hx : q ∈ range j
  · obtain ⟨x, rfl⟩ := hx
    rw [hj.extendPath_apply]
    exact hJ s hs x fun h => hq (mem_image_of_mem j h)
  · exact hj.extendPath_of_notMem hx

include hK

/-- **The continued path is a path of almost complex structures.** -/
theorem isAlmostComplexPath_extendPath
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath X))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, J s x = complexStructurePath M s x) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (hj.extendPath J) :=
  isAlmostComplexPath_pushPath (by simpa using (hj.contMDiff ∞).contMDiffOn)
    (by simpa using hj.contMDiffOn_symm ∞) hX hK.isOpen_compl
    (fun q => or_iff_not_imp_left.2 fun hq h => hq (by simpa using image_subset_range j K h)) hJ
    fun s hs q hq => hj.extendPath_eq hJK hs hq

/-- **The continued path depends continuously on the path.** -/
theorem tendsto_extendPath {ι : Type*} {l : Filter ι} {F : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    (hF : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (F i))
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hFK : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, F i s x = complexStructurePath M s x)
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, J s x = complexStructurePath M s x)
    (hlim : Tendsto F l (𝓝 J)) :
    Tendsto (fun i => hj.extendPath (F i)) l (𝓝 (hj.extendPath J)) :=
  tendsto_pushPath (by simpa using (hj.contMDiff ∞).contMDiffOn)
    (by simpa using hj.contMDiffOn_symm ∞) hK.isOpen_compl
    (fun q => or_iff_not_imp_left.2 fun hq h => hq (by simpa using image_subset_range j K h)) hF hJ
    (hFK.mono fun i hi s hs q hq => hj.extendPath_eq hi hs hq)
    (fun s hs q hq => hj.extendPath_eq hJK hs hq) hlim

end Manifold.IsChartExtension

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M X B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [TopologicalSpace B]
  [ChartedSpace (Fin n → ℂ) B]

/-- The product of an extension with a manifold is an extension. -/
theorem isChartExtension_prodMap {j : M → X} (hj : Manifold.IsChartExtension (Fin d → ℂ) j) :
    Manifold.IsChartExtension (Fin (d + n) → ℂ) (Prod.map j (id : B → B)) where
  isOpenEmbedding := hj.isOpenEmbedding.prodMap .id
  source_eq p := by
    change (chartAt (Fin d → ℂ) (j p.1)).source ×ˢ (chartAt (Fin n → ℂ) p.2).source =
      Prod.map j id '' ((chartAt (Fin d → ℂ) p.1).source ×ˢ (chartAt (Fin n → ℂ) p.2).source)
    rw [prodMap_image_prod, image_id, hj.source_eq]
  chartAt_apply p q hq := congrArg (joinEquiv d n) (Prod.ext (hj.chartAt_apply p.1 q.1 hq.1) rfl)

end SeidelSmith
