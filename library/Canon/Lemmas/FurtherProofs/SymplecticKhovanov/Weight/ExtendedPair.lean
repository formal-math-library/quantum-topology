/-
Two submanifolds of a manifold in an extension of it.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Isotropic
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OpenExtension

/-!
# Pairs of submanifolds in an extension

A manifold `X` extends the manifold `M` with its charts.  Two submanifolds of `M` are submanifolds
of `X`, with the same tangent spaces.  What is needed of them for the theory of holomorphic discs in
`M` also holds in `X`.

## Main results

* `Manifold.IsChartExtension.tangentVectors_image`: the tangent vectors do not change.
* `Manifold.IsChartExtension.isStraightPair_image`: transverse submanifolds stay transverse.
* `Manifold.IsChartExtension.isTamedPath_image`: paths of structures that are multiplication by `i`
  off `M` stay tamed.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.IsChartExtension

variable {d : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} (hj : IsChartExtension (Fin d → ℂ) j)
  {T L V : Set M}

include hj

/-- The tangent vectors of a subset of `M` do not change. -/
theorem tangentVectors_image (T : Set M) (x : M) :
    tangentVectors (d := d) (j '' T) (j x) = tangentVectors (d := d) T x := by
  have : Nonempty M := ⟨x⟩
  have hinv : ∀ y, (hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm (j y) = y := fun y =>
    hj.isOpenEmbedding.toOpenPartialHomeomorph_left_inv j
  ext v
  constructor
  · rintro ⟨c, hc, hcT, hcx, rfl⟩
    have hr : ∀ τ, c τ ∈ range j := fun τ => image_subset_range j T (hcT ⟨τ, rfl⟩)
    let c' : ℝ → M := fun τ => (hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm (c τ)
    have hjc : ∀ τ, j (c' τ) = c τ := fun τ => by
      obtain ⟨y, hy⟩ := hr τ
      change j ((hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm (c τ)) = c τ
      rw [← hy, hinv]
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ c' := fun τ =>
      ((hj.contMDiffOn_symm ∞).contMDiffAt (hj.isOpenEmbedding.isOpen_range.mem_nhds (hr τ))).comp τ
        (hc τ)
    have hx : c' 0 = x := hj.isOpenEmbedding.injective ((hjc 0).trans hcx)
    refine ⟨c', hs, ?_, hx, ?_⟩
    · rintro _ ⟨τ, rfl⟩
      obtain ⟨y, hy, hyc⟩ := hcT ⟨τ, rfl⟩
      rwa [← hj.isOpenEmbedding.injective (hyc.trans (hjc τ).symm)]
    · have h1 := _root_.mfderiv_comp (g := j) (f := c') (0 : ℝ)
        ((hj.contMDiff (I := 𝓘(ℝ, Fin d → ℂ)) ∞).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))
      rw [hj.mfderiv_eq, show j ∘ c' = c from funext hjc] at h1
      exact congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) h1.symm
  · intro hv
    have h1 := mfderiv_mem_tangentVectors (S := j '' T) (hj.contMDiff ∞)
      (fun z hz => mem_image_of_mem j hz) hv
    rwa [hj.mfderiv_eq] at h1

/-- The charts of `M` are charts of `X`. -/
theorem exists_chart [Nonempty M] {c : OpenPartialHomeomorph M (Fin d → ℂ)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) M) :
    ∃ c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X,
      c'.source = j '' c.source ∧ ∀ x, c' (j x) = c x := by
  have hinv : ∀ y, (hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm (j y) = y := fun y =>
    hj.isOpenEmbedding.toOpenPartialHomeomorph_left_inv j
  refine ⟨(hj.isOpenEmbedding.toOpenPartialHomeomorph j).symm ≫ₕ c,
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, ?_, fun x => congrArg c (hinv x)⟩
  · exact (contMDiffOn_of_mem_maximalAtlas hc).comp ((hj.contMDiffOn_symm ∞).mono fun q hq => by
      simpa using hq.1) fun q hq => hq.2
  · exact (hj.contMDiff ∞).comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hc).mono fun z hz => hz.1)
  · ext q
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    constructor
    · rintro ⟨hq, hqc⟩
      obtain ⟨x, rfl⟩ : q ∈ range j := by simpa using hq
      exact ⟨x, by rwa [mem_preimage, hinv] at hqc, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simp, by rwa [mem_preimage, hinv]⟩

theorem isFlattened_image (hT : GLUB.IsFlattened (d := d) T) :
    GLUB.IsFlattened (d := d) (j '' T) := by
  rintro _ ⟨x, hx, rfl⟩
  have : Nonempty M := ⟨x⟩
  obtain ⟨c, hc, hxc, hcT⟩ := hT x hx
  obtain ⟨c', hc', hs, hcc⟩ := hj.exists_chart hc
  refine ⟨c', hc', hs ▸ mem_image_of_mem j hxc, fun q hq => ?_⟩
  rw [hs] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  rw [hcc, hj.isOpenEmbedding.injective.mem_set_image, hcT z hz]

/-- **Transverse submanifolds stay transverse.** -/
theorem isStraightPair_image (h : IsStraightPair (d := d) L V) :
    IsStraightPair (d := d) (j '' L) (j '' V) where
  flattened_fst := hj.isFlattened_image h.flattened_fst
  flattened_snd := hj.isFlattened_image h.flattened_snd
  exists_chart := by
    rw [← image_inter hj.isOpenEmbedding.injective]
    rintro _ ⟨x, hx, rfl⟩
    have : Nonempty M := ⟨x⟩
    obtain ⟨c, hc, hxc, hc0, hcT⟩ := h.exists_chart x hx
    obtain ⟨c', hc', hs, hcc⟩ := hj.exists_chart hc
    refine ⟨c', hc', hs ▸ mem_image_of_mem j hxc, (hcc x).trans hc0, fun q hq => ?_⟩
    rw [hs] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [hcc, hj.isOpenEmbedding.injective.mem_set_image, hj.isOpenEmbedding.injective.mem_set_image]
    exact hcT z hz

/-- **Paths of structures that are multiplication by `i` off `M` stay tamed.** -/
theorem isTamedPath_image {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hK : IsTamedPath L V K) (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, J s (j x) = K s x)
    (hJi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∉ range j, J s q = complexStructurePath (d := d) X s q) :
    IsTamedPath (j '' L) (j '' V) J := by
  refine ⟨hJ, fun q => ?_⟩
  by_cases hq : q ∈ range j
  · obtain ⟨x, rfl⟩ := hq
    obtain ⟨β, hβ, h1, h2, h3⟩ := hK.2 x
    refine ⟨β, hβ, fun s hs v hv => ?_, fun hx => ?_, fun hx => ?_⟩
    · exact (h1 s hs v hv).trans_eq (congrArg (fun A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => β v (A v))
        (hJK s hs x).symm)
    · rw [hj.tangentVectors_image]
      exact h2 (hj.isOpenEmbedding.injective.mem_set_image.1 hx)
    · rw [hj.tangentVectors_image]
      exact h3 (hj.isOpenEmbedding.injective.mem_set_image.1 hx)
  · have h1 := isTamingForm_standardForm d
    refine ⟨_, h1, fun s hs v hv => ?_, fun h => absurd (image_subset_range j L h) hq,
      fun h => absurd (image_subset_range j V h) hq⟩
    exact (h1.pos v hv).trans_eq (congrArg (fun A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ =>
      standardForm d v (A v)) (hJi s hs q hq).symm)

end Manifold.IsChartExtension
