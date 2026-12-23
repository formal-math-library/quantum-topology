/-
Motions inside charts as families of embeddings of open sets of a manifold.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Ambient
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.ChartPush

/-!
# Families of embeddings given in charts

A motion inside disjoint charts off a closed set of space, and a family of embeddings of the
domain of a chart into itself read through the chart, are families of embeddings of open sets of
the manifold, so that they carry ribbon graphs along loose moves.

## Main results

* `LatticeConjectures.Skein.IsEmbeddingFamily.mono`: restriction to a smaller open set.
* `LatticeConjectures.Skein.isEmbeddingFamily_chartPush`: the motion inside disjoint charts.
* `LatticeConjectures.Skein.IsSpaceChart.isEmbeddingFamily_conj`: a family read through a chart.
-/

open Set Function RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace LatticeConjectures.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- A family of embeddings of an open set restricts to every smaller open set. -/
theorem IsEmbeddingFamily.mono {U U' : Set M} {Φ : ℝ → M → M} (h : IsEmbeddingFamily o U Φ)
    (hU' : IsOpen U') (hsub : U' ⊆ U) : IsEmbeddingFamily o U' Φ :=
  ⟨hU', fun x hx => h.zero x (hsub hx), fun t ht x hx => h.contMDiffAt t ht x (hsub hx),
    fun t ht => (h.injOn t ht).mono hsub, fun t ht x hx => h.preservesAt t ht x (hsub hx)⟩

variable [CompleteSpace E]

/-- **A motion inside disjoint charts is a family of embeddings** of every open set off the images
of the closed set that it avoids. -/
theorem isEmbeddingFamily_chartPush [T2Space M] {ι : Type*} [Finite ι]
    {φ : ι → ℝ × ℝ × ℝ → M} {W Z K : Set (ℝ × ℝ × ℝ)} {g : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : IsChartFamily o φ W) (hg : IsPush W Z K g) {U : Set M} (hU : IsOpen U)
    (hsub : U ⊆ (⋃ i, φ i '' (W ∩ Z))ᶜ) :
    IsEmbeddingFamily o U fun t => chartPush φ W (g t) where
  isOpen := hU
  zero x _ := chartPush_zero hF hg x
  contMDiffAt _ ht _ hx := contMDiffAt_chartPush hF hg ht (hsub hx)
  injOn _ ht := (injOn_chartPush hF hg ht).mono hsub
  preservesAt _ ht _ hx := preservesAt_chartPush hF hg ht (hsub hx)

/-- **A family of embeddings read through a chart**, for a family that keeps the domain of the
chart. -/
theorem IsSpaceChart.isEmbeddingFamily_conj {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
    (hψ : IsSpaceChart o ψ N) {κ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : IsEmbeddingFamily (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) N κ)
    (hN : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (κ t) N N) :
    IsEmbeddingFamily o (ψ '' N) fun t => ψ ∘ κ t ∘ invFunOn ψ N where
  isOpen := hψ.inverse.1
  zero := by
    rintro _ ⟨p, hp, rfl⟩
    simp [hψ.injOn.leftInvOn_invFunOn hp, hκ.zero p hp]
  contMDiffAt := by
    rintro t ht _ ⟨p, hp, rfl⟩
    have hinv : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (invFunOn ψ N) (ψ p) :=
      hψ.inverse.2.contMDiffAt (hψ.inverse.1.mem_nhds (mem_image_of_mem ψ hp))
    have hκ' := hκ.contMDiffAt t ht p hp
    rw [← hψ.injOn.leftInvOn_invFunOn hp] at hκ'
    have hmem : κ t (invFunOn ψ N (ψ p)) ∈ N := by
      rw [hψ.injOn.leftInvOn_invFunOn hp]
      exact hN t ht hp
    exact (hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hmem)).comp (t, ψ p)
      (hκ'.comp (t, ψ p) (contMDiffAt_fst.prodMk (hinv.comp (t, ψ p) contMDiffAt_snd)))
  injOn t ht := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    simp only [comp_apply, hψ.injOn.leftInvOn_invFunOn hp,
      hψ.injOn.leftInvOn_invFunOn hq] at h
    rw [hκ.injOn t ht hp hq (hψ.injOn (hN t ht hp) (hN t ht hq) h)]
  preservesAt := by
    rintro t ht _ ⟨p, hp, rfl⟩
    have hinv : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (invFunOn ψ N) (ψ p) :=
      hψ.inverse.2.contMDiffAt (hψ.inverse.1.mem_nhds (mem_image_of_mem ψ hp))
    have hκt : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (κ t) p :=
      (hκ.contMDiffAt t ht p hp).comp p (contMDiffAt_const.prodMk contMDiffAt_id)
    have hψκ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (κ t (invFunOn ψ N (ψ p))) := by
      rw [hψ.injOn.leftInvOn_invFunOn hp]
      exact hψ.mdifferentiableAt (hN t ht hp)
    refine Manifold.Orientation.PreservesAt.of_comp_right (hψ.preservesAt p hp)
      (((hψ.preservesAt _ (hN t ht hp)).comp (hκ.preservesAt t ht p hp)
        (hψ.mdifferentiableAt (hN t ht hp)) (hκt.mdifferentiableAt (by simp))
        ).congr_of_eventuallyEq ?_) ?_ (hψ.mdifferentiableAt hp)
    · exact Filter.eventually_of_mem (hψ.isOpen.mem_nhds hp) fun z hz => by
        simp [hψ.injOn.leftInvOn_invFunOn hz]
    · refine hψκ.comp (ψ p) (MDifferentiableAt.comp (ψ p) ?_ (hinv.mdifferentiableAt (by simp)))
      rw [hψ.injOn.leftInvOn_invFunOn hp]
      exact hκt.mdifferentiableAt (by simp)

end LatticeConjectures.Skein
