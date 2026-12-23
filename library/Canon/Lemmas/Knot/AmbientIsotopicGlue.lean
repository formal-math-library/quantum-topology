/-
Ambient isotopies glued over open pieces of a space.
-/
import Canon.Knot.Ambient
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Gluing ambient isotopies

A space covered by disjoint open copies of other spaces is their disjoint sum, so ambient
isotopies in the summands make one ambient isotopy.

## Main results

* `Knot.ambientIsotopic_of_isOpenEmbedding`: subsets whose preimages in every open piece are
  ambient isotopic are ambient isotopic.
-/

open Set Topology

namespace Knot

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {N : ι → Type*}
  [∀ i, TopologicalSpace (N i)] {f : ∀ i, N i → M}

/-- **Gluing.**  If open embeddings `f i` with disjoint ranges cover `M` and the preimages of two
subsets under each of them are ambient isotopic, the subsets are ambient isotopic. -/
theorem ambientIsotopic_of_isOpenEmbedding (hf : ∀ i, IsOpenEmbedding (f i)) (π : M → ι)
    (hrange : ∀ i, range (f i) = π ⁻¹' {i}) {A B : Set M}
    (h : ∀ i, AmbientIsotopic (f i ⁻¹' A) (f i ⁻¹' B)) : AmbientIsotopic A B := by
  choose g hg hg0 hg1 using h
  let F : (Σ i, N i) → M := fun p => f p.1 p.2
  have hπ : ∀ i y, π (f i y) = i := fun i y => (hrange i).subset (mem_range_self y)
  have hcover : ∀ x, ∃ i y, f i y = x := fun x => ⟨π x, (hrange (π x)).symm.subset rfl⟩
  have hbij : Function.Bijective F := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨i, y⟩ ⟨j, z⟩ hyz
      obtain rfl : i = j := by rw [← hπ i y, ← hπ j z]; exact congrArg π hyz
      exact Sigma.ext rfl (heq_of_eq ((hf i).injective hyz))
    · obtain ⟨i, y, hy⟩ := hcover x
      exact ⟨⟨i, y⟩, hy⟩
  let e : (Σ i, N i) ≃ₜ M := (Equiv.ofBijective F hbij).toHomeomorphOfContinuousOpen
    (continuous_sigma fun i => (hf i).continuous) (isOpenMap_sigma.2 fun i => (hf i).isOpenMap)
  have he : ∀ i y, e.symm (f i y) = ⟨i, y⟩ := fun i y => e.symm_apply_apply ⟨i, y⟩
  let s : unitInterval → (Σ i, N i) ≃ₜ (Σ i, N i) := fun t =>
    { toEquiv := Equiv.sigmaCongrRight fun i => (g i t).toEquiv
      continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (g i t).continuous
      continuous_invFun :=
        continuous_sigma fun i => continuous_sigmaMk.comp (g i t).symm.continuous }
  let G : unitInterval → M ≃ₜ M := fun t => (e.symm.trans (s t)).trans e
  have hG : ∀ t i y, G t (f i y) = f i (g i t y) := fun t i y => by
    show e (s t (e.symm (f i y))) = _
    rw [he]
    rfl
  refine ⟨G, continuous_iff_continuousAt.2 ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩
    obtain ⟨i, y, rfl⟩ := hcover x
    have hc : ContinuousAt
        ((fun p : unitInterval × M => G p.1 p.2) ∘ Prod.map id (f i)) (t, y) := by
      rw [show (fun p : unitInterval × M => G p.1 p.2) ∘ Prod.map id (f i) =
        fun p => f i (g i p.1 p.2) from funext fun p => hG _ _ _]
      exact ((hf _).continuous.comp (hg _)).continuousAt
    exact (IsOpenEmbedding.id.prodMap (hf i)).continuousAt_iff.1 hc
  · ext x
    obtain ⟨i, y, rfl⟩ := hcover x
    rw [hG, hg0]
    rfl
  · ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, y, rfl⟩ := hcover a
      rw [hG]
      exact (hg1 _).subset (mem_image_of_mem _ ha)
    · intro hx
      obtain ⟨i, z, rfl⟩ := hcover x
      obtain ⟨y, hy, rfl⟩ := (hg1 i).symm.subset (show z ∈ f i ⁻¹' B from hx)
      exact ⟨f i y, hy, hG _ _ _⟩

end Knot
