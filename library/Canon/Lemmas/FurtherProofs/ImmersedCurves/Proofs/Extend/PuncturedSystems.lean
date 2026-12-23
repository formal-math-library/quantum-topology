/-
Complete systems of a surface without its basepoint.
-/
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.Acyclic

/-!
# Systems on the surface without the basepoint

Circles of a based diagram with one basepoint that avoid it, and off which every component of
the surface holds it, are a complete system of the surface without it.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.PuncturedSystems`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.exists_isCompleteSystem`: the system.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace FarFloer.Based
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Extend

variable {D : BasedDiagram}

/-- A circle of the surface that avoids the basepoints is one of the surface without them. -/
theorem isSmoothEmbedding_punctured {c : Circle → punctured D}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Subtype.val ∘ c)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real (punctured D)
  obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := fun u => by
    obtain ⟨hcont, hd⟩ := (contMDiffAt_iff).1 (h₁ u)
    exact contMDiffAt_iff.2 ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 hcont, hd⟩
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hs, h₂.of_comp, fun u v w e => h₃ u ?_⟩
  rw [mfderiv_comp u ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (hs.mdifferentiableAt (by simp))]
  erw [Manifold.mfderiv_opens_subtype_val]
  exact e

/-- **The system of circles off the basepoint.** -/
theorem exists_isCompleteSystem (hk : D.k = 1) {n : ℕ} {c : Fin n → Circle → D.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hw : ∀ l, D.w l ∉ ⋃ i, range (c i))
    (hcomp : ∀ p ∉ ⋃ i, range (c i), ∀ l, D.w l ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p) :
    ∃ γ : Fin n → Circle → punctured D,
      (∀ i, Subtype.val ∘ γ i = c i) ∧ Sutured.Slides.IsCompleteSystem γ := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  obtain ⟨l⟩ : Nonempty (Fin D.k) := ⟨⟨0, by omega⟩⟩
  let γ : Fin n → Circle → punctured D := fun i u =>
    ⟨c i u, fun ⟨l', hl'⟩ => hw l' (mem_iUnion.2 ⟨i, u, hl'.symm⟩)⟩
  refine ⟨γ, fun i => rfl, fun i => isSmoothEmbedding_punctured (hc i),
    fun i j hij => disjoint_left.2 fun x ⟨u, hu⟩ ⟨v, hv⟩ => disjoint_left.1 (hd hij)
      ⟨u, congrArg Subtype.val hu⟩ ⟨v, congrArg Subtype.val hv⟩, fun p hp hcompact => ?_⟩
  set C := connectedComponentIn (⋃ i, range (c i))ᶜ (p : D.Surface)
  have hK : IsClosed (⋃ i, range (c i)) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hc i).isEmbedding.continuous).isClosed
  have hp' : (p : D.Surface) ∉ ⋃ i, range (c i) := fun h => hp (by
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, u, Subtype.ext hu⟩)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hCo : IsOpen C := hK.isOpen_compl.connectedComponentIn
  have hpre : IsPreconnected (C \ range D.w) :=
    Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank hCo
      isPreconnected_connectedComponentIn (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (finite_range D.w)
  have hsub : C \ range D.w ⊆
      Subtype.val '' closure (connectedComponentIn (⋃ i, range (γ i))ᶜ p) := by
    intro x hx
    refine ⟨⟨x, hx.2⟩, subset_closure ?_, rfl⟩
    refine ((Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_).subset_connectedComponentIn
      (s := (Subtype.val ⁻¹' (C \ range D.w) : Set (punctured D))) (F := (⋃ i, range (γ i))ᶜ)
      ⟨mem_connectedComponentIn hp', p.2⟩ (fun z hz hzu => connectedComponentIn_subset _ _ hz.1 ?_)
      (show (⟨x, hx.2⟩ : punctured D) ∈ Subtype.val ⁻¹' (C \ range D.w) from hx)
    · convert! hpre
      exact ext fun z => ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hz => ⟨⟨z, hz.2⟩, hz, rfl⟩⟩
    · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hzu
      exact mem_iUnion.2 ⟨i, u, congrArg Subtype.val hu⟩
  have hcl : IsClosed (Subtype.val '' closure (connectedComponentIn (⋃ i, range (γ i))ᶜ p)) :=
    (hcompact.image continuous_subtype_val).isClosed
  have hwC : D.w l ∈ closure (C \ range D.w) := by
    have := (FloerAnalysis.Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ)
      (finite_range D.w)).open_subset_closure_inter hCo (hcomp _ hp' l)
    rwa [← Set.sdiff_eq] at this
  obtain ⟨q, -, hq⟩ := hcl.closure_subset ((closure_mono hsub) hwC)
  exact q.2 ⟨l, hq.symm⟩

end FloerTheory.BorderedUniqueness.Extend

end FurtherProofs.ImmersedCurves
