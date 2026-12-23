/-
Compact one-dimensional manifolds without boundary are finite disjoint unions of circles.
-/
import Canon.Lemmas.Topology.OpenArcFinite

/-!
# Compact curves without ends

A compact Hausdorff space in which every point lies on an open arc is a disjoint union of finitely
many circles.

## Main results

* `FurtherNotions.exists_homeomorph_fin_prod_circle`.
-/

open Set Topology

namespace FurtherNotions

/-- A compact Hausdorff space in which every point lies on an open arc is a disjoint union of
finitely many circles. -/
theorem exists_homeomorph_fin_prod_circle {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] (h : ∀ y : Y, ∃ φ : ℝ → Y, IsOpenEmbedding φ ∧ y ∈ range φ) :
    ∃ m : ℕ, Nonempty (Fin m × Circle ≃ₜ Y) := by
  choose φ hφ hyφ using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => range (φ y))
    (fun y => (hφ y).isOpen_range) fun y _ => mem_iUnion.2 ⟨y, hyφ y⟩
  obtain ⟨𝒞, hfin, hdis, hun, hC⟩ := OpenArc.exists_finite_pairwiseDisjoint_of_finite
    (t.finite_toSet.image φ) (forall_mem_image.2 fun y _ => hφ y)
  have hcov : ∀ y, ∃ C ∈ 𝒞, y ∈ C := fun y => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (mem_univ y))
    exact mem_sUnion.1 (hun ▸ mem_biUnion (mem_image_of_mem φ hx) hyx)
  -- an open arc is not compact
  have hcircle : ∀ C : 𝒞, ∃ γ : Circle → Y, IsEmbedding γ ∧ range γ = C := fun ⟨C, hCC⟩ => by
    refine (hC C hCC).2.resolve_left fun ⟨χ, hχ, hχr⟩ => ?_
    have hcl : Cᶜ = ⋃₀ (𝒞 \ {C}) := by
      ext y
      refine ⟨fun hy => ?_, fun ⟨C', hC', hy⟩ hy' =>
        disjoint_left.1 (hdis hC'.1 hCC hC'.2) hy hy'⟩
      obtain ⟨C', hC', hy'⟩ := hcov y
      exact ⟨C', ⟨hC', fun e => hy (e ▸ hy')⟩, hy'⟩
    have hCc : IsClosed C := by
      rw [← isOpen_compl_iff, hcl]
      exact isOpen_sUnion fun C' hC' => (hC C' hC'.1).1
    refine noncompact_univ ℝ (hχ.isEmbedding.isCompact_iff.2 ?_)
    rw [image_univ, hχr]
    exact hCc.isCompact
  choose γ hγ hγr using hcircle
  have := hfin.to_subtype
  obtain ⟨m, ⟨ι⟩⟩ := Finite.exists_equiv_fin 𝒞
  refine ⟨m, ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun a : Fin m × Circle => γ (ι.symm a.1) a.2) ⟨?_, fun y => ?_⟩)
    (continuous_prod_of_discrete_left.2 fun i => (hγ (ι.symm i)).continuous)⟩⟩
  · rintro ⟨i, u⟩ ⟨j, v⟩ h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hdis (ι.symm i).2 (ι.symm j).2
        fun e => hij (ι.symm.injective (Subtype.ext e)))
        ((hγr _).le ⟨u, rfl⟩) ((hγr _).le ⟨v, h.symm⟩)
    exact Prod.ext rfl ((hγ _).injective h)
  · obtain ⟨C, hCC, hy⟩ := hcov y
    obtain ⟨v, hv⟩ := (hγr ⟨C, hCC⟩).ge hy
    exact ⟨(ι ⟨C, hCC⟩, v), by simpa using hv⟩

end FurtherNotions
