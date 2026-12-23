/-
Generic parameters, where the exceptional ones lie in countably many small sets near each point.
-/
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Compactness.Lindelof

/-!
# Generic parameters

Let `f` assign to each solution its parameter. If near every solution of a set `C` the parameters of
`C` lie in countably many sets whose closures have no interior, then for generic parameters there is
no solution in `C`.

## Main results

* `FarFloer.Taubes.exists_isGδ_of_nhds_iUnion`
-/

open Set Topology

namespace FarFloer.Taubes

/-- If each point of `C` has a neighbourhood whose part in `C` is mapped into countably many sets
whose closures have no interior, then a dense `G_δ` does not meet the image of `C`. -/
theorem exists_isGδ_of_nhds_iUnion {S P : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    [TopologicalSpace P] [BaireSpace P] {f : S → P} {C : Set S}
    (h : ∀ a ∈ C, ∃ N ∈ 𝓝 a, ∃ D : ℕ → Set P,
      (∀ i, interior (closure (D i)) = ∅) ∧ f '' (N ∩ C) ⊆ ⋃ i, D i) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ a ∈ C, f a ∉ G := by
  choose! N hN D hint hsub using h
  obtain ⟨t, htC, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := N) fun x hx => mem_nhdsWithin_of_mem_nhds (hN x hx)
  have := htc.to_subtype
  have ho (p : t × ℕ) : IsOpen (closure (D p.1 p.2))ᶜ := isClosed_closure.isOpen_compl
  refine ⟨⋂ p : t × ℕ, (closure (D p.1 p.2))ᶜ, .iInter_of_isOpen ho, dense_iInter_of_isOpen ho
    fun p => interior_eq_empty_iff_dense_compl.1 (hint p.1 (htC p.1.2) p.2), fun a ha haG => ?_⟩
  obtain ⟨x, hx, hax⟩ := mem_iUnion₂.1 (hcov ha)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hsub x (htC hx) (mem_image_of_mem f ⟨hax, ha⟩))
  exact mem_iInter.1 haG (⟨x, hx⟩, i) (subset_closure hi)

end FarFloer.Taubes
