/-
Punctured surfaces of one type.
-/
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Surface.Punctured

/-!
# Punctured surfaces of one type

Closed surfaces of one genus are homeomorphic, and the homeomorphisms of a connected surface move
any finite family of points to any other one of the same size.  So two punctured surfaces with the
same genus and the same number of punctures look the same, in their closed surfaces too.

## Main results

* `FurtherNotions.LocallyPlanar.exists_homeomorph_comp`.
-/

open Set Surface Topology

namespace FurtherNotions.LocallyPlanar

variable {S S' Sbar Sbar' : Type*} [TopologicalSpace S] [TopologicalSpace S']
  [TopologicalSpace Sbar] [TopologicalSpace Sbar'] {ι : S → Sbar} {ι' : S' → Sbar'} {g n : ℕ}

/-- **Punctured surfaces of one type are homeomorphic**, by a homeomorphism that extends over the
punctures. -/
theorem exists_homeomorph_comp (h : IsPuncturedSurface ι g n) (h' : IsPuncturedSurface ι' g n) :
    ∃ (H : Sbar ≃ₜ Sbar') (e : S ≃ₜ S'), ∀ x, H (ι x) = ι' (e x) := by
  obtain ⟨H₀⟩ := nonempty_homeomorph_of_isOfType h.1 h'.1
  have := h.2.2.1.to_subtype
  have := h'.2.2.1.to_subtype
  have := h'.1.connectedSpace
  have := h'.1.t2Space
  let p : ↥(range ι')ᶜ ≃ ↥(range ι)ᶜ := (Finite.equivFinOfCardEq h'.2.2.2).trans
    (Finite.equivFinOfCardEq h.2.2.2).symm
  obtain ⟨φ, hφ⟩ := exists_homeomorph_map_family h'.1.isPlanarAt_of_closed ↥(range ι')ᶜ
    (fun q => H₀ (p q)) Subtype.val (H₀.injective.comp (Subtype.val_injective.comp p.injective))
    Subtype.val_injective
  let H := H₀.trans φ
  have hH : H '' (range ι)ᶜ = (range ι')ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := hφ (p.symm ⟨x, hx⟩)
      rw [p.apply_symm_apply] at this
      exact this ▸ Subtype.prop _
    · exact fun hy => ⟨p ⟨y, hy⟩, Subtype.prop _, hφ ⟨y, hy⟩⟩
  rw [image_compl_eq H.bijective, compl_inj_iff] at hH
  let e := (h.2.1.isEmbedding.toHomeomorph.trans (H.image _)).trans
    ((Homeomorph.setCongr hH).trans h'.2.1.isEmbedding.toHomeomorph.symm)
  exact ⟨H, e, fun x => congrArg Subtype.val
    (h'.2.1.isEmbedding.toHomeomorph.apply_symm_apply ⟨H (ι x), _⟩).symm⟩

end FurtherNotions.LocallyPlanar
