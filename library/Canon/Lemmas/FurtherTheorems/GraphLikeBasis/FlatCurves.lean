/-
The curves of flat bands in a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatFramings
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnique

/-!
# The curves of flat bands

* `FurtherTheorems.GraphLikeBasis.IsFlatFraming.isCompact`: the curves of flat bands are compact.
-/

open BordismB Set WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] {S E : ExtendedSurface} {P : BandedPoints S}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {ι : Type*} {s : Finset ι}
  {Z : ι → Set F} {l : ι → ℝ} {C : Set F} {T K : Set H.toBordismB.carrier}

/-- The curves of a flat tangle form compact sets. -/
theorem IsFlatFraming.isCompact (hκ : Continuous κ) (h : IsFlatFraming P H κ s Z l C T K)
    (hl : ∀ q ∈ s, 0 < l q) (hi : InjOn l s) : IsCompact C ∧ ∀ q ∈ s, IsCompact (Z q) := by
  have key : ∀ (X : Set F) (r : ℝ), (∀ x, x ∈ X ↔ (x, r) ∈ κ '' K) → IsCompact X := fun X r hX => by
    have h1 := (((isCompact_of_isRelFramingOf h.framing.isRelFramingOf).image hκ).inter_right
      (isClosed_singleton.preimage continuous_snd : IsClosed (Prod.snd ⁻¹' {r}))).image continuous_fst
    convert h1
    ext x
    rw [hX]
    refine ⟨fun hx => ⟨(x, r), ⟨hx, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨⟨x, _⟩, ⟨hx, rfl⟩, rfl⟩
    exact hx
  refine ⟨key C 0 fun x => ?_, fun q hq => key _ (l q) fun x => ?_⟩ <;> rw [h.curves]
  · refine ⟨fun hx => Or.inl ⟨hx, rfl⟩, fun hx => hx.elim And.left fun hx => ?_⟩
    obtain ⟨q, hq, -, h0⟩ := mem_iUnion₂.1 hx
    exact absurd h0 (hl q hq).ne
  · refine ⟨fun hx => Or.inr (mem_iUnion₂.2 ⟨q, hq, hx, rfl⟩), fun hx => hx.elim (fun hx => ?_)
      fun hx => ?_⟩
    · exact absurd hx.2 (hl q hq).ne'
    · obtain ⟨q', hq', hx, h0⟩ := mem_iUnion₂.1 hx
      exact hi hq hq' h0 ▸ hx

end FurtherTheorems.GraphLikeBasis
