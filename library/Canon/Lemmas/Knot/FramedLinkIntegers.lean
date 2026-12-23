/-
Integer-framed links and framed links with a normal field.
-/
import Canon.Lemmas.SharedLemmasB.FramedLinkClasses
import Canon.Lemmas.FurtherTheory.SphereLinkValue.Presenting

/-!
# Isotopy of integer-framed links

An integer-framed link of `ℝ³` records a framed link by the self-linking numbers of its components.
Isotopy of these records is isotopy of the framed links, seen as unions of annuli: there the
components have no order and no direction.
-/

open scoped Manifold
open Set

namespace Knot.IntFramedLink

/-- **Isotopy of framed links by integers.**  Let the framed links `K` and `K'` of `ℝ³`, given by
normal fields, have the links of `L` and `L'` and the framings of `L` and `L'` as self-linking
numbers.  Then `L` and `L'` are isotopic exactly if the unions of annuli swept out by `K` and `K'`
along their fields are. -/
theorem isotopicB_iff_skeinClass_eq {n : ℕ}
    {L L' : IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (hL : L.toLink = K.toLink)
    (hL' : L'.toLink = K'.toLink) (hK : ∀ i, (K.component i).IsSelfLinkingNumber (L.framing i))
    (hK' : ∀ i, (K'.component i).IsSelfLinkingNumber (L'.framing i)) :
    L.IsotopicB L' ↔ K.skeinClass = K'.skeinClass := by
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((FurtherTheory.eventually_linkingIntegral_eq hK).and
      (FurtherTheory.eventually_linkingIntegral_eq hK'))
  rw [SharedLemmasB.FramedLinks.skeinClass_eq_iff]
  refine exists_congr fun σ => exists_congr fun ε => ?_
  have e : ∀ x ∈ Ioc 0 δ, ∀ i, linkingIntegral
      ((SharedLemmasB.FramedLinks.reorient (K.reindex σ) ε).toFun i)
      ((SharedLemmasB.FramedLinks.reorient (K.reindex σ) ε).pushoff i x) =
        4 * Real.pi * L.framing (σ i) := fun x hx i =>
    (FurtherTheory.linkingIntegral_pushoff_reorient (K.reindex σ) ε i x).trans ((h hx).1 (σ i))
  rw [FramedLink.isotopic_iff_toLink_and_linkingIntegral_eq]
  refine and_congr (by rw [hL, hL']; rfl) ⟨fun hf => ⟨δ, hδ, fun x h0 h1 i => ?_⟩, ?_⟩
  · rw [e x ⟨h0, h1⟩, (h ⟨h0, h1⟩).2 i, hf i]
  · rintro ⟨δ', hδ', h'⟩ i
    have hx : min δ δ' ∈ Ioc 0 δ := ⟨lt_min hδ hδ', min_le_left _ _⟩
    have h1 := h' _ hx.1 (min_le_right _ _) i
    rw [e _ hx, (h hx).2 i] at h1
    exact_mod_cast (mul_left_cancel₀ (by positivity) h1).symm

end Knot.IntFramedLink
