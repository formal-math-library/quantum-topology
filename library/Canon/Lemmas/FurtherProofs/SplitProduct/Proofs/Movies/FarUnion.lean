/-
Unions of cobordisms with far still links.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames
import Canon.Lemmas.Knot.Beside.Support
import Canon.Lemmas.Lasagna.GlTwo.Split.Surfaces

/-!
# Cobordisms beside far still links

A cobordism has, beside every link far enough to the left, a union with the cylinder over that
link; two such unions have the same frames, and unions of isotopic cobordisms are isotopic.

## Main results

* `FurtherProofs.SplitProduct.exists_levels_bound`: a plane left of a cobordism.
* `FurtherProofs.SplitProduct.sameFrames_of_isUnionOf`: unions of the same parts have the same
  frames.
* `FurtherProofs.SplitProduct.exists_isotopicB_of_far`: **unions follow isotopies.**
-/

open Set Filter Knot Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SplitProduct

variable {L L' K K' U U' V V' : SpaceLink}

/-- A compact set of space lies right of some plane. -/
theorem exists_lt_fst {A : Set R3} (hA : IsCompact A) : ∃ c : ℝ, ∀ x ∈ A, c < x 0 := by
  obtain ⟨c, hc⟩ := (hA.image (f := fun x : R3 => x 0) (by fun_prop)).bddBelow
  exact ⟨c - 1, fun x hx => lt_of_lt_of_le (by linarith) (hc (mem_image_of_mem _ hx))⟩

/-- The levels of a cobordism lie right of some plane. -/
theorem exists_levels_bound (S : LinkCobordism L.2 L'.2) :
    ∃ c : ℝ, ∀ p ∈ S.carrier, c < p.1 0 := by
  obtain ⟨A, hA, hSA⟩ := S.exists_isCompact_levels
  obtain ⟨c, hc⟩ := exists_lt_fst hA
  exact ⟨c, fun p hp => hc _ (hSA p hp)⟩

/-- The cylinder over a link left of a plane lies left of it. -/
theorem cylinder_lt {c : ℝ} (hL : ∀ x ∈ L.2.carrier, x 0 < c) :
    ∀ p ∈ (LinkCobordism.cylinder L.2).carrier, p.1 0 < c :=
  fun p hp => hL p.1 hp

/-- **Unions of parts with the same frames have the same frames.** -/
theorem sameFrames_of_isUnionOf {S : LinkCobordism L.2 L'.2} {S' : LinkCobordism K.2 K'.2}
    {M M' : SpaceLink} {R : LinkCobordism M.2 M'.2} {T : LinkCobordism U.2 U'.2}
    {T' : LinkCobordism V.2 V'.2} (h : IsUnionOf T S S') (h' : IsUnionOf T' S R)
    (hR : S'.SameFrames R) : T.SameFrames T' := by
  have hcar : T.carrier = T'.carrier := by rw [h.1, h'.1, hR.carrier_eq]
  intro p u v
  by_cases hp : p ∈ T.surface
  swap
  · exact iff_of_false (fun hu => hp hu.1) fun hu => hp ⟨hcar ▸ hu.1.1, hu.1.2⟩
  obtain ⟨O, ξ, hξ, hξ', q, hq, rfl⟩ : ∃ O ξ, IsPositiveChart T.carrier T.coframe O ξ ∧
      IsPositiveChart T'.carrier T'.coframe O ξ ∧ p ∈ ξ '' O := by
    rcases h.1 ▸ hp.1 with hpS | hpR
    · obtain ⟨O, ξ, hξ, hpξ⟩ := S.exists_chart' p hpS
      exact ⟨O, ξ, h.2.1 O ξ hξ, h'.2.1 O ξ hξ, hpξ⟩
    · obtain ⟨O, ξ, hξ, hpξ⟩ := S'.exists_chart' p hpR
      exact ⟨O, ξ, h.2.2 O ξ hξ, h'.2.2 O ξ (hR.isPositiveChart hξ), hpξ⟩
  rw [T.isPositiveFrame_toSlab_iff hξ hq hp,
    T'.isPositiveFrame_toSlab_iff hξ' hq ⟨hcar ▸ hp.1, hp.2⟩]

/-- A positive piece stays one under a map that is equal to it on its domain. -/
theorem isPositiveChart_congr {S : Set (R3 × ℝ)}
    {c : R3 × ℝ → ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ)} {O : Set (ℝ × ℝ)}
    {φ φ' : ℝ × ℝ → R3 × ℝ} (h : IsPositiveChart S c O φ) (he : EqOn φ' φ O) :
    IsPositiveChart S c O φ' := by
  refine ⟨h.isOpen, h.contDiffOn.congr fun q hq => he hq, h.injOn.congr he.symm,
    fun V hV ho => ?_, fun q hq => ?_⟩
  · rw [(he.mono hV).image_eq]
    exact h.exists_isOpen_image hV ho
  · have hev : φ' =ᶠ[𝓝 q] φ := eventually_of_mem (h.isOpen.mem_nhds hq) fun x hx => he hx
    rw [hev.fderiv_eq, he hq]
    exact h.wedge_pos hq

/-- **Unions follow isotopies**, once the still link is far to the left. -/
theorem exists_isotopicB_of_far {R R' : LinkCobordism K.2 K'.2} (h : R.IsotopicB R') :
    ∃ b : ℝ, ∀ {L U U' : SpaceLink} (T T' : LinkCobordism U.2 U'.2),
      (∀ x ∈ L.2.carrier, x 0 < b) →
      IsUnionOf T (LinkCobordism.cylinder L.2) R → IsUnionOf T' (LinkCobordism.cylinder L.2) R' →
      T.IsotopicB T' := by
  obtain ⟨ψ, hψ, h0, hfix, himg, hch⟩ := h
  obtain ⟨A, hA, hRA⟩ := R.exists_isCompact_levels
  obtain ⟨ψ', hψ', h0', hfix', ⟨B, hB, hout⟩, heq⟩ := exists_family_eq_on_prod ψ hψ h0 hfix hA
  obtain ⟨b, hb⟩ := exists_lt_fst hB
  refine ⟨b, fun {L U U'} T T' hL hT hT' => ?_⟩
  have hstill : ∀ p ∈ (LinkCobordism.cylinder L.2).carrier, ψ' 1 p = p := fun p hp =>
    hout 1 p fun hpB => lt_asymm (hb _ hpB) (hL _ hp)
  have himg' : ψ' 1 '' T.carrier = T'.carrier := by
    rw [hT.1, hT'.1, image_union, image_congr hstill, image_id',
      image_congr (fun p hp => heq p (hRA p hp)), himg]
  -- through every point goes a positive piece of the one union carried to one of the other
  have hcov : ∀ p ∈ T.carrier, ∃ O ξ, IsPositiveChart T.carrier T.coframe O ξ ∧
      IsPositiveChart T'.carrier T'.coframe O (ψ' 1 ∘ ξ) ∧ p ∈ ξ '' O := by
    intro p hp
    rcases hT.1 ▸ hp with hpL | hpR
    · obtain ⟨O, ξ, hξ, hpξ⟩ := (LinkCobordism.cylinder L.2).exists_chart' p hpL
      exact ⟨O, ξ, hT.2.1 O ξ hξ,
        isPositiveChart_congr (hT'.2.1 O ξ hξ) fun q hq => hstill _ (hξ.mapsTo hq), hpξ⟩
    · obtain ⟨O, ξ, hξ, hpξ⟩ := R.exists_chart' p hpR
      exact ⟨O, ξ, hT.2.2 O ξ hξ,
        isPositiveChart_congr (hT'.2.2 O _ (hch O ξ hξ)) fun q hq => heq _ (hRA _ (hξ.mapsTo hq)), hpξ⟩
  refine ⟨ψ', hψ', h0', hfix', himg', fun D φ hφ => himg' ▸
    hφ.comp_homeomorph (ψ' 1).toHomeomorph (ψ' 1).contMDiff.contDiff fun q hq => ?_⟩
  obtain ⟨O, ξ, hξ, hξ', r, hr, hrq⟩ := hcov _ (hφ.mapsTo hq)
  obtain ⟨a, b', c, d, hdet, h1, h2⟩ := hφ.exists_fderiv_eq hξ hq hr hrq.symm
  have hpos := hξ'.wedge_pos hr
  rw [fderiv_comp r ((ψ' 1).contMDiff.contDiff.differentiable (by simp) _)
    (hξ.differentiableAt hr), Function.comp_apply, hrq] at hpos
  show 0 < wedge (T'.coframe (ψ' 1 (φ q))) (fderiv ℝ (ψ' 1) (φ q) _)
    (fderiv ℝ (ψ' 1) (φ q) _)
  rw [h1, h2]
  simp only [wedge, ContinuousLinearMap.comp_apply, map_add, map_smul, smul_eq_mul] at hpos ⊢
  nlinarith [mul_pos hdet hpos]

end FurtherProofs.SplitProduct

end
