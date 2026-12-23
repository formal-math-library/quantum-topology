/-
Lemmas only: the Euler bound of a sheet covered by pieces and bands.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.CoverBound
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Proofs.Loop
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.Stereographic

/-!
# The Euler bound of a sheet of pieces and bands

A sheet of a link exterior, seen in space, is covered by contractible pieces that meet in
contractible bands.  If each piece reaches the edge and each component links another, every part
closed under the bands carries a map to the circle without a real lift, so the bands less the
pieces bound the negative Euler characteristic of the sheet.

## Main results

* `FloerLinks.GrigsbyNi.eulerBound_sheet_of_pieces`
-/

noncomputable section

open Set Metric Function Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

/-- **The sheet of pieces and bands.** -/
theorem eulerBound_sheet_of_pieces {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (T : Tube L.toSphere) {P : Piece SphereThree} {φ : SphereThree → ℂ}
    (hP : Detection.IsLinkExterior L.toSphere T.circleTube P φ)
    (hlink : ∀ i, ∃ j, j ≠ i ∧ L.toSphere.sphereLinkingNumber j i ≠ 0)
    {X : Set (EuclideanSpace ℝ (Fin 3))} (hsheet : sheet P.height φ = stereoInv '' X)
    {K I : Type} [Fintype K] [Fintype I] (O : K → Set (EuclideanSpace ℝ (Fin 3)))
    (M : I → Set (EuclideanSpace ℝ (Fin 3))) (u v : I → K)
    (hOX : ∀ s, ∃ W, IsOpen W ∧ O s = X ∩ W)
    (hcov : ∀ x ∈ X, ∃ s, x ∈ O s) (hOc : ∀ s, ContractibleSpace (O s))
    (hMX : ∀ e, ∃ W, IsOpen W ∧ M e = X ∩ W) (hdisj : Pairwise fun e e' => Disjoint (M e) (M e'))
    (hMc : ∀ e, ContractibleSpace (M e)) (huv : ∀ e, u e ≠ v e)
    (hsub : ∀ e, M e ⊆ O (u e) ∩ O (v e))
    (hmeet : ∀ i j x, i ≠ j → x ∈ O i → x ∈ O j →
      ∃ e, x ∈ M e ∧ (u e = i ∧ v e = j ∨ u e = j ∧ v e = i))
    (hedge : ∀ s, ∃ x ∈ O s, P.height (stereoInv x) = 0) :
    EulerBound (sheet P.height φ) (Fintype.card I - Fintype.card K) ∧
      Fintype.card K ≤ Fintype.card I := by
  have hcpt : IsCompact (sheet P.height φ) :=
    ((isClosed_le continuous_const P.isCompactSide.contMDiff.continuous).inter
      (isClosed_eq hP.isSheet.contMDiff.continuous continuous_const)).isCompact
  have hXc : IsCompact X := isEmbedding_stereoInv.isCompact_iff.2 (hsheet ▸ hcpt)
  -- every part closed under the bands carries an angle without lift
  have hloop : ∀ G : Set K, G.Nonempty → (∀ e, u e ∈ G ↔ v e ∈ G) →
      ∃ f : C(↥(⋃ s ∈ G, O s), Circle),
        ¬∃ θ : C(↥(⋃ s ∈ G, O s), ℝ), ∀ x, Circle.exp (θ x) = f x := by
    intro G hG hcl
    set U := ⋃ s ∈ G, O s
    choose W hW hOW using hOX
    have hopen : U = X ∩ ⋃ s ∈ G, W s := by
      simp only [U, hOW, inter_iUnion₂]
    have hclosed : U = X ∩ (⋃ s ∈ Gᶜ, W s)ᶜ := by
      ext x
      simp only [U, mem_iUnion₂, mem_inter_iff, mem_compl_iff, not_exists]
      refine ⟨fun ⟨s, hs, hx⟩ => ⟨((hOW s).subset hx).1, fun r hr hxr => ?_⟩, fun ⟨hx, hn⟩ => ?_⟩
      · have hsr : s ≠ r := fun h => hr (h ▸ hs)
        obtain ⟨e, -, he⟩ := hmeet s r x hsr hx ((hOW r).superset ⟨((hOW s).subset hx).1, hxr⟩)
        rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact hr (h₂ ▸ (hcl e).1 (h₁ ▸ hs))
        · exact hr (h₁ ▸ (hcl e).2 (h₂ ▸ hs))
      · obtain ⟨s, hs⟩ := hcov x hx
        exact ⟨s, by_contra fun h => hn s h ((hOW s).subset hs).2, hs⟩
    have hUc : IsCompact U := hclosed ▸ hXc.inter_right
      (isOpen_biUnion fun s _ => hW s).isClosed_compl
    obtain ⟨s, hs⟩ := hG
    obtain ⟨x, hx, h0⟩ := hedge s
    obtain ⟨f, hf⟩ := exists_no_lift_of_sheet T hP hlink (Z := stereoInv '' U)
      (hsheet ▸ image_mono (hopen ▸ inter_subset_left))
      (hUc.image isEmbedding_stereoInv.continuous).isClosed
      ⟨stereoInv '' ⋃ s ∈ G, W s, isOpenEmbedding_stereoInv.isOpenMap _
        (isOpen_biUnion fun s _ => hW s),
        by rw [hsheet, ← image_inter stereoInv_injective, ← hopen]⟩
      (x := stereoInv x) ⟨x, mem_biUnion hs hx, rfl⟩ h0
    let e := isEmbedding_stereoInv.homeomorphImage U
    refine ⟨f.comp (e : C(U, stereoInv '' U)), fun ⟨θ, hθ⟩ =>
      hf ⟨θ.comp (e.symm : C(stereoInv '' U, U)), fun y => ?_⟩⟩
    simpa using hθ (e.symm y)
  obtain ⟨hb, hcard⟩ :=
    eulerBound_of_pieces X O M u v hOX hcov hOc hMX hdisj hMc huv hsub hmeet hloop
  refine ⟨fun Z hZ ⟨W, hW, hZW⟩ => ?_, hcard⟩
  -- carry the bound into the sphere
  have hpre : X ∩ stereoInv ⁻¹' Z = X ∩ stereoInv ⁻¹' W := by
    ext y
    simp only [hZW, hsheet, mem_inter_iff, mem_preimage]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mem_image_of_mem _ h.1, h.2⟩⟩
  obtain ⟨χ, hχ, hle⟩ := hb (X ∩ stereoInv ⁻¹' W)
    (hpre ▸ hXc.isClosed.inter (hZ.preimage isEmbedding_stereoInv.continuous))
    ⟨_, hW.preimage isEmbedding_stereoInv.continuous, rfl⟩
  refine ⟨χ, ?_, hle⟩
  have himg : stereoInv '' (X ∩ stereoInv ⁻¹' W) = Z := by
    rw [image_inter_preimage, ← hsheet, ← hZW]
  exact hχ.of_homeomorph
    ((isEmbedding_stereoInv.homeomorphImage _).trans (Homeomorph.setCongr himg))

end FloerLinks.GrigsbyNi

end
