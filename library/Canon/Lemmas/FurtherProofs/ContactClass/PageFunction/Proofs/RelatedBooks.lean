/-
Diagrams of two open books with a common free page are related.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.CommonPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.AdmissiblePage

/-!
# Diagrams of two open books with a common free page

Let two open books have a common piece of a page, and let two diagrams of the two books have one
free page in it.  Then the diagrams are related by every relation that follows the page.

## Main definitions

* `FurtherProofs.ContactClass.IsCommonPiece L π L' π' A`: the set `A` is a common piece of the
  pages of angle `π`.

## Main results

* `FurtherProofs.ContactClass.FollowsPage.of_isCommonPiece`: the diagrams are related.
-/

noncomputable section

open Set Function Filter ContactClass FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

section Piece

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n n' : ℕ}

/-- The closed set `A` is a *common piece* of the open pages of angle `π` of two open books with
bindings `L` and `L'` and angles `π` and `π'`: their positive sides agree near `A`, the piece has a
smooth edge, and the rest of either page is joined to the binding off `A`. -/
structure IsCommonPiece (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (L' : Knot.Link (𝓡 3) M n')
    (π' : M → ℂ) (A : Set M) : Prop where
  isClosed : IsClosed A
  subset_left : A ⊆ openPage L π
  subset_right : A ⊆ openPage L' π'
  sign_eq : ∀ᶠ x in 𝓝ˢ A, SignType.sign (π x).im = SignType.sign (π' x).im
  exists_edge : ∃ (U : Set M) (m : M → ℝ), IsOpen U ∧ A ⊆ U ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ m U ∧ (∀ x ∈ U ∩ openPage L π, x ∈ A ↔ 1 ≤ m x) ∧
    ∀ x ∈ A, m x = 1 → ∃ v : TangentSpace (𝓡 3) x,
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) m x v ≠ 0
  joined_left : ∀ x ∈ openPage L π \ A, ∃ S ⊆ ((⋃ i, range (L i)) ∪ {q | π q = -1}) \ A,
    IsPreconnected S ∧ x ∈ S ∧ (S ∩ ⋃ i, range (L i)).Nonempty
  joined_right : ∀ x ∈ openPage L' π' \ A, ∃ S ⊆ ((⋃ i, range (L' i)) ∪ {q | π' q = -1}) \ A,
    IsPreconnected S ∧ x ∈ S ∧ (S ∩ ⋃ i, range (L' i)).Nonempty

/-- The lower half of an open book in terms of its book function. -/
theorem IsSmoothTurn.compl_setOf_im_bookFunction_neg {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : IsSmoothTurn π T H) :
    {x | (bookFunction π T x).im < 0}ᶜ = {x | x ∈ ⋃ i, range (L i) ∨ 0 ≤ (π x).im} := by
  ext x
  rw [mem_compl_iff, mem_ofPred_eq, not_lt, mem_ofPred_eq]
  by_cases hx : x ∈ ⋃ i, range (L i)
  · simp [h.bookFunction_eq_zero_iff.2 hx, hx]
  · obtain ⟨h1, h2⟩ := h.bookFunction_eq hx
    rw [h1, Complex.im_ofReal_mul, mul_nonneg_iff_of_pos_left (norm_pos_iff.2 h2),
      or_iff_right hx]

end Piece

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*} [Nonempty κ] {Q : Set X.carrier}
  {G : κ → ℂ → X.carrier} {n n' : ℕ} {L : Knot.Link (𝓡 3) X.carrier n}
  {L' : Knot.Link (𝓡 3) X.carrier n'} {π π' : X.carrier → ℂ} {T : Knot.Tube L} {T' : Knot.Tube L'}

/-- **Diagrams of two open books with a common free page** are related by every relation that
follows the page. -/
theorem FollowsPage.of_isCommonPiece
    {R : FloerVertex X Flavour.hat s → FloerVertex X Flavour.hat s → Prop}
    (hR : FollowsPage Q G R) {v v' : FloerVertex X Flavour.hat s}
    (h : HasFreePage v.diagram Q G) (h' : HasFreePage v'.diagram Q G)
    (hπ : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hT : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hπ' : ∀ x ∉ ⋃ i, range (L' i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π' x ∧ ‖π' x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π' x ≠ 0)
    (hT' : ∀ i t (w : ℂ), w ≠ 0 → π' (T' i (t, w)) = w / (‖w‖ : ℂ))
    (hv : v.diagram.upperBody = {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (π q).im})
    (hv' : v'.diagram.upperBody = {q | q ∈ ⋃ i, range (L' i) ∨ 0 ≤ (π' q).im})
    {A : Set X.carrier} (hA : IsCommonPiece L π L' π' A) (hQ : closure Q ⊆ A) : R v v' := by
  obtain ⟨H, h1, h2, h3, h4⟩ := FarFloer.Contact.exists_pageTurn hπ hT
  have hH : IsSmoothTurn π T H := ⟨hπ, hT, h1, h2, h3, h4⟩
  obtain ⟨H', h1, h2, h3, h4⟩ := FarFloer.Contact.exists_pageTurn hπ' hT'
  have hH' : IsSmoothTurn π' T' H' := ⟨hπ', hT', h1, h2, h3, h4⟩
  obtain ⟨U, m, hU, hAU, hm, hmA, hm1⟩ := hA.exists_edge
  have hbase := subset_closure (v'.inclusion_basepoint ▸ h'.basepoint_mem)
  obtain ⟨ψ, V, V', hψ, hfix, hV, hV', hVV⟩ := hH.exists_bends hH' X.orientation hA.isClosed
    ⟨_, hQ hbase⟩ hA.subset_left hA.subset_right hA.sign_eq hU hAU hm hmA hm1 hA.joined_left
    hA.joined_right
  obtain ⟨d, hd, hiso, hs⟩ := exists_basedDiffeomorphism_of_family (s := s) hψ.1
    (fun x => by rw [hψ.2.1]; rfl) fun t => hfix t _ (hQ hbase)
  have hdQ : ∀ x ∈ closure Q, d.toDiffeomorph x = x := fun x hx => hd ▸ hfix 1 x (hQ hx)
  -- the isotopy is followed, and then the bends
  refine hR.trans (hR.of_hasFreePage h (n' := v'.push d hs) (h'.push hdQ) hQ
    (hv.trans hH.compl_setOf_im_bookFunction_neg.symm) ?_ hV hV' hVV)
    (hR.symm (hR.diffeomorphism hs hiso fun k =>
      hdQ _ (h'.mem_closure k (by norm_num [Contact.closedStrip]))))
  have h5 : (v'.push d hs).diagram.upperBody = ψ 1 '' v'.diagram.upperBody := hd ▸ rfl
  rw [h5, hv', ← hH'.compl_setOf_im_bookFunction_neg]
  exact image_compl_eq (ψ 1).bijective

end FurtherProofs.ContactClass
