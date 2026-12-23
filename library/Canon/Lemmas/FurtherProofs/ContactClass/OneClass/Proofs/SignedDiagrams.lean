/-
All contact diagrams of one contact structure have the same classes over the integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.CommonBook
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.SignedBooks
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.StripClasses

/-!
# The contact diagrams of one structure

The open books of two contact diagrams of one structure have strips with the classes of the
diagrams.  Both reach the dual loops of a third book, so the distinguished generators have the same
classes over the integers.

## Main result

* `FurtherProofs.ContactClass.keepsClasses_of_isContactDiagram`: all contact diagrams of one
  structure have the same classes.
-/

open Set FarFloer.Contact FloerAnalysis FloerAnalysis.Contact HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}

/-- Open books with strips have vertices at almost every height whose distinguished generator
belongs to the structure of the fields on which the contact form is positive. -/
theorem IsStripBook.ae_exists_mem_spinGenerators {n d : ℕ} {L : Knot.Link (𝓡 3) M n}
    {T : Knot.Tube L} {π : M → ℂ} {δ : ℝ} {E : Fin d → ℝ × ℝ → M} (hE : IsStripBook o T π δ E)
    (hB : IsSupportingOpenBook o α L π) (hw : w ∈ openPage L π)
    (hwE : ∀ i, w ∉ E i '' (Icc 0 1 ×ˢ Icc (-1) 1)) {u : ∀ q : M, TangentSpace (𝓡 3) q}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) (hαu : ∀ q, 0 < α q fun _ => u q)
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ∀ᵐ c : ℝ, |c| < 1 / 4 → ∃ (v : FloerVertex (reversedBased o w) Flavour.hat s)
      (H : ℝ → M ≃ₜ M) (x : v.diagram.Generator), IsPageTurn L π H ∧
        IsBookGenerator T π δ E H c v.diagram x ∧
          x ∈ v.diagram.spinGenerators (Manifold.VectorFieldClass.mk u hu) := by
  obtain ⟨H, hHs, hadd, hH, hT⟩ := exists_pageTurn hE.isOpenBook.1 hE.apply_tube
  filter_upwards [hE.ae_exists_vertex hadd hH hT ⟨hw, fun h => by
    obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
    exact hwE i ⟨p, ⟨hp.1, Icc_subset_Icc (by norm_num) (by norm_num) hp.2⟩, he⟩⟩] with c hc hc4
  obtain ⟨v, x, h⟩ := hc hc4 s
  obtain ⟨e, p, hD, hp, hpE⟩ := id h
  exact ⟨v, _, x, hH, h, mem_spinGenerators_of_isBookDiagram hB hE.preservesOrientation
    hE.apply_tube hHs hadd hH hT hD hp hpE hu hαu⟩

/-- **All contact diagrams of one structure** have the same classes over the integers. -/
theorem keepsClasses_of_isContactDiagram (hα : IsContactForm o α)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {v v' : FloerVertex (reversedBased o w) Flavour.hat s}
    {x : v.diagram.Generator} {x' : v'.diagram.Generator}
    (hx : IsContactDiagram o α v.diagram x) (hx' : IsContactDiagram o α v'.diagram x') :
    KeepsClasses v x v' x' := fun hs => by
  obtain ⟨u, hu, hαu⟩ := exists_field_pos hα
  obtain ⟨n, d, L, π, T, δ, E, hB, hL, hE, hw, hwE, η, hη, h⟩ := exists_isStripBook_keepsClasses hx
  obtain ⟨n', d', L', π', T', δ', E', hB', hL', hE', hw', hwE', η', hη', h'⟩ :=
    exists_isStripBook_keepsClasses hx'
  have h1 := hE.ae_exists_mem_spinGenerators hB hw hwE hu hαu s
  have h2 := hE'.ae_exists_mem_spinGenerators hB' hw' hwE' hu hαu s
  -- the books have vertices with the same classes
  obtain ⟨c, hc, v₁, H, x₁, v₁', H', x₁', hH, hx₁, hxu, hH', hx₁', hxu', key⟩ :
      ∃ c, |c| < min η η' ∧ ∃ (v₁ : FloerVertex (reversedBased o w) Flavour.hat s)
        (H : ℝ → M ≃ₜ M) (x₁ : v₁.diagram.Generator)
        (v₁' : FloerVertex (reversedBased o w) Flavour.hat s) (H' : ℝ → M ≃ₜ M)
        (x₁' : v₁'.diagram.Generator), IsPageTurn L π H ∧
          IsBookGenerator T π δ E H c v₁.diagram x₁ ∧
          x₁ ∈ v₁.diagram.spinGenerators (Manifold.VectorFieldClass.mk u hu) ∧
          IsPageTurn L' π' H' ∧ IsBookGenerator T' π' δ' E' H' c v₁'.diagram x₁' ∧
          x₁' ∈ v₁'.diagram.spinGenerators (Manifold.VectorFieldClass.mk u hu) ∧
          (x₁ ∈ v₁.diagram.spinGenerators s → x₁' ∈ v₁'.diagram.spinGenerators s →
            KeepsClasses v₁ x₁ v₁' x₁') := by
    by_cases hd : 0 < d ∨ 0 < d'
    · obtain ⟨n₀, d₀, L₀, T₀, π₀, δ₀, F₀, g, hd₀, hB₀, -, hwF₀, hg, hr, hr'⟩ :=
        exists_reachesLoops hE hL hB hw hwE hE' hL' hB' hw' hwE' hd
      obtain ⟨ε, hε, h3⟩ := hE.exists_keepsClasses (s := s) hB hw hwE hd₀ hB₀ hg hr
      obtain ⟨ε', hε', h4⟩ := hE'.exists_keepsClasses (s := s) hB' hw' hwE' hd₀ hB₀ hg hr'
      have hw₀ : w ∈ openPage L₀ π₀ := hg.apply_zero ⟨0, hd₀⟩ ▸ hg.mem_page ⟨0, hd₀⟩ 0
      obtain ⟨c, hc, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := exists_abs_lt_of_ae
        ((((h1.and h2).and h3).and h4).and (hB₀.ae_exists_turn_vertex hw₀ hwF₀))
        (lt_min (lt_min hη hη') (lt_min (lt_min hε hε') (show (0 : ℝ) < 1 / 4 by norm_num)))
      simp only [lt_min_iff] at hc
      obtain ⟨v₁, H, x₁, hH, hx₁, hxu⟩ := h1 hc.2.2
      obtain ⟨v₁', H', x₁', hH', hx₁', hxu'⟩ := h2 hc.2.2
      obtain ⟨v₀, H₀, x₀, hH₀, hx₀⟩ := h5 hc.2.2 s
      exact ⟨c, lt_min hc.1.1 hc.1.2, v₁, H, x₁, v₁', H', x₁', hH, hx₁, hxu, hH', hx₁', hxu',
        fun hs hs' => (h3 hc.2.1.1 hH hH₀ hx₁ hx₀ hs).1.trans (h4 hc.2.1.2 hH' hH₀ hx₁' hx₀ hs').2⟩
    · obtain ⟨c, hc, h1, h2⟩ := exists_abs_lt_of_ae (h1.and h2)
        (lt_min (lt_min hη hη') (show (0 : ℝ) < 1 / 4 by norm_num))
      obtain ⟨hc, hc4⟩ := lt_min_iff.1 hc
      obtain ⟨v₁, H, x₁, hH, hx₁, hxu⟩ := h1 hc4
      obtain ⟨v₁', H', x₁', hH', hx₁', hxu'⟩ := h2 hc4
      exact ⟨c, hc, v₁, H, x₁, v₁', H', x₁', hH, hx₁, hxu, hH', hx₁', hxu', fun _ _ =>
        keepsClasses_of_genus_eq_zero (hx₁.isContactDiagram hB hH)
          (hx₁.genus_eq.trans (by omega)) (hx₁'.genus_eq.trans (by omega))⟩
  obtain ⟨hc, hc'⟩ := lt_min_iff.1 hc
  have h3 := (h c hc v₁ H x₁ hH hx₁).1
  obtain ⟨hs₁, -⟩ := h3 hs
  have hsu := (SpinClass.existsUnique_mem_spinGenerators' v₁.diagram x₁).unique hs₁ hxu
  exact (h3.trans ((key hs₁ (hsu ▸ hxu')).trans (h' c hc' v₁' H' x₁' hH' hx₁').2)) hs

end FurtherProofs.ContactClass
