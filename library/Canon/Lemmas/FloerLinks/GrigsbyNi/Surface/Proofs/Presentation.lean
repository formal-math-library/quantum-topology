/-
Lemmas only: a layered presentation from a covering path with the complex of its first level.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Covering
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Complex
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.SampledSurface

/-!
# Layered presentations with the surfaces of their first levels

At the end of a covering tongue path every vertex is on the curve, so the squares of the first
level form a square complex.  Twice the double grading of the presentation is twice the squares
less the vertices of the curve plus twice the components, and four times the squares are the inner
sides with these vertices.

## Main results

* `FloerLinks.GrigsbyNi.exists_presentation_complex`
* `FloerLinks.GrigsbyNi.SquareComplex.card_inner_add`
-/

noncomputable section

open Grid Grid.Cubical Relation
open scoped Manifold

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

open Classical in
/-- **A covering path gives a presentation and a complex**, the first level of its end. -/
theorem exists_presentation_complex {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 n} {c : ℚ} (h : Lattice.HasCoveringPath L c) :
    ∃ (κ : Type) (_ : Fintype κ) (C : SquareComplex κ) (P : LayeredPresentation L.toSphere),
      Nonempty κ ∧ HasCurveClass C.S C.next L ∧
        2 * P.doubleGrading = 2 * (Fintype.card κ : ℤ) - C.S.card + 2 * n := by
  obtain ⟨ι, _, lo, hi, sq, a, b, l, hL, ha, hne, hp, hall, hacyclic, hmeet, -⟩ := h
  obtain ⟨hb, -, hsub, -, -, -⟩ := hp.sign_eq ha.isReady
  obtain ⟨w, hc, hneg, hpos, -, -⟩ := exists_isLayeredChain_of_covered ha.inner ha.margin
    hb.boundary hb.balanced hb.curve
    (hp.exact ha.injective ha.inner ha.margin ha.acute ha.isReady
      fun ε neg hn A hA => ha.exact ε neg hn A hA)
    hall hacyclic
    (fun v o p hv hex => hp.not_seesOneSign (ha.acute v) (hmeet v o p hv hex))
  obtain ⟨v, hv⟩ := hne.mono hsub
  obtain ⟨t, ht, -⟩ := exists_mem_squareVertices_of_isLayers hb.curve hc.toIsLayers hv
  obtain ⟨P, hP⟩ := exists_layeredPresentation hb.curve ⟨v, hv⟩ hc ha.injective ha.inner
    hneg hpos fun _ _ _ _ hrec => (hp.hasCurveClass hL).presents hrec hb.curve
  refine ⟨{t // b.lev t = 0}, inferInstance,
    (isLevelSurface_of_path ha hp).complex ha.injective hb.curve fun t _ => hall t, P,
    ⟨⟨t, ht⟩⟩, hp.hasCurveClass hL, ?_⟩
  rw [hP, Fintype.card_subtype]
  rfl

open Classical in
/-- The inner sides and the vertices of the curve together are four times the squares. -/
theorem SquareComplex.card_inner_add {κ : Type*} [Fintype κ] (C : SquareComplex κ) :
    (Finset.univ.filter fun p : κ × Fin 4 => C.IsInner p.1 p.2).card + C.S.card =
      4 * Fintype.card κ := by
  rw [← C.card_closed, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, mul_comm]

end FloerLinks.GrigsbyNi

end
