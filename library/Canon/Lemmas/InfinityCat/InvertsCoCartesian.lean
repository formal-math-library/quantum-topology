import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Monadicity.Transfer

/-!
# Functors that invert coCartesian edges and equivalences over the base

-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- **Equivalences over the base** do not change whether a functor inverts coCartesian edges. -/
theorem IsEquivalenceOver.inverts_comp_iff {X Y S E : SSet.{u}} [Quasicategory S]
    [Quasicategory E] {p : X ⟶ S}
    {q : Y ⟶ S} (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {f : X ⟶ Y}
    (hf : IsEquivalenceOver p q f) {G : Y ⟶ E} :
    (∀ a, IsCoCartesianEdge p a → E.IsInvertibleEdge ((f ≫ G).app _ a)) ↔
      ∀ b, IsCoCartesianEdge q b → E.IsInvertibleEdge (G.app _ b) := by
  obtain ⟨hfp, hfc, g, hg, hgc, h₁, h₂⟩ := CatTransfer.exists_inverse_preserving hp hq hf
  refine ⟨fun h b hb => ?_, fun h a ha => h _ (hfc a ha)⟩
  have := hq.1
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have h₃ := h₂.areNaturallyEquivalent.comp_right G
  rw [Category.id_comp, Category.assoc] at h₃
  exact (isInvertibleEdge_iff_edge _).1 ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent h₃
    (Edge.mk' b)).1 ((isInvertibleEdge_iff_edge _).2 (h _ (hgc b hb))))

end InfinityCat
