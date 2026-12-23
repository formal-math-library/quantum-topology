import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement

/-!
# Changing one value of a diagram

A diagram in an infinity-category is naturally equivalent to one that takes a given isomorphic value
at a vertex.

## Main results

* `InfinityCat.exists_areNaturallyEquivalent_of_value`
-/

universe u

open CategoryTheory Simplicial SSet

namespace InfinityCat

/-- A diagram is naturally equivalent to one with a given isomorphic value at one vertex. -/
theorem exists_areNaturallyEquivalent_of_value {A B : SSet.{u}} [Quasicategory B] (v : A ⟶ B)
    (x : A _⦋0⦌) {y : B _⦋0⦌} (i : hoObj (v.app _ x) ≅ hoObj y) :
    ∃ w : A ⟶ B, w.app _ x = y ∧ AreNaturallyEquivalent w v := by
  classical
  have key : ∀ {b c : B _⦋0⦌}, (hoObj b ≅ hoObj c) → ∃ e : Edge b c, IsInvertibleEdge e :=
    fun j => by
      obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq j.hom
      exact ⟨e, (isInvertibleEdge_iff_isIso_class e).2 (he ▸ j.isIso_hom)⟩
  have hy : ∀ z, ∃ e : Edge (if z = x then y else v.app _ z) (v.app _ z), IsInvertibleEdge e :=
    fun z => by
      obtain rfl | h := eq_or_ne z x
      · rw [if_pos rfl]
        exact key i.symm
      · rw [if_neg h]
        exact key (Iso.refl _)
  choose e he using hy
  obtain ⟨w, hw, hn⟩ := exists_areNaturallyEquivalent_of_vertices v _ e he
  exact ⟨w, (hw x).trans (if_pos rfl), hn⟩

end InfinityCat
