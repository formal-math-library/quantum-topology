import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Homotopy fibre products along an isomorphism

If one leg of a cospan of simplicial sets is an isomorphism, the projection of the homotopy fibre
product to the source of the other leg is a weak homotopy equivalence: the homotopy fibre
product is then isomorphic to a mapping path space, which deforms onto that source. No fibrancy
is needed.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

variable {X Y Z : SSet.{u}}

/-- If `g : Y ⟶ Z` is an isomorphism, the projection of the homotopy fibre product of
`f : X ⟶ Z` and `g` to `X` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_fst_of_isIso (f : X ⟶ Z) (g : Y ⟶ Z) [IsIso g] :
    IsWeakEquivalence (hoPullback.fst f g) := by
  have hm : IsIso (hoPullback.map (f := f) (g := g) (f' := f) (g' := 𝟙 Z) (𝟙 X) g (𝟙 Z)
      (by simp) (by simp)) := hoPullback.isIso_map _ _ _ _ _
  have h : hoPullback.fst f g =
      hoPullback.map (f := f) (g := g) (f' := f) (g' := 𝟙 Z) (𝟙 X) g (𝟙 Z) (by simp) (by simp) ≫
        hoPullback.fst f (𝟙 Z) := by
    rw [hoPullback.map_fst, Category.comp_id]
  rw [h]
  exact (isWeakEquivalence_of_isIso _).comp
    (IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id f)
      (by rw [hoPullback.lift_fst]; exact isWeakEquivalence_id X))

/-- If `f : X ⟶ Z` is an isomorphism, the projection of the homotopy fibre product of `f` and
`g : Y ⟶ Z` to `Y` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_snd_of_isIso (f : X ⟶ Z) (g : Y ⟶ Z) [IsIso f] :
    IsWeakEquivalence (hoPullback.snd f g) := by
  have hm : IsIso (hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z)
      (by simp) (by simp)) := hoPullback.isIso_map _ _ _ _ _
  have h : hoPullback.snd f g =
      hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z) (by simp) (by simp) ≫
        hoPullback.snd (𝟙 Z) g := by
    rw [hoPullback.map_snd, Category.comp_id]
  rw [h]
  exact (isWeakEquivalence_of_isIso _).comp
    (IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id_left g)
      (by rw [hoPullback.lift_snd]; exact isWeakEquivalence_id Y))

end HigherCat
