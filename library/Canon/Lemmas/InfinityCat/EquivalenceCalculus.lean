import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Composing and cancelling equivalences of infinity-categories

Natural equivalence of maps into a quasicategory is an equivalence relation, and equivalences of
quasicategories have the two-out-of-three property.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Simplicial

namespace InfinityCat

variable {A X Y Z : SSet.{u}}

/-- Natural equivalence of maps into a quasicategory is transitive. -/
theorem AreNaturallyEquivalent.trans [Quasicategory X] {f g l : A ⟶ X}
    (h : AreNaturallyEquivalent f g) (h' : AreNaturallyEquivalent g l) :
    AreNaturallyEquivalent f l := by
  obtain ⟨e⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 h
  obtain ⟨e'⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 h'
  exact areNaturallyEquivalent_of_iso (e ≪≫ e')

/-- Natural equivalence of maps into a quasicategory is symmetric. -/
theorem AreNaturallyEquivalent.symm [Quasicategory X] {f g : A ⟶ X}
    (h : AreNaturallyEquivalent f g) : AreNaturallyEquivalent g f := by
  obtain ⟨e⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 h
  exact areNaturallyEquivalent_of_iso e.symm

variable {F : X ⟶ Y} {F' : Y ⟶ Z}

/-- A map naturally equivalent to an equivalence is one. -/
theorem IsEquivalence.of_areNaturallyEquivalent {F₁ : X ⟶ Y} (h : IsEquivalence F)
    (e : AreNaturallyEquivalent F F₁) : IsEquivalence F₁ := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := h
  exact ⟨hX, hY, G, h₁.trans (e.comp_right G), (e.comp_left G).symm.trans h₂⟩

/-- A composite of equivalences is an equivalence. -/
theorem IsEquivalence.comp (h : IsEquivalence F) (h' : IsEquivalence F') :
    IsEquivalence (F ≫ F') := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := h
  obtain ⟨_, hZ, G', h₁', h₂'⟩ := h'
  refine ⟨hX, hZ, G' ≫ G, h₁.trans ?_, AreNaturallyEquivalent.trans ?_ h₂'⟩
  · have := AreNaturallyEquivalent.comp_left (h₁'.comp_right G) F
    simpa only [Category.id_comp, Category.assoc] using this
  · have := AreNaturallyEquivalent.comp_left (h₂.comp_right F') G'
    simpa only [Category.id_comp, Category.assoc] using this

/-- The second map of a composite is an equivalence when the first map and the composite are. -/
theorem IsEquivalence.of_comp_left (h : IsEquivalence F) (h' : IsEquivalence (F ≫ F')) :
    IsEquivalence F' := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := h
  have hG : IsEquivalence G := ⟨hY, hX, F, h₂.symm, h₁.symm⟩
  obtain ⟨_, hZ, _, _, _⟩ := id h'
  refine (hG.comp h').of_areNaturallyEquivalent ?_
  simpa only [Category.id_comp, Category.assoc] using h₂.comp_right F'

/-- The first map of a composite is an equivalence when the second map and the composite are. -/
theorem IsEquivalence.of_comp_right (h' : IsEquivalence F') (h : IsEquivalence (F ≫ F')) :
    IsEquivalence F := by
  obtain ⟨hY, hZ, G', h₁', h₂'⟩ := h'
  have hG : IsEquivalence G' := ⟨hZ, hY, F', h₂'.symm, h₁'.symm⟩
  refine (h.comp hG).of_areNaturallyEquivalent ?_
  simpa only [Category.comp_id, Category.assoc] using (h₁'.symm.comp_left F)

end InfinityCat
