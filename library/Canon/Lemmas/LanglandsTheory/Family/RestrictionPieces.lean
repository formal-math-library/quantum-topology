import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.LanglandsTheory.Family.SectionsPieces

/-!
# Sections over a disjoint union along pieces with descent

If sections descend along a map to each of two complementary pieces of a space over a base, the
sections over the space are, by restriction, the product of those over the two sources.

See more: Lurie, *Higher topos theory*, 3.1.2.

## Main results

* `LanglandsTheory.isEquivalence_lift_restriction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  InfinityCat.MarkedPair

noncomputable section

namespace LanglandsTheory

variable {X S K R₀ R₁ C₀ C₁ : SSet.{u}} {q : X ⟶ S}

/-- Products of equivalences are equivalences. -/
theorem isEquivalence_tensorHom {A A' B B' : SSet.{u}} {F : A ⟶ A'} {G : B ⟶ B'}
    (hF : IsEquivalence F) (hG : IsEquivalence G) : IsEquivalence (F ⊗ₘ G) := by
  obtain ⟨_, _, -⟩ := id hF
  obtain ⟨_, _, -⟩ := id hG
  have e : A' ◁ G = (β_ A' B).hom ≫ G ▷ A' ≫ (β_ B' A').hom := by
    ext <;> simp
  rw [MonoidalCategory.tensorHom_def, e]
  have := quasicategory_tensorObj A' B
  have := quasicategory_tensorObj B' A'
  exact (hF.whiskerRight B).comp ((isEquivalence_of_isIso _).comp
    ((hG.whiskerRight A').comp (isEquivalence_of_isIso _)))

/-- **Sections over a disjoint union restrict to pairs of sections over sources that they descend
to.** -/
theorem isEquivalence_lift_restriction (hq : InnerFibration q) {v : K ⟶ S} {i₀ : R₀ ⟶ K}
    {i₁ : R₁ ⟶ K}
    (hi : ∀ n, Function.Bijective (Sum.elim (fun x => i₀.app n x) fun x => i₁.app n x))
    {g₀ : C₀ ⟶ R₀} {g₁ : C₁ ⟶ R₁} (h₀ : Descends q (i₀ ≫ v) g₀) (h₁ : Descends q (i₁ ≫ v) g₁)
    {u₀ : C₀ ⟶ S} {u₁ : C₁ ⟶ S} (e₀ : (g₀ ≫ i₀) ≫ v = u₀) (e₁ : (g₁ ≫ i₁) ≫ v = u₁) :
    IsEquivalence (lift (restriction q (g₀ ≫ i₀) e₀) (restriction q (g₁ ≫ i₁) e₁)) := by
  subst e₀ e₁
  have := quasicategory_sectionsOver hq v
  have := quasicategory_sectionsOver hq (i₀ ≫ v)
  have := quasicategory_sectionsOver hq (i₁ ≫ v)
  have : IsIso (lift (restriction q i₀ (rfl : i₀ ≫ v = _)) (restriction q i₁ (rfl : i₁ ≫ v = _))) :=
    isIso_lift_sectionsAt hi (whiskerRight_fst_assoc _ _ _) (whiskerRight_fst_assoc _ _ _)
      (restriction_family i₀ rfl) (restriction_family i₁ rfl)
  have e : lift (restriction q i₀ (rfl : i₀ ≫ v = _)) (restriction q i₁ (rfl : i₁ ≫ v = _)) ≫
      (restriction q g₀ (Category.assoc g₀ i₀ v).symm ⊗ₘ
        restriction q g₁ (Category.assoc g₁ i₁ v).symm) =
      lift (restriction q (g₀ ≫ i₀) rfl) (restriction q (g₁ ≫ i₁) rfl) := by
    rw [lift_map, restriction_comp, restriction_comp]
  rw [← e]
  exact (isEquivalence_of_isIso _).comp (isEquivalence_tensorHom
    ((descends_iff_isEquivalence _).1 h₀) ((descends_iff_isEquivalence _).1 h₁))

end LanglandsTheory

end
