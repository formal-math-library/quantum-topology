import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.Descent.Coaugmentation
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom

/-!
# Right adjoints across equivalences

If `F` agrees under equivalences with a functor that has a right adjoint, it has one, which
preserves small colimits, or is conservative, when the given one does.

## Main results

* `InfinityCat.exists_rightAdjoint_across_equivalences`
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- **Right adjoints across equivalences**, with cocontinuity and conservativity. -/
theorem exists_rightAdjoint_across_equivalences {A B A' B' : SSet.QCat.{u}} (F : A ⟶ B)
    {F' : A' ⟶ B'} {G' : B' ⟶ A'} (adj : InfinityCat.Adjunction F' G') {DA : A' ⟶ A}
    {DB : B' ⟶ B} (hA : IsEquivalence DA.hom) (hB : IsEquivalence DB.hom)
    (e : DA.hom ≫ F.hom = F'.hom ≫ DB.hom) :
    ∃ (G : B ⟶ A) (_ : InfinityCat.Adjunction F G),
      (SSet.IsCocomplete.{w} A.obj → SSet.PreservesSmallColimits.{w} G'.hom →
        SSet.PreservesSmallColimits.{w} G.hom) ∧
      (IsConservative G'.hom → IsConservative G.hom) := by
  have : Quasicategory A.obj := A.property
  have : Quasicategory B.obj := B.property
  have : Quasicategory A'.obj := A'.property
  have : Quasicategory B'.obj := B'.property
  obtain ⟨-, -, ΨA, hA₁, hA₂⟩ := id hA
  obtain ⟨-, -, ΨB, hB₁, hB₂⟩ := id hB
  have hΨA : IsEquivalence ΨA := ⟨A.property, A'.property, DA.hom, hA₂.symm, hA₁.symm⟩
  have hΨB : IsEquivalence ΨB := ⟨B.property, B'.property, DB.hom, hB₂.symm, hB₁.symm⟩
  -- the square with the inverses
  have hsq : AreNaturallyEquivalent (F.hom ≫ ΨB) (ΨA ≫ F'.hom) := by
    have h₁ : AreNaturallyEquivalent ((ΨA ≫ DA.hom) ≫ F.hom ≫ ΨB) (F.hom ≫ ΨB) := by
      simpa only [Category.id_comp] using hA₂.comp_right (F.hom ≫ ΨB)
    have h₂ : AreNaturallyEquivalent ((ΨA ≫ F'.hom) ≫ DB.hom ≫ ΨB) (ΨA ≫ F'.hom) := by
      simpa only [Category.comp_id] using (hB₁.comp_left (ΨA ≫ F'.hom)).symm
    refine (h₁.symm.trans ?_).trans h₂
    simp only [Category.assoc, reassoc_of% e]
    exact areNaturallyEquivalent_refl _
  obtain ⟨G, ⟨adjG⟩, hG⟩ := exists_rightAdjoint_square F adj (ΦC := ObjectProperty.homMk ΨA)
    (ΦD := ObjectProperty.homMk ΨB) hΨA hΨB hsq
  change AreNaturallyEquivalent (G.hom ≫ ΨA) (ΨB ≫ G'.hom) at hG
  refine ⟨G, adjG, fun hcol hc => ?_, fun hc => isConservative_of_square hΨB hG.symm hc⟩
  have h : AreNaturallyEquivalent (ΨB ≫ G'.hom ≫ DA.hom) G.hom := by
    refine ((hG.symm.comp_right DA.hom).trans ?_)
    simpa only [Category.assoc, Category.comp_id] using hA₂.comp_left G.hom
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hasColimitsOfShape_of_isCocomplete hcol hK)
    (PresentableObj.preservesSmallColimits_comp hΨB.preservesSmallColimits
      (PresentableObj.preservesSmallColimits_comp hc hA.preservesSmallColimits)) h

end InfinityCat
