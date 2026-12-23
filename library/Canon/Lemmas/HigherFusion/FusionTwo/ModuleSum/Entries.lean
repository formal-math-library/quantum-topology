import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.Bicategory.DirectSum.FullyFaithful
import Canon.Lemmas.Checks.DirectSumCoproduct

/-!
# The 1-morphisms between direct sums without mixed 1-morphisms

* `HigherFusion.diagonalEntries`: the two diagonal entries of a 1-morphism between direct sums.
* `HigherFusion.isEquivalence_diagonalEntries`: when all 1-morphisms between different summands are
  zero, taking the diagonal entries is an equivalence.
-/

universe w v u

open CategoryTheory Bicategory Limits

namespace HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] [∀ a b : M, Preadditive (a ⟶ b)]
  {p q p' q' : M}

/-- The two diagonal entries of a 1-morphism between direct sums. -/
def diagonalEntries (S : BinaryDirectSum p q) (S' : BinaryDirectSum p' q') :
    (S.pt ⟶ S'.pt) ⥤ (p ⟶ p') × (q ⟶ q') :=
  Checks.DirectSumCoproduct.restrict S.ι₁ S.ι₂ S'.pt ⋙
    (postcomp p S'.π₁).prod (postcomp q S'.π₂)

variable [IsLocallyAdditive M]

/-- A 1-morphism to a direct sum with zero second component is its first component. -/
theorem isEquivalence_postcomp_π₁ (S : BinaryDirectSum p' q') (h : ∀ f : p ⟶ q', IsZero f) :
    (postcomp p S.π₁).IsEquivalence := by
  have hl := @IsLocallyAdditive.whiskerLeft_add M _ _ _
  have hr := @IsLocallyAdditive.add_whiskerRight M _ _ _
  have := (S.isFullyFaithful_ι₁ hl hr p).1
  have := (S.isFullyFaithful_ι₁ hl hr p).2
  have : (postcomp p S.ι₁).EssSurj := ⟨fun g => by
    refine ⟨g ≫ S.π₁, ⟨α_ _ _ _ ≪≫ ?_ ≪≫ ρ_ g⟩⟩
    refine ⟨g ◁ (S.bicone.inl ≫ S.biconeIso.hom), g ◁ (S.biconeIso.inv ≫ S.bicone.fst), ?_, ?_⟩
    · simp [← whiskerLeft_comp]
    · have hz : IsZero (g ≫ S.π₂ ≫ S.ι₂) :=
        (isZero_comp_left_of_add hr (h (g ≫ S.π₂)) S.ι₂).of_iso (α_ _ _ _).symm
      have ht : 𝟙 (𝟙 S.pt) = (S.biconeIso.inv ≫ S.bicone.fst) ≫ S.bicone.inl ≫ S.biconeIso.hom +
          (S.biconeIso.inv ≫ S.bicone.snd) ≫ S.bicone.inr ≫ S.biconeIso.hom := by
        have h := IsBilimit.binary_total S.isBilimit
        calc 𝟙 (𝟙 S.pt) = S.biconeIso.inv ≫ (S.bicone.fst ≫ S.bicone.inl +
              S.bicone.snd ≫ S.bicone.inr) ≫ S.biconeIso.hom := by
              rw [h, Category.id_comp, Iso.inv_hom_id]
          _ = _ := by simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      have h0 : g ◁ ((S.biconeIso.inv ≫ S.bicone.snd) ≫ S.bicone.inr ≫ S.biconeIso.hom) = 0 := by
        rw [whiskerLeft_comp, hz.eq_of_tgt (g ◁ (S.biconeIso.inv ≫ S.bicone.snd)) 0, zero_comp]
      rw [← whiskerLeft_comp, ← whiskerLeft_id, ht, hl, h0, add_zero]⟩
  have : (postcomp p S.ι₁).IsEquivalence := { }
  have : (postcomp p S.ι₁ ⋙ postcomp p S.π₁).IsEquivalence :=
    Functor.isEquivalence_of_iso (associatorNatIsoLeft p S.ι₁ S.π₁ ≪≫
      (postcomposing p p' p').mapIso S.ιπ₁ ≪≫ rightUnitorNatIso p p').symm
  exact Functor.isEquivalence_of_comp_left (postcomp p S.ι₁) (postcomp p S.π₁)

/-- A direct sum with the two summands exchanged. -/
def swapSum (S : BinaryDirectSum p q) : BinaryDirectSum q p where
  pt := S.pt
  ι₁ := S.ι₂
  ι₂ := S.ι₁
  π₁ := S.π₂
  π₂ := S.π₁
  ιπ₁ := S.ιπ₂
  ιπ₂ := S.ιπ₁
  isZero_ι₁_π₂ := S.isZero_ι₂_π₁
  isZero_ι₂_π₁ := S.isZero_ι₁_π₂
  bicone := { pt := S.bicone.pt, fst := S.bicone.snd, snd := S.bicone.fst, inl := S.bicone.inr,
              inr := S.bicone.inl }
  isBilimit := isBinaryBilimitOfTotal _ ((add_comm _ _).trans (IsBilimit.binary_total S.isBilimit))
  biconeIso := S.biconeIso

/-- **Without mixed 1-morphisms a 1-morphism between direct sums is a pair**: taking the two
diagonal entries is an equivalence. -/
theorem isEquivalence_diagonalEntries (S : BinaryDirectSum p q) (S' : BinaryDirectSum p' q')
    (h : ∀ f : p ⟶ q', IsZero f) (h' : ∀ f : q ⟶ p', IsZero f) :
    (diagonalEntries S S').IsEquivalence := by
  have := isEquivalence_postcomp_π₁ S' h
  have : (postcomp q S'.π₂).IsEquivalence := isEquivalence_postcomp_π₁ (swapSum S') h'
  have := Checks.DirectSumCoproduct.isEquivalence_restrict S S'.pt
  have : ((postcomp p S'.π₁).prod (postcomp q S'.π₂)).IsEquivalence :=
    ((postcomp p S'.π₁).asEquivalence.prod (postcomp q S'.π₂).asEquivalence).isEquivalence_functor
  exact Functor.isEquivalence_trans _ _

end HigherFusion
