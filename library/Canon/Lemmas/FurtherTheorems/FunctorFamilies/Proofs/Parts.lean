import Canon.Lemmas.SatakeTheory.Existence.Proofs.LevelParts

/-!
# Equivalences between parts of infinity-categories

Two ways to recognise a map that restricts to an equivalence between full parts.

## Main results

* `FurtherTheorems.FunctorFamilies.isEquivalenceBetween_of_square_left`: squares of equivalences.
* `FurtherTheorems.FunctorFamilies.isEquivalenceBetween_comp_ι`: isomorphisms onto a full part.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace FurtherTheorems.FunctorFamilies

variable {X Y X' Y' : SSet.{u}}

/-- Equivalences between parts move along squares of such equivalences, in the other direction. -/
theorem isEquivalenceBetween_of_square_left {R : X ⟶ Y} {U : X' ⟶ Y'} {Φ : X' ⟶ X} {Ψ : Y' ⟶ Y}
    (w : Φ ≫ R = U ≫ Ψ) {S : Set (X _⦋0⦌)} {T : Set (Y _⦋0⦌)} {S' : Set (X' _⦋0⦌)}
    {T' : Set (Y' _⦋0⦌)} (hΦ : IsEquivalenceBetween Φ S' S) (hΨ : IsEquivalenceBetween Ψ T' T)
    (hU : IsEquivalenceBetween U S' T') (hR : ∀ x ∈ S, R.app _ x ∈ T) :
    IsEquivalenceBetween R S T := by
  obtain ⟨GΦ, hGΦ, eΦ⟩ := hΦ
  obtain ⟨GΨ, hGΨ, eΨ⟩ := hΨ
  obtain ⟨GU, hGU, eU⟩ := hU
  let G : (InfinityCat.fullSubcomplex X S : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex Y T : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex X S).ι ≫ R) (range_le_fullSubcomplex _ fun x =>
      hR _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have hG : G ≫ (InfinityCat.fullSubcomplex Y T).ι = (InfinityCat.fullSubcomplex X S).ι ≫ R :=
    Subcomplex.lift_ι _ _
  have := eΦ.2.1
  have := eΨ.2.1
  refine ⟨G, hG, eΦ.of_comp_left ?_⟩
  rw [show GΦ ≫ G = GU ≫ GΨ from (cancel_mono (InfinityCat.fullSubcomplex Y T).ι).1 (by
    rw [Category.assoc, hG, reassoc_of% hGΦ, Category.assoc, hGΨ, reassoc_of% hGU, w])]
  exact eU.comp eΨ

/-- An isomorphism onto a full part restricts to an equivalence between parts. -/
theorem isEquivalenceBetween_comp_ι [Quasicategory X] [Quasicategory Y] {A B : Set (Y _⦋0⦌)}
    (Θ : X ≅ (InfinityCat.fullSubcomplex Y A : SSet.{u})) {S : Set (X _⦋0⦌)}
    (hB : ∀ y ∈ B, y ∈ A)
    (h : ∀ x, x ∈ S ↔ (Θ.hom ≫ (InfinityCat.fullSubcomplex Y A).ι).app _ x ∈ B) :
    IsEquivalenceBetween (Θ.hom ≫ (InfinityCat.fullSubcomplex Y A).ι) S B := by
  let Θ' : X ⟶ Y := Θ.hom ≫ (InfinityCat.fullSubcomplex Y A).ι
  let G : (InfinityCat.fullSubcomplex X S : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex Y B : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex X S).ι ≫ Θ') (range_le_fullSubcomplex _ fun x =>
      (h _).1 ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  let J : (InfinityCat.fullSubcomplex Y B : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex Y A : SSet.{u}) :=
    Subcomplex.lift (InfinityCat.fullSubcomplex Y B).ι (range_le_fullSubcomplex _ fun y =>
      hB _ ((vertex_mem_fullSubcomplex_iff _).1 y.2))
  have hJ : J ≫ (InfinityCat.fullSubcomplex Y A).ι = (InfinityCat.fullSubcomplex Y B).ι :=
    Subcomplex.lift_ι _ _
  have hJ' : (J ≫ Θ.inv) ≫ Θ' = (InfinityCat.fullSubcomplex Y B).ι := by
    rw [Category.assoc, Θ.inv_hom_id_assoc, hJ]
  let G' : (InfinityCat.fullSubcomplex Y B : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex X S : SSet.{u}) :=
    Subcomplex.lift (J ≫ Θ.inv) (range_le_fullSubcomplex _ fun y =>
      (h _).2 (Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom (NatTrans.congr_app hJ' _) y)
        ((vertex_mem_fullSubcomplex_iff _).1 y.2)))
  have hG : G ≫ (InfinityCat.fullSubcomplex Y B).ι = (InfinityCat.fullSubcomplex X S).ι ≫ Θ' :=
    Subcomplex.lift_ι _ _
  have hG' : G' ≫ (InfinityCat.fullSubcomplex X S).ι = J ≫ Θ.inv := Subcomplex.lift_ι _ _
  have : Mono Θ' := inferInstance
  have : IsIso G := ⟨G', (cancel_mono ((InfinityCat.fullSubcomplex X S).ι ≫ Θ')).1 (by
      rw [Category.id_comp, Category.assoc, reassoc_of% hG', ← Category.assoc J, hJ', hG]),
    (cancel_mono (InfinityCat.fullSubcomplex Y B).ι).1 (by
      rw [Category.assoc, hG, reassoc_of% hG', ← Category.assoc J, hJ', Category.id_comp])⟩
  exact ⟨G, hG, isEquivalence_of_isIso_map G⟩

end FurtherTheorems.FunctorFamilies
