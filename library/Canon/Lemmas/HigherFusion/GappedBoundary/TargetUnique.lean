/-
The target of a Reshetikhin–Turaev theory is unique up to equivalence.
-/
import Canon.HigherFusion.GappedBoundary.CircleValue.ReshetikhinTuraev
import Canon.Lemmas.Bicategory.BiequivalenceComparison
import Canon.Lemmas.Checks.HigherCatHomotopy.Recursion
import Canon.Lemmas.HigherCat.CompleteSegalDiagram
import Canon.Lemmas.Supplements.CatC.Biequivalence
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ClassDiagram
import Canon.Lemmas.FieldTheoryResults.TVRT.FiniteKelly.Exists

/-!
# The target of a Reshetikhin–Turaev theory

A Reshetikhin–Turaev theory has its values in a symmetric monoidal 2-category that is presented as
`Cat_ℂ`.  The targets of two theories are equivalent, by a biequivalence that is compatible with the
presentations, the unit objects and the products.  So it does not matter in which model of `Cat_ℂ` a
theory has its values.

## Main results

* `HigherFusion.CatCPresentation.isUnitObj_iff`, `HigherFusion.CatCPresentation.isTensorObj_iff`:
  the unit objects and the products in a model of `Cat_ℂ`.
* `FurtherNotions.ReshetikhinTuraevTheory.exists_biequivalence_target`: the biequivalence.
-/

universe u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace HigherFusion TensorCat
  CobordismLurie StatementNotions Supplements.CatC
open scoped Pseudofunctor.StrongTrans

noncomputable section

/-- Objects of a complete Segal space are equivalent when they are so in its homotopy
2-category. -/
theorem StatementNotions.isEquivalentObj_iff_equivalent {n : ℕ}
    {X : NUpleSimplicialSpace.{u} (n + 2)} {hX : IsNFoldSegal X} (hc : IsCompleteNFoldSegal X)
    {x y : HomotopyBicategory X hX} :
    IsEquivalentObj X x.obj y.obj ↔ Bicategory.Equivalent (HomotopyBicategory X hX) x y := by
  rw [Checks.HomotopyCategory.isEquivalentObj_iff_nonempty_iso hX,
    ← HomotopyOneCategory.nonempty_iso_iff_equivalent]
  let F : HomotopyOneCategory (HomotopyBicategory X hX) ⥤ hoCat X := toHoCat hc
  have : F.IsEquivalence := isEquivalence_toHoCat hc
  exact ⟨fun ⟨i⟩ => ⟨F.preimageIso i⟩, fun ⟨i⟩ => ⟨F.mapIso i⟩⟩

namespace HigherFusion.CatCPresentation

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

include P in
theorem isEquivalentObj_iff_nonempty_iso {x y : (K.obj (1 : ℕ)).Obj} :
    IsEquivalentObj (K.obj (1 : ℕ)) x y ↔ Nonempty (hoCat.mk x ≅ hoCat.mk y) :=
  Checks.HomotopyCategory.isEquivalentObj_iff_nonempty_iso (isNFoldSegal_cells P) x y

/-- **The unit objects** in a model of `Cat_ℂ` are those that the category of finite-dimensional
vector spaces labels. -/
theorem isUnitObj_iff {x : (K.obj (1 : ℕ)).Obj} :
    IsUnitObj K x ↔ IsEquivalentObj (K.obj (1 : ℕ)) (P.obj catCVect) x := by
  obtain ⟨hK, e, h⟩ := P.isCatC.product.2.1
  simp only [P.isEquivalentObj_iff_nonempty_iso, IsUnitObj] at h ⊢
  obtain ⟨i⟩ := h
  refine ⟨fun ⟨_, e', ⟨i'⟩⟩ => ?_, fun ⟨j⟩ => ⟨hK, e, ⟨i ≪≫ j⟩⟩⟩
  have : (gammaSegal (hoDiagram K) 0).IsEquivalence := P.monoidal.segalDiagram_hoDiagram 0
  let u : hoCat.mk e ≅ hoCat.mk e' :=
    (gammaSegal (hoDiagram K) 0).preimageIso (Pi.isoMk fun β => β.elim0)
  exact ⟨i.symm ≪≫ (hoCat.map (K.map (SegalGamma.unitHom (1 : ℕ)))).mapIso u ≪≫ i'⟩

/-- **The products** in a model of `Cat_ℂ` are the Deligne–Kelly products of the categories that
label the objects. -/
theorem isTensorObj_iff {x y z : (K.obj (1 : ℕ)).Obj} : IsTensorObj K x y z ↔
    ∃ τ : CatCProducts, IsEquivalentObj (K.obj (1 : ℕ)) (P.obj τ.1) x ∧
      IsEquivalentObj (K.obj (1 : ℕ)) (P.obj τ.2.1) y ∧
        IsEquivalentObj (K.obj (1 : ℕ)) (P.obj τ.2.2.1) z := by
  obtain ⟨-, t, a, b, c, -⟩ := P.isCatC.product.2.2.1
  simp only [P.isEquivalentObj_iff_nonempty_iso, IsTensorObj, IsTensorWitness]
  constructor
  · rintro ⟨p, ⟨i⟩, ⟨j⟩, ⟨k⟩⟩
    obtain ⟨A, hA⟩ := P.isCatC.obj_essSurj x
    obtain ⟨B, hB⟩ := P.isCatC.obj_essSurj y
    obtain ⟨i'⟩ := P.isEquivalentObj_iff_nonempty_iso.1 hA
    obtain ⟨j'⟩ := P.isEquivalentObj_iff_nonempty_iso.1 hB
    obtain ⟨E, ⟨T⟩⟩ := FieldTheoryResults.TVRT.exists_catCProduct A B
    have := Bridge.isEquivalence_segalPair_of_segalDiagram P.monoidal.segalDiagram_hoDiagram
    let e : t ⟨A, B, E, T⟩ ≅ hoCat.mk p :=
      ((hoCat.map (K.map (SegalGamma.segalMorphism 2 0))).prod'
        (hoCat.map (K.map (SegalGamma.segalMorphism 2 1)))).preimageIso
          (Iso.prod (a _ ≪≫ i' ≪≫ i.symm) (b _ ≪≫ j' ≪≫ j.symm))
    exact ⟨⟨A, B, E, T⟩, ⟨i'⟩, ⟨j'⟩, ⟨(c _).symm ≪≫ (hoCat.map (K.map foldMorphism)).mapIso e ≪≫ k⟩⟩
  · rintro ⟨τ, ⟨i⟩, ⟨j⟩, ⟨k⟩⟩
    exact ⟨(t τ).as, ⟨a τ ≪≫ i⟩, ⟨b τ ≪≫ j⟩, ⟨c τ ≪≫ k⟩⟩

end HigherFusion.CatCPresentation

/-- **The target of a Reshetikhin–Turaev theory is unique**: between the 2-categories in which two
theories have their values there is a biequivalence that carries the labels of the cells by
categories, functors and transformations to one another.  It is unique up to equivalence, and it
respects the unit objects and the products. -/
theorem FurtherNotions.ReshetikhinTuraevTheory.exists_biequivalence_target
    (Z Z' : ReshetikhinTuraevTheory) :
    ∃ E : HomotopyBicategory (catCCells Z.target) (isNFoldSegal_cells Z.catC) ⥤ᵖ
        HomotopyBicategory (catCCells Z'.target) (isNFoldSegal_cells Z'.catC),
      E.IsBiequivalence ∧
      (∀ F, Bicategory.Equivalent _ ((labelPseudofunctor Z.catC).comp F)
        (labelPseudofunctor Z'.catC) ↔ Bicategory.Equivalent _ F E) ∧
      (∀ x, IsUnitObj Z.target x.obj ↔ IsUnitObj Z'.target (E.obj x).obj) ∧
      ∀ x y z, IsTensorObj Z.target x.obj y.obj z.obj ↔
        IsTensorObj Z'.target (E.obj x).obj (E.obj y).obj (E.obj z).obj := by
  obtain ⟨E, hE, h⟩ := (isBiequivalence_labelPseudofunctor Z.catC).exists_equivalent_comp_iff
    (isBiequivalence_labelPseudofunctor Z'.catC)
  have := HomotopyOneCategory.isEquivalence_map E hE
  have e := Pseudofunctor.equivalent_obj ((h E).2 ⟨𝟙 E, isEquivalence_id E⟩)
  have key (A : CatCObj) (x) : IsEquivalentObj (Z.target.obj (1 : ℕ)) (Z.catC.obj A) x.obj ↔
      IsEquivalentObj (Z'.target.obj (1 : ℕ)) (Z'.catC.obj A) (E.obj x).obj := by
    obtain ⟨i⟩ := HomotopyOneCategory.nonempty_iso_iff_equivalent.2 (e A)
    refine (isEquivalentObj_iff_equivalent (Z.catC.monoidal.2 (1 : ℕ))
      (x := (labelPseudofunctor Z.catC).obj A)).trans (Iff.trans ?_
        (isEquivalentObj_iff_equivalent (Z'.catC.monoidal.2 (1 : ℕ))
          (x := (labelPseudofunctor Z'.catC).obj A)).symm)
    rw [← HomotopyOneCategory.nonempty_iso_iff_equivalent,
      ← HomotopyOneCategory.nonempty_iso_iff_equivalent]
    exact ⟨fun ⟨j⟩ => ⟨i.symm ≪≫ (HomotopyOneCategory.map E).mapIso j⟩,
      fun ⟨j⟩ => ⟨(HomotopyOneCategory.map E).preimageIso (i ≪≫ j)⟩⟩
  refine ⟨E, hE, h, fun x => ?_, fun x y z => ?_⟩
  · rw [Z.catC.isUnitObj_iff, Z'.catC.isUnitObj_iff, key]
  · simp only [Z.catC.isTensorObj_iff, Z'.catC.isTensorObj_iff, key]

end
