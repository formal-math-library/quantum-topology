import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.CategoryTheory.Adjunction.ExchangeEquivalence
import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.Operators.ProjectionFormulaClass

/-!
# Base change in homotopy categories

A square of symmetric monoidal functors filled by an invertible transformation of the functors of
underlying infinity-categories gives a square of the functors of homotopy categories, and if
base change holds for the first, the exchange map of the second is invertible for any right
adjoints.

## Main results

* `InfinityCat.Operators.exists_colourSquare`: the square of homotopy categories;
* `InfinityCat.Operators.exists_isExchangeMap_iff_isIso_exchangeMap`: the exchange maps of the two
  squares are invertible at the same objects;
* `InfinityCat.Operators.isIso_exchangeMap`: its exchange map is invertible under base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace CategoryTheory.Adjunction

/-- The transpose of a composite of the unit and two images is their composite. -/
theorem map_unit_comp_comp_counit {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) {X : C} {Z W : D} (m : F.obj X ⟶ Z) (n : Z ⟶ W) :
    F.map (adj.unit.app X ≫ G.map m ≫ G.map n) ≫ adj.counit.app W = m ≫ n := by
  simp

end CategoryTheory.Adjunction

namespace InfinityCat

namespace Adjunction

open TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatBaseChange (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}

/-- Some exchange map has as components the transposes of the components of the square followed
by the counit. -/
theorem exists_isExchangeMap_component (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D')
    (α : C.obj ⊗ Δ[1] ⟶ D'.obj) (α₀ : ι₀ ≫ α = (a ≫ F').hom) (α₁ : ι₁ ≫ α = (F ≫ b).hom) :
    ∃ (d : D.obj ⊗ Δ[1] ⟶ C'.obj) (d₀ : ι₀ ≫ d = (G ≫ a).hom) (d₁ : ι₁ ≫ d = (b ≫ G').hom),
      IsExchangeMap adj adj' a b α d ∧ ∀ y : D.obj _⦋0⦌,
        (HoCat.functor F').map (HoCat.component d d₀ d₁ y) ≫
            adj'.homotopyCategoryAdjunction.counit.app
              (Truncated.HomotopyCategory.mk (b.hom.app _ y)) =
          HoCat.component α α₀ α₁ (G.hom.app _ y) ≫ (HoCat.functor b).map
            (adj.homotopyCategoryAdjunction.counit.app (Truncated.HomotopyCategory.mk y)) := by
  obtain ⟨d, d₀, d₁, hd, hmate⟩ := exists_isExchangeMap adj adj' a b α α₀ α₁
  refine ⟨d, d₀, d₁, hd, fun y => Eq.trans ?_ (CategoryTheory.Adjunction.map_unit_comp_comp_counit
    adj'.homotopyCategoryAdjunction _ _)⟩
  refine congrArg (fun z => (HoCat.functor F').map z ≫ _) ?_
  rw [← toHo_twoCell_app d d₀ d₁ y, hmate, toHo_mateEquiv_app]
  refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) (congrArg _ ?_)
    (congrArg _ (congrArg _ ?_)))
  · exact toHo_twoCell_app (f := 𝟙 C') (g := F' ≫ G') adj'.unit adj'.ι₀_unit adj'.ι₁_unit
      (a.hom.app _ (G.hom.app _ y))
  · exact toHo_twoCell_app α α₀ α₁ _
  · exact toHo_twoCell_app adj.counit adj.ι₀_counit adj.ι₁_counit y

end Adjunction

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {Y X₁ X₂ X : SymmetricMonoidalInfinityCategory.{u}} {f : Y.total ⟶ X₁.total}
  (hf : IsSymmetricMonoidalFunctor Y X₁ f) {g : Y.total ⟶ X₂.total}
  (hg : IsSymmetricMonoidalFunctor Y X₂ g) {p₁ : X₁.total ⟶ X.total}
  (hp₁ : IsSymmetricMonoidalFunctor X₁ X p₁) {p₂ : X₂.total ⟶ X.total}
  (hp₂ : IsSymmetricMonoidalFunctor X₂ X p₂)
  (α : (underlyingQCat Y).obj ⊗ Δ[1] ⟶ (underlyingQCat X).obj)
  (α₀ : ι₀ ≫ α = (underlyingFunctor hg ≫ underlyingFunctor hp₂).hom)
  (α₁ : ι₁ ≫ α = (underlyingFunctor hf ≫ underlyingFunctor hp₁).hom)

/-- An invertible transformation filling a square of symmetric monoidal functors gives an
isomorphism filling the square of functors of homotopy categories, with the classes of the
components as components. -/
theorem exists_colourSquare (hα : IsInvertibleTransformation α) :
    ∃ e : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₂)
          (ofSymMon hg) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₂) ≅
        colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
          (ofSymMon hf) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₁) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₁),
      ∀ k, e.hom.app (colourAt Y k) =
        (underlyingToColours X).map (HoCat.component α α₀ α₁ k) := by
  let t := TwoCells.homotopyNatTrans α α₀ α₁
  have : IsIso t := by
    refine NatTrans.isIso_iff_isIso_app t |>.2 fun K => ?_
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective K
    exact (TwoCells.isInvertibleTransformation_iff_isIso α α₀ α₁).1 hα k
  let S := colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₂)
          (ofSymMon hg) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₂)
  let T := colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
          (ofSymMon hf) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₁) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₁)
  let jS : underlyingToColours Y ⋙ S ≅
      HoCat.functor (underlyingFunctor hg ≫ underlyingFunctor hp₂) ⋙ underlyingToColours X :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro K L m
      obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective K
      obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective L
      obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq m
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact Subtype.ext rfl)
  let jT : underlyingToColours Y ⋙ T ≅
      HoCat.functor (underlyingFunctor hf ≫ underlyingFunctor hp₁) ⋙ underlyingToColours X :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro K L m
      obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective K
      obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective L
      obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq m
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact Subtype.ext rfl)
  let i := jS ≪≫ Functor.isoWhiskerRight (asIso t) (underlyingToColours X) ≪≫ jT.symm
  refine ⟨((Functor.whiskeringLeft _ _ _).obj (underlyingToColours Y)).preimageIso i, fun k => ?_⟩
  refine (congr_app (Functor.map_preimage ((Functor.whiskeringLeft _ _ _).obj
    (underlyingToColours Y)) i.hom) (Truncated.HomotopyCategory.mk k)).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

variable {G₁ : underlyingQCat X₁ ⟶ underlyingQCat Y}
  (adj₁ : InfinityCat.Adjunction (underlyingFunctor hf) G₁)
  {Q₂ : underlyingQCat X ⟶ underlyingQCat X₂}
  (adjQ : InfinityCat.Adjunction (underlyingFunctor hp₂) Q₂)

/-- Some exchange map of the square has as its component at `M` an isomorphism exactly when the
exchange map of the square of homotopy categories is one at the colour of `M`. -/
theorem exists_isExchangeMap_iff_isIso_exchangeMap
    {Γ : Colours (isOperatorCategory_homotopyIndex X₁) ⥤
      Colours (isOperatorCategory_homotopyIndex Y)}
    (adjC : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
      (ofSymMon hf) ⊣ Γ)
    {Ψ : Colours (isOperatorCategory_homotopyIndex X) ⥤
      Colours (isOperatorCategory_homotopyIndex X₂)}
    (adjD : colourFunctor (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
      (ofSymMon hp₂) ⊣ Ψ)
    (e : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₂)
          (ofSymMon hg) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₂) ⟶
        colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
          (ofSymMon hf) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₁) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₁))
    (he : ∀ k, e.app (colourAt Y k) =
      (underlyingToColours X).map (HoCat.component α α₀ α₁ k)) :
    ∃ (d : (underlyingQCat X₁).obj ⊗ Δ[1] ⟶ (underlyingQCat X₂).obj)
      (d₀ : ι₀ ≫ d = (G₁ ≫ underlyingFunctor hg).hom)
      (d₁ : ι₁ ≫ d = (underlyingFunctor hp₁ ≫ Q₂).hom),
      IsExchangeMap adj₁ adjQ (underlyingFunctor hg) (underlyingFunctor hp₁) α d ∧
        ∀ M, IsIso (HoCat.component (f := G₁ ≫ underlyingFunctor hg)
            (g := underlyingFunctor hp₁ ≫ Q₂) d d₀ d₁ M) ↔
          IsIso (Adjunction.exchangeMap adjC adjD e (colourAt X₁ M)) := by
  obtain ⟨d, d₀, d₁, hd, hcounit⟩ :=
    Adjunction.exists_isExchangeMap_component adj₁ adjQ (underlyingFunctor hg)
      (underlyingFunctor hp₁) α α₀ α₁
  refine ⟨d, d₀, d₁, hd, fun M => ?_⟩
  let δ' : (colourFunctor (isOperatorCategory_homotopyIndex Y)
      (isOperatorCategory_homotopyIndex X₂) (ofSymMon hg)).obj (colourAt Y (G₁.hom.app _ M)) ⟶
      colourAt X₂ (Q₂.hom.app _ ((underlyingFunctor hp₁).hom.app _ M)) :=
    (underlyingToColours X₂).map (HoCat.component (f := G₁ ≫ underlyingFunctor hg)
      (g := underlyingFunctor hp₁ ≫ Q₂) d d₀ d₁ M)
  refine (isIso_iff_of_reflects_iso _ (underlyingToColours X₂)).symm.trans
    (Adjunction.isIso_exchangeMap_iff_of_universal_counit adjC adjD e (colourCounit hf adj₁ M)
      (colourCounit hp₂ adjQ ((underlyingFunctor hp₁).hom.app _ M))
      (bijective_colourCounit hf adj₁ M) (bijective_colourCounit hp₂ adjQ _) δ' ?_).symm
  let c₁ := (Adjunction.homotopyCategoryAdjunction adj₁).counit.app
    (Truncated.HomotopyCategory.mk M)
  have n₁ : (colourFunctor (isOperatorCategory_homotopyIndex X₁)
        (isOperatorCategory_homotopyIndex X) (ofSymMon hp₁)).map
          (colourCounit hf adj₁ M) =
      (underlyingToColours X).map ((HoCat.functor (underlyingFunctor hp₁)).map c₁) :=
    (congrArg _ (Category.id_comp _)).trans ((Category.comp_id _).symm.trans
      (((underlyingToColoursIso hp₁).hom.naturality c₁).trans (Category.id_comp _)))
  have n₂ := ((Category.comp_id _).symm.trans
    (((underlyingToColoursIso hp₂).hom.naturality
      (HoCat.component (f := G₁ ≫ underlyingFunctor hg)
        (g := underlyingFunctor hp₁ ≫ Q₂) d d₀ d₁ M)).trans (Category.id_comp _)))
  refine (congrArg₂ (· ≫ ·) n₂ (Category.id_comp _)).trans ?_
  refine ((underlyingToColours X).map_comp _ _).symm.trans ?_
  refine ((congrArg (underlyingToColours X).map (hcounit M)).trans
    ((underlyingToColours X).map_comp _ _)).trans ?_
  exact congrArg₂ (· ≫ ·) (he _).symm n₁.symm

/-- **Base change in homotopy categories.** -/
theorem isIso_exchangeMap
    (hbc : IsExchangeEquivalence adj₁ adjQ (underlyingFunctor hg) (underlyingFunctor hp₁) α)
    {Γ : Colours (isOperatorCategory_homotopyIndex X₁) ⥤
      Colours (isOperatorCategory_homotopyIndex Y)}
    (adjC : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
      (ofSymMon hf) ⊣ Γ)
    {Ψ : Colours (isOperatorCategory_homotopyIndex X) ⥤
      Colours (isOperatorCategory_homotopyIndex X₂)}
    (adjD : colourFunctor (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
      (ofSymMon hp₂) ⊣ Ψ)
    (e : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₂)
          (ofSymMon hg) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₂) ⟶
        colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
          (ofSymMon hf) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₁) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₁))
    (he : ∀ k, e.app (colourAt Y k) =
      (underlyingToColours X).map (HoCat.component α α₀ α₁ k))
    (A : Colours (isOperatorCategory_homotopyIndex X₁)) :
    IsIso (Adjunction.exchangeMap adjC adjD e A) := by
  obtain ⟨M, ⟨i⟩⟩ := exists_iso_colourAt A
  obtain ⟨d, d₀, d₁, hd, hiff⟩ :=
    exists_isExchangeMap_iff_isIso_exchangeMap hf hg hp₁ hp₂ α α₀ α₁ adj₁ adjQ adjC adjD e he
  obtain ⟨d', hd', hinv⟩ := hbc
  have := (hiff M).1 ((TwoCells.isInvertibleTransformation_iff_isIso
    (f := G₁ ≫ underlyingFunctor hg) (g := underlyingFunctor hp₁ ≫ Q₂) d d₀ d₁).1
      ((Adjunction.isInvertibleTransformation_iff_of_isExchangeMap hd' hd).1 hinv) M)
  exact Adjunction.isIso_exchangeMap_of_iso adjC adjD e i

end Operators

end InfinityCat
