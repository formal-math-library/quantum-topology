import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeUnit
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange

/-!
# Base change at the unit for symmetric monoidal infinity-categories

In a commutative square of symmetric monoidal functors with right adjoints, as the pullbacks
along the maps of a product with an affine, the exchange map at a unit object is invertible when
the right adjoint of the base is conservative and satisfies the projection formula, the
transposed exchange map at a unit is invertible, and one projection map of the other side is. So
the image of the sections of the unit are the sections of the image of the unit.

## Main results

* `InfinityCat.Operators.exists_isExchangeMap_unit`: base change at the unit;
* `InfinityCat.Operators.bijective_map_comp_counit_unit`: the universal map that it gives.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {Y X₁ X₂ X : SymmetricMonoidalInfinityCategory.{u}} {f : Y.total ⟶ X₁.total}
  (hf : IsSymmetricMonoidalFunctor Y X₁ f) {g : Y.total ⟶ X₂.total}
  (hg : IsSymmetricMonoidalFunctor Y X₂ g) {p₁ : X₁.total ⟶ X.total}
  (hp₁ : IsSymmetricMonoidalFunctor X₁ X p₁) {p₂ : X₂.total ⟶ X.total}
  (hp₂ : IsSymmetricMonoidalFunctor X₂ X p₂)
  {G₁ : underlyingQCat X₁ ⟶ underlyingQCat Y}
  (adjf : InfinityCat.Adjunction (underlyingFunctor hf) G₁)
  {G₂ : underlyingQCat X₂ ⟶ underlyingQCat Y}
  (adjg : InfinityCat.Adjunction (underlyingFunctor hg) G₂)
  {Q₁ : underlyingQCat X ⟶ underlyingQCat X₁}
  (adjp₁ : InfinityCat.Adjunction (underlyingFunctor hp₁) Q₁)
  {Q₂ : underlyingQCat X ⟶ underlyingQCat X₂}
  (adjp₂ : InfinityCat.Adjunction (underlyingFunctor hp₂) Q₂)

/-- **Base change at the unit.**  The exchange map from the right adjoint of `f` to that of `p₂`
is invertible at a unit object if the right adjoint of `g` is conservative and satisfies the
projection formula, the other exchange map is invertible at a unit object, and so is the
projection map of `f` at the value there of the right adjoint of `g`. -/
theorem exists_isExchangeMap_unit (hsq : g ≫ p₂ = f ≫ p₁)
    (hpg : SatisfiesProjectionFormula hg adjg) (hc : IsConservative G₂.hom)
    {d : (underlyingQCat X₂).obj ⊗ Δ[1] ⟶ (underlyingQCat X₁).obj}
    (hd : IsExchangeMap adjg adjp₁ (underlyingFunctor hf) (underlyingFunctor hp₂)
      (fst _ Δ[1] ≫ (underlyingFunctor hf ≫ underlyingFunctor hp₁).hom) d)
    {e₀ : (underlyingQCat X₂).obj _⦋0⦌} (he₀ : X₂.IsUnitObject e₀)
    (hd₀ : IsInvertibleEdge (TwoCells.componentEdge (f := G₂ ≫ underlyingFunctor hf)
      (g := underlyingFunctor hp₂ ≫ Q₁) d hd.2.2.1 hd.2.2.2.1 e₀))
    (hproj : ∀ {Γ : Colours (isOperatorCategory_homotopyIndex X₁) ⥤
        Colours (isOperatorCategory_homotopyIndex Y)}
      (adjC : colourFunctor (isOperatorCategory_homotopyIndex Y)
        (isOperatorCategory_homotopyIndex X₁) (ofSymMon hf) ⊣ Γ),
      IsIso (adjC.projectionMapRight (𝟙_ _) (colourAt Y (G₂.hom.app _ e₀))))
    {o : (underlyingQCat X₁).obj _⦋0⦌} (ho : X₁.IsUnitObject o) :
    ∃ (d' : (underlyingQCat X₁).obj ⊗ Δ[1] ⟶ (underlyingQCat X₂).obj)
      (d₀ : ι₀ ≫ d' = (G₁ ≫ underlyingFunctor hg).hom)
      (d₁ : ι₁ ≫ d' = (underlyingFunctor hp₁ ≫ Q₂).hom),
      IsExchangeMap adjf adjp₂ (underlyingFunctor hg) (underlyingFunctor hp₁)
        (fst _ Δ[1] ≫ (underlyingFunctor hg ≫ underlyingFunctor hp₂).hom) d' ∧
      IsInvertibleEdge (TwoCells.componentEdge (f := G₁ ≫ underlyingFunctor hg)
        (g := underlyingFunctor hp₁ ≫ Q₂) d' d₀ d₁ o) := by
  have hu := underlyingFunctor_square hf hg hp₁ hp₂ hsq
  have := isLeftAdjoint_colourFunctor hf adjf
  have := isLeftAdjoint_colourFunctor hg adjg
  have := isLeftAdjoint_colourFunctor hp₁ adjp₁
  have := isLeftAdjoint_colourFunctor hp₂ adjp₂
  let adjF := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourFunctor
    (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁) (ofSymMon hf))
  let adjG := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourFunctor
    (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₂) (ofSymMon hg))
  let adjP₁ := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourFunctor
    (isOperatorCategory_homotopyIndex X₁) (isOperatorCategory_homotopyIndex X) (ofSymMon hp₁))
  let adjP₂ := CategoryTheory.Adjunction.ofIsLeftAdjoint (colourFunctor
    (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X) (ofSymMon hp₂))
  obtain ⟨e, hmon, he⟩ := exists_strictColourSquare hf hg hp₁ hp₂ hsq
  obtain ⟨e', -, he'⟩ := exists_strictColourSquare hg hf hp₂ hp₁ hsq.symm
  have hee : e' = e.symm := by
    ext A
    obtain ⟨h, hh⟩ := he A
    obtain ⟨h', hh'⟩ := he' A
    rw [hh', Iso.symm_hom, ← IsIso.Iso.inv_hom, NatIso.isIso_inv_app]
    simp [hh]
  obtain ⟨j⟩ := nonempty_objColour_iso_unit he₀
  obtain ⟨t, t₀, t₁, ht, hiff'⟩ :=
    exists_isExchangeMap_iff_isIso_exchangeMap hg hf hp₂ hp₁
      (fst _ Δ[1] ≫ (underlyingFunctor hf ≫ underlyingFunctor hp₁).hom) (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu.symm)) adjg adjp₁ adjG adjP₁ e'.hom
      fun k => by
        obtain ⟨h, hh⟩ := he' (colourAt Y k)
        rw [hh, HoCat.component_fst_eqToHom hu.symm, eqToHom_map]
        rfl
  have h₀ : IsIso (Adjunction.exchangeMap adjG adjP₁ e.inv (colourAt X₂ e₀)) := by
    have h := (hiff' e₀).1 ?_
    · rwa [hee] at h
    · rw [← TwoCells.component_eq_of_twoCell_eq
        (Adjunction.twoCell_eq_of_isExchangeMap hd ht) e₀]
      exact (isInvertibleEdge_iff_isIso_class _).1 hd₀
  have : IsIso (Adjunction.exchangeMap adjG adjP₁ e.inv (𝟙_ _)) :=
    Adjunction.isIso_exchangeMap_of_iso adjG adjP₁ e.inv j
  have := reflectsIsomorphisms_rightAdjoint_colourFunctor hg adjg hc adjG
  -- The value of the right adjoint of the base at the unit is the value at the given unit object.
  let x₀ := adjG.homEquiv _ _ (colourCounit hg adjg e₀)
  have : IsIso x₀ := by
    refine isIso_of_yoneda_map_bijective _ fun V => ?_
    refine (Function.Bijective.of_comp_iff' (adjG.homEquiv _ _).symm.bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun x => ?_)).mp
      (bijective_colourCounit hg adjg e₀ V)
    simp [x₀, CategoryTheory.Adjunction.homEquiv_naturality_left_symm]
  have := hproj adjF
  have : IsIso (adjF.projectionMapRight (𝟙_ _) ((colourFunctor (isOperatorCategory_homotopyIndex Y)
      (isOperatorCategory_homotopyIndex X₂) (ofSymMon hg)).rightAdjoint.obj (𝟙_ _))) :=
    adjF.isIso_projectionMapRight_congr (Iso.refl _) (asIso x₀ ≪≫ Functor.mapIso _ j)
  obtain ⟨d', d₀, d₁, hd', hiff⟩ :=
    exists_isExchangeMap_iff_isIso_exchangeMap hf hg hp₁ hp₂
      (fst _ Δ[1] ≫ (underlyingFunctor hg ≫ underlyingFunctor hp₂).hom) (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu)) adjf adjp₂ adjF adjP₂ e.hom
      fun k => by
        obtain ⟨h, hh⟩ := he (colourAt Y k)
        rw [hh, HoCat.component_fst_eqToHom hu, eqToHom_map]
        rfl
  refine ⟨d', d₀, d₁, hd', (isInvertibleEdge_iff_isIso_class _).2 ((hiff o).2 ?_)⟩
  have := isIso_projectionMap hg adjg hpg adjG
  have := CategoryTheory.Adjunction.isIso_exchangeMap_unit adjF adjP₂ adjG adjP₁ e
  obtain ⟨jo⟩ := nonempty_objColour_iso_unit ho
  exact Adjunction.isIso_exchangeMap_of_iso adjF adjP₂ e.hom jo.symm

/-- An invertible exchange map at `M` makes the image of the value of the right adjoint of `f` at
`M` universal among the maps to the image of `M`, by the image of a map followed by the image of
the counit. -/
theorem bijective_map_comp_counit_unit (hsq : g ≫ p₂ = f ≫ p₁)
    {d : (underlyingQCat X₁).obj ⊗ Δ[1] ⟶ (underlyingQCat X₂).obj}
    (d₀ : ι₀ ≫ d = (G₁ ≫ underlyingFunctor hg).hom)
    (d₁ : ι₁ ≫ d = (underlyingFunctor hp₁ ≫ Q₂).hom)
    (hd : IsExchangeMap adjf adjp₂ (underlyingFunctor hg) (underlyingFunctor hp₁)
      (fst _ Δ[1] ≫ (underlyingFunctor hg ≫ underlyingFunctor hp₂).hom) d)
    {M : (underlyingQCat X₁).obj _⦋0⦌}
    (hM : IsInvertibleEdge (TwoCells.componentEdge (f := G₁ ≫ underlyingFunctor hg)
      (g := underlyingFunctor hp₁ ≫ Q₂) d d₀ d₁ M))
    (T : ((truncation 2).obj (underlyingQCat X₂).obj).HomotopyCategory) :
    Function.Bijective fun x : T ⟶ Truncated.HomotopyCategory.mk
        ((underlyingFunctor hg).hom.app _ (G₁.hom.app _ M)) =>
      (HoCat.functor (underlyingFunctor hp₂)).map x ≫
        eqToHom (congrArg (fun w : underlyingQCat Y ⟶ underlyingQCat X =>
          Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlyingQCat X).obj)
            (w.hom.app _ (G₁.hom.app _ M))) (underlyingFunctor_square hf hg hp₁ hp₂ hsq)) ≫
        (HoCat.functor (underlyingFunctor hp₁)).map
          (adjf.homotopyCategoryAdjunction.counit.app (Truncated.HomotopyCategory.mk M)) := by
  have hu := underlyingFunctor_square hf hg hp₁ hp₂ hsq
  obtain ⟨d', d₀', d₁', hd', hc⟩ :=
    Adjunction.exists_isExchangeMap_component adjf adjp₂ (underlyingFunctor hg)
      (underlyingFunctor hp₁) (fst _ Δ[1] ≫ (underlyingFunctor hg ≫ underlyingFunctor hp₂).hom)
      (ι₀_fst_assoc _ _) ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu))
  have : IsIso (HoCat.component (f := G₁ ≫ underlyingFunctor hg)
      (g := underlyingFunctor hp₁ ≫ Q₂) d' d₀' d₁' M) := by
    rw [← TwoCells.component_eq_of_twoCell_eq
      (Adjunction.twoCell_eq_of_isExchangeMap hd hd') M]
    exact (isInvertibleEdge_iff_isIso_class _).1 hM
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    ((asIso (HoCat.component (f := G₁ ≫ underlyingFunctor hg)
      (g := underlyingFunctor hp₁ ≫ Q₂) d' d₀' d₁' M)).homToEquiv.trans
        (adjp₂.homotopyCategoryAdjunction.homEquiv T (Truncated.HomotopyCategory.mk
          ((underlyingFunctor hp₁).hom.app _ M))).symm).bijective
  refine Eq.trans ?_ (congrArg
    (fun z => (HoCat.functor (underlyingFunctor hp₂)).map x ≫ z ≫ _)
    (HoCat.component_fst_eqToHom hu (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu)) (G₁.hom.app _ M)))
  refine (adjp₂.homotopyCategoryAdjunction.homEquiv_counit T _ _).trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (_ ≫ ·) (hc M)

end Operators

end InfinityCat
