import Canon.InfinityCat.Conservative
import Canon.InfinityCat.ExchangeEquivalence
import Canon.Lemmas.InfinityCat.Operators.BaseChangeClass
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction
import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Base change in a commutative square of symmetric monoidal functors

Let `f : Y ⟶ X₁`, `g : Y ⟶ X₂`, `p₁ : X₁ ⟶ X` and `p₂ : X₂ ⟶ X` be symmetric monoidal functors
with `f ≫ p₁ = g ≫ p₂`, whose functors of underlying infinity-categories have right adjoints,
such as the pullbacks along the maps of a cartesian square of stacks.  If the right adjoint of
`g` is conservative and `f`, `g` and `p₁` satisfy the projection formula, then the exchange map
from the right adjoint of `f` to that of `p₂` is invertible as soon as the one from the right
adjoint of `g` to that of `p₁` is invertible at a unit object.

See more: Ben-Zvi, Francis and Nadler, proof of Proposition 3.10.

## Main results

* `InfinityCat.Operators.exists_strictColourSquare`: the monoidal square of homotopy categories;
* `InfinityCat.Operators.isExchangeEquivalence_of_projectionFormula`: base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace HoCat

variable {C D : SSet.QCat.{u}}

/-- The components of a constant homotopy between equal maps are identifications of objects. -/
theorem component_fst_eqToHom {f g : C ⟶ D} (h : f = g)
    (h₀ : ι₀ ≫ fst C.obj Δ[1] ≫ f.hom = f.hom) (h₁ : ι₁ ≫ fst C.obj Δ[1] ≫ f.hom = g.hom)
    (k : C.obj _⦋0⦌) :
    component (f := f) (g := g) (fst C.obj Δ[1] ≫ f.hom) h₀ h₁ k =
      eqToHom (congrArg (fun w : C ⟶ D =>
        Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj) (w.hom.app _ k)) h) := by
  subst h
  exact component_fst f k

end HoCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {Y X₁ X₂ X : SymmetricMonoidalInfinityCategory.{u}} {f : Y.total ⟶ X₁.total}
  (hf : IsSymmetricMonoidalFunctor Y X₁ f) {g : Y.total ⟶ X₂.total}
  (hg : IsSymmetricMonoidalFunctor Y X₂ g) {p₁ : X₁.total ⟶ X.total}
  (hp₁ : IsSymmetricMonoidalFunctor X₁ X p₁) {p₂ : X₂.total ⟶ X.total}
  (hp₂ : IsSymmetricMonoidalFunctor X₂ X p₂)

/-- A commutative square of symmetric monoidal functors has a commutative square of functors of
underlying infinity-categories. -/
theorem underlyingFunctor_square (hsq : g ≫ p₂ = f ≫ p₁) :
    underlyingFunctor hg ≫ underlyingFunctor hp₂ =
      underlyingFunctor hf ≫ underlyingFunctor hp₁ := by
  refine ObjectProperty.hom_ext _ ?_
  rw [← cancel_mono (underlying X.proj).ι]
  change (underlyingMap g hg.1 ≫ underlyingMap p₂ hp₂.1) ≫ (underlying X.proj).ι =
    (underlyingMap f hf.1 ≫ underlyingMap p₁ hp₁.1) ≫ (underlying X.proj).ι
  simp only [Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc, hsq]

/-- The maps of categories of operators of a commutative square compose equally. -/
theorem ofSymMon_square (hsq : g ≫ p₂ = f ≫ p₁) :
    (ofSymMon hg).comp (ofSymMon hp₂) = (ofSymMon hf).comp (ofSymMon hp₁) :=
  OperatorMap.ext' ((mapHomotopyCategory_congr_comp (h := f ≫ p₁) hsq).trans
    (mapHomotopyCategory_congr_comp (f := f) (g := p₁) rfl).symm)

/-- **The square of homotopy categories of a commutative square** is filled by a monoidal
isomorphism, whose components are identifications of objects. -/
theorem exists_strictColourSquare (hsq : g ≫ p₂ = f ≫ p₁) :
    ∃ e : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₂)
          (ofSymMon hg) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₂) ≅
        colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₁)
          (ofSymMon hf) ⋙
        colourFunctor (isOperatorCategory_homotopyIndex X₁) (isOperatorCategory_homotopyIndex X)
          (ofSymMon hp₁),
      NatTrans.IsMonoidal e.hom ∧ ∀ A, ∃ h, e.hom.app A = eqToHom h := by
  let e := (colourFunctorComp (isOperatorCategory_homotopyIndex Y)
      (isOperatorCategory_homotopyIndex X₂) (isOperatorCategory_homotopyIndex X)
      (ofSymMon hg) (ofSymMon hp₂)).symm ≪≫
    colourFunctorCongr (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X)
      (ofSymMon_square hf hg hp₁ hp₂ hsq) ≪≫
    colourFunctorComp (isOperatorCategory_homotopyIndex Y)
      (isOperatorCategory_homotopyIndex X₁) (isOperatorCategory_homotopyIndex X)
      (ofSymMon hf) (ofSymMon hp₁)
  refine ⟨e, ?_, fun A => ⟨congrArg
    (fun S => (colourFunctor (isOperatorCategory_homotopyIndex Y)
      (isOperatorCategory_homotopyIndex X) S).obj A) (ofSymMon_square hf hg hp₁ hp₂ hsq), ?_⟩⟩
  · dsimp only [e, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  exact ((Category.id_comp _).trans (Category.comp_id _)).trans (colourFunctorCongr_app _ _ _ A)

variable {G₁ : underlyingQCat X₁ ⟶ underlyingQCat Y}
  (adjf : InfinityCat.Adjunction (underlyingFunctor hf) G₁)
  {G₂ : underlyingQCat X₂ ⟶ underlyingQCat Y}
  (adjg : InfinityCat.Adjunction (underlyingFunctor hg) G₂)
  {Q₁ : underlyingQCat X ⟶ underlyingQCat X₁}
  (adjp₁ : InfinityCat.Adjunction (underlyingFunctor hp₁) Q₁)
  {Q₂ : underlyingQCat X ⟶ underlyingQCat X₂}
  (adjp₂ : InfinityCat.Adjunction (underlyingFunctor hp₂) Q₂)

/-- The right adjoint on colours of a functor with conservative right adjoint reflects
isomorphisms. -/
theorem reflectsIsomorphisms_rightAdjoint_colourFunctor (adjg : InfinityCat.Adjunction (underlyingFunctor hg) G₂) (hc : IsConservative G₂.hom)
    {Γ : Colours (isOperatorCategory_homotopyIndex X₂) ⥤ Colours (isOperatorCategory_homotopyIndex Y)}
    (adjC : colourFunctor (isOperatorCategory_homotopyIndex Y) (isOperatorCategory_homotopyIndex X₂)
      (ofSymMon hg) ⊣ Γ) :
    Γ.ReflectsIsomorphisms := by
  have : (HoCat.functor G₂).ReflectsIsomorphisms := by
    refine ⟨fun {a b} m hm => ?_⟩
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
    obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq m
    exact (isInvertibleEdge_iff_isIso_class c).1
      (hc c ((isInvertibleEdge_iff_isIso_class (c.map G₂.hom)).2 hm))
  let adjH := Adjunction.homotopyCategoryAdjunction adjg
  let i := CategoryTheory.Adjunction.rightAdjointUniq
    ((underlyingToColours Y).asEquivalence.toAdjunction.comp adjC)
    ((adjH.comp (underlyingToColours X₂).asEquivalence.toAdjunction).ofNatIsoLeft
      (underlyingToColoursIso hg).symm)
  have : ((underlyingToColours X₂).asEquivalence.inverse ⋙
      HoCat.functor G₂).ReflectsIsomorphisms := inferInstance
  have : (Γ ⋙ (underlyingToColours Y).asEquivalence.inverse).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_iso i.symm
  exact reflectsIsomorphisms_of_comp Γ (underlyingToColours Y).asEquivalence.inverse

/-- **Base change.**  The exchange map from the right adjoint of `f` to that of `p₂` is invertible
if the right adjoint of `g` is conservative, the projection formula holds for `f`, `g` and `p₁`,
and the other exchange map is invertible at a unit object. -/
theorem isExchangeEquivalence_of_projectionFormula (hsq : g ≫ p₂ = f ≫ p₁)
    (hpf : SatisfiesProjectionFormula hf adjf) (hpg : SatisfiesProjectionFormula hg adjg)
    (hpp : SatisfiesProjectionFormula hp₁ adjp₁) (hc : IsConservative G₂.hom)
    {d : (underlyingQCat X₂).obj ⊗ Δ[1] ⟶ (underlyingQCat X₁).obj}
    (hd : IsExchangeMap adjg adjp₁ (underlyingFunctor hf) (underlyingFunctor hp₂)
      (fst _ Δ[1] ≫ (underlyingFunctor hf ≫ underlyingFunctor hp₁).hom) d)
    {e₀ : (underlyingQCat X₂).obj _⦋0⦌} (he₀ : X₂.IsUnitObject e₀)
    (hd₀ : IsInvertibleEdge (TwoCells.componentEdge (f := G₂ ≫ underlyingFunctor hf)
      (g := underlyingFunctor hp₂ ≫ Q₁) d hd.2.2.1 hd.2.2.2.1 e₀)) :
    IsExchangeEquivalence adjf adjp₂ (underlyingFunctor hg) (underlyingFunctor hp₁)
      (fst _ Δ[1] ≫ (underlyingFunctor hg ≫ underlyingFunctor hp₂).hom) := by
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
  -- the transposed square at the unit
  obtain ⟨j⟩ := nonempty_objColour_iso_unit he₀
  obtain ⟨d', d₀', d₁', hd', hiff'⟩ :=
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
        (Adjunction.twoCell_eq_of_isExchangeMap hd hd') e₀]
      exact (isInvertibleEdge_iff_isIso_class _).1 hd₀
  have : IsIso (Adjunction.exchangeMap adjG adjP₁ e.inv (𝟙_ _)) :=
    Adjunction.isIso_exchangeMap_of_iso adjG adjP₁ e.inv j
  have := reflectsIsomorphisms_rightAdjoint_colourFunctor hg adjg hc adjG
  obtain ⟨d'', d₀'', d₁'', hd'', hiff⟩ :=
    exists_isExchangeMap_iff_isIso_exchangeMap hf hg hp₁ hp₂
      (fst _ Δ[1] ≫ (underlyingFunctor hg ≫ underlyingFunctor hp₂).hom) (ι₀_fst_assoc _ _)
      ((ι₁_fst_assoc _ _).trans (congrArg (·.hom) hu)) adjf adjp₂ adjF adjP₂ e.hom
      fun k => by
        obtain ⟨h, hh⟩ := he (colourAt Y k)
        rw [hh, HoCat.component_fst_eqToHom hu, eqToHom_map]
        rfl
  refine ⟨d'', hd'', (TwoCells.isInvertibleTransformation_iff_isIso
    (f := G₁ ≫ underlyingFunctor hg) (g := underlyingFunctor hp₁ ≫ Q₂) d'' d₀'' d₁'').2
      fun M => (hiff M).2 ?_⟩
  have := isIso_projectionMap hg adjg hpg adjG
  have := isIso_projectionMapRight hf adjf hpf adjF
  have := isIso_projectionMap hp₁ adjp₁ hpp adjP₁
  exact CategoryTheory.Adjunction.isIso_exchangeMap adjF adjP₂ adjG adjP₁ e (colourAt X₁ M)

end Operators

end InfinityCat
