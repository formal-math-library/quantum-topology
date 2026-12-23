import Canon.Lemmas.CategoryTheory.Adjunction.ExchangeEquivalence
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Operators.BaseChangeClass
import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp

/-!
# Squares of functors of homotopy categories

Composition of symmetric monoidal functors gives composition of their monoidal functors of
homotopy categories, so a commutative square gives an isomorphism whose components are
identities.  Such a square has invertible exchange maps if it is the square of an invertible
transformation that has them, followed by an equivalence of one of its corners.

## Main definitions

* `InfinityCat.Operators.colourMap`: the functor of homotopy categories of a symmetric monoidal
  functor.
* `InfinityCat.Operators.colourStrictSquare`: the isomorphism of a commutative square.

## Main results

* `InfinityCat.Operators.isEquivalence_colourMap`
* `InfinityCat.Operators.isIso_exchangeMap_of_sourceEquivalence`
* `InfinityCat.Operators.isIso_exchangeMap_of_targetEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D E D' : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  {g : D.total ⟶ E.total} (hf : IsSymmetricMonoidalFunctor C D f)
  (hg : IsSymmetricMonoidalFunctor D E g)

/-- The functor of homotopy categories of colours of a symmetric monoidal functor. -/
noncomputable abbrev colourMap :
    Colours (isOperatorCategory_homotopyIndex C) ⥤ Colours (isOperatorCategory_homotopyIndex D) :=
  colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
    (ofSymMon hf)

/-- The map of categories of operators of a composite. -/
theorem ofSymMon_comp {h : C.total ⟶ E.total} (hh : IsSymmetricMonoidalFunctor C E h)
    (e : f ≫ g = h) : (ofSymMon hf).comp (ofSymMon hg) = ofSymMon hh := by
  subst e
  exact OperatorMap.ext' (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)).symm

/-- The functor of underlying infinity-categories of a composite. -/
theorem underlyingFunctor_comp {h : C.total ⟶ E.total} (hh : IsSymmetricMonoidalFunctor C E h)
    (e : f ≫ g = h) :
    (underlyingFunctor hf ≫ underlyingFunctor hg).hom = (underlyingFunctor hh).hom := by
  rw [← cancel_mono (underlying E.proj).ι]
  change (underlyingMap f hf.1 ≫ underlyingMap g hg.1) ≫ _ = underlyingMap h hh.1 ≫ _
  rw [Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc, underlyingMap_ι, e]

/-- The functor of homotopy categories of a composite. -/
noncomputable def colourMapComp {h : C.total ⟶ E.total} (hh : IsSymmetricMonoidalFunctor C E h)
    (e : f ≫ g = h) : colourMap hf ⋙ colourMap hg ≅ colourMap hh :=
  (colourFunctorComp _ _ _ _ _).symm ≪≫ colourFunctorCongr _ _ (ofSymMon_comp hf hg hh e)

/-- The components of the isomorphism of a composite are identities. -/
theorem colourMapComp_app (hh : IsSymmetricMonoidalFunctor C E (f ≫ g))
    (x : Colours (isOperatorCategory_homotopyIndex C)) :
    (colourMapComp hf hg hh rfl).hom.app x = 𝟙 ((colourMap hh).obj x) := by
  unfold colourMapComp
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, colourFunctorCongr_app]
  exact (Category.id_comp _)

/-- The inverse components of the isomorphism of a composite are identities. -/
theorem colourMapComp_inv_app (hh : IsSymmetricMonoidalFunctor C E (f ≫ g))
    (x : Colours (isOperatorCategory_homotopyIndex C)) :
    (colourMapComp hf hg hh rfl).inv.app x = 𝟙 ((colourMap hh).obj x) := by
  have h := (colourMapComp hf hg hh rfl).inv_hom_id_app x
  rw [colourMapComp_app hf hg hh x] at h
  exact (Category.comp_id _).symm.trans h

variable {f' : C.total ⟶ D'.total} {g' : D'.total ⟶ E.total}
  (hf' : IsSymmetricMonoidalFunctor C D' f') (hg' : IsSymmetricMonoidalFunctor D' E g')

/-- A commutative square of symmetric monoidal functors commutes on homotopy categories. -/
noncomputable def colourStrictSquare (w : f ≫ g = f' ≫ g') :
    colourMap hf ⋙ colourMap hg ≅ colourMap hf' ⋙ colourMap hg' :=
  have h : IsSymmetricMonoidalFunctor C E (f ≫ g) :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hg.1).trans hf.1),
      fun e he => hg.2 _ (hf.2 e he)⟩
  colourMapComp hf hg h rfl ≪≫ (colourMapComp hf' hg' h w.symm).symm

/-- The components of the isomorphism of a commutative square are identities. -/
theorem colourStrictSquare_app (w : f ≫ g = f' ≫ g')
    (x : Colours (isOperatorCategory_homotopyIndex C))
    (p : (colourMap hf ⋙ colourMap hg).obj x = (colourMap hf' ⋙ colourMap hg').obj x) :
    (colourStrictSquare hf hg hf' hg' w).hom.app x = eqToHom p := by
  unfold colourStrictSquare colourMapComp
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    colourFunctorCongr_app]
  dsimp [colourFunctorCongr, colourFunctorComp]
  erw [Category.id_comp, Category.comp_id]
  exact eqToHom_app _ _

/-- The inverse of the isomorphism of a commutative square is that of the square read the other
way. -/
theorem colourStrictSquare_inv (w : f ≫ g = f' ≫ g') :
    (colourStrictSquare hf hg hf' hg' w).inv = (colourStrictSquare hf' hg' hf hg w.symm).hom := by
  ext x
  have p : (colourMap hf ⋙ colourMap hg).obj x = (colourMap hf' ⋙ colourMap hg').obj x :=
    Subtype.ext (congrArg (fun φ : C.total ⟶ E.total =>
      (Truncated.mapHomotopyCategory ((truncation 2).map φ)).obj x.1) w)
  rw [← cancel_epi ((colourStrictSquare hf hg hf' hg' w).hom.app x), Iso.hom_inv_id_app,
    colourStrictSquare_app hf hg hf' hg' w x p,
    colourStrictSquare_app hf' hg' hf hg w.symm x p.symm, eqToHom_trans, eqToHom_refl]

/-- An equivalence of underlying infinity-categories gives one of homotopy categories. -/
theorem isEquivalence_colourMap (h : InfinityCat.IsEquivalence (underlyingMap f hf.1)) :
    (colourMap hf).IsEquivalence := by
  have : (HoCat.functor (underlyingFunctor hf)).IsEquivalence := isEquivalence_hoFunctor_map h
  have : (underlyingToColours C ⋙ colourMap hf).IsEquivalence :=
    Functor.isEquivalence_of_iso (underlyingToColoursIso hf).symm
  exact Functor.isEquivalence_of_comp_left (underlyingToColours C) (colourMap hf)

/-- An invertible transformation of the functors of underlying infinity-categories gives an
isomorphism of the functors of homotopy categories, with the classes of the components as
components. -/
theorem exists_colourIso {f₁ : C.total ⟶ D.total} (hf₁ : IsSymmetricMonoidalFunctor C D f₁)
    (α : (underlyingQCat C).obj ⊗ Δ[1] ⟶ (underlyingQCat D).obj)
    (α₀ : ι₀ ≫ α = (underlyingFunctor hf).hom) (α₁ : ι₁ ≫ α = (underlyingFunctor hf₁).hom)
    (hα : IsInvertibleTransformation α) :
    ∃ e : colourMap hf ≅ colourMap hf₁, ∀ k,
      e.hom.app (colourAt C k) = (underlyingToColours D).map (HoCat.component α α₀ α₁ k) := by
  let t := TwoCells.homotopyNatTrans α α₀ α₁
  have : IsIso t := by
    refine NatTrans.isIso_iff_isIso_app t |>.2 fun K => ?_
    obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective K
    exact (TwoCells.isInvertibleTransformation_iff_isIso α α₀ α₁).1 hα k
  let i := underlyingToColoursIso hf ≪≫ Functor.isoWhiskerRight (asIso t) (underlyingToColours D) ≪≫
    (underlyingToColoursIso hf₁).symm
  refine ⟨((Functor.whiskeringLeft _ _ _).obj (underlyingToColours C)).preimageIso i, fun k => ?_⟩
  refine (congr_app (Functor.map_preimage ((Functor.whiskeringLeft _ _ _).obj
    (underlyingToColours C)) i.hom) (Truncated.HomotopyCategory.mk k)).trans ?_
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Transformations between functors out of a homotopy category of colours agree if they agree at
the colours of objects. -/
theorem natTrans_ext_colourAt {T : Type*} [Category T]
    {F F' : Colours (isOperatorCategory_homotopyIndex C) ⥤ T} {s t : F ⟶ F'}
    (h : ∀ k, s.app (colourAt C k) = t.app (colourAt C k)) : s = t := by
  ext A
  obtain ⟨k, ⟨i⟩⟩ := exists_iso_colourAt A
  rw [← cancel_epi (F.map i.hom), s.naturality, t.naturality, h]

/-- A functor carries the class of a component to that of the component of the composite. -/
theorem colourMap_map_component {K : SSet.QCat.{u}} (α : K.obj ⊗ Δ[1] ⟶ (underlyingQCat D).obj)
    {F F₁ : K ⟶ underlyingQCat D} (α₀ : ι₀ ≫ α = F.hom) (α₁ : ι₁ ≫ α = F₁.hom)
    {G G₁ : K ⟶ underlyingQCat E} (h₀ : ι₀ ≫ α ≫ (underlyingFunctor hg).hom = G.hom)
    (h₁ : ι₁ ≫ α ≫ (underlyingFunctor hg).hom = G₁.hom) (k : K.obj _⦋0⦌)
    (p₀ : (colourMap hg).obj (colourAt D (F.hom.app _ k)) = colourAt E (G.hom.app _ k))
    (p₁ : colourAt E (G₁.hom.app _ k) = (colourMap hg).obj (colourAt D (F₁.hom.app _ k))) :
    (colourMap hg).map ((underlyingToColours D).map (HoCat.component α α₀ α₁ k)) =
      eqToHom p₀ ≫ (underlyingToColours E).map
        (HoCat.component (α ≫ (underlyingFunctor hg).hom) h₀ h₁ k) ≫ eqToHom p₁ := by
  have q₀ : G.hom.app _ k = (underlyingFunctor hg).hom.app _ (F.hom.app _ k) := by
    rw [← h₀, ← α₀]; rfl
  have q₁ : (underlyingFunctor hg).hom.app _ (F₁.hom.app _ k) = G₁.hom.app _ k := by
    rw [← h₁, ← α₁]; rfl
  refine ((Category.comp_id _).symm.trans (((underlyingToColoursIso hg).hom.naturality _).trans
    (Category.id_comp _))).trans ?_
  change (underlyingToColours E).map (Truncated.HomotopyCategory.homMk
    ((TwoCells.componentEdge α α₀ α₁ k).map (underlyingFunctor hg).hom).toTruncated) = _
  rw [← TwoCells.eqToHom_homMk_eqToHom
    (TwoCells.componentEdge (α ≫ (underlyingFunctor hg).hom) h₀ h₁ k).toTruncated
    ((TwoCells.componentEdge α α₀ α₁ k).map (underlyingFunctor hg).hom).toTruncated rfl
    (congrArg _ q₀.symm) (congrArg _ q₁.symm)]
  simp [eqToHom_map]
  rfl

section

variable {Y X₁ X₂ X₂' X : SymmetricMonoidalInfinityCategory.{u}}
  {a : Y.total ⟶ X₁.total} (ha : IsSymmetricMonoidalFunctor Y X₁ a)
  {b : Y.total ⟶ X₂'.total} (hb : IsSymmetricMonoidalFunctor Y X₂' b)
  {b₀ : Y.total ⟶ X₂.total} (hb₀ : IsSymmetricMonoidalFunctor Y X₂ b₀)
  {π : X₂.total ⟶ X₂'.total} (hπ : IsSymmetricMonoidalFunctor X₂ X₂' π)
  {p₁ : X₁.total ⟶ X.total} (hp₁ : IsSymmetricMonoidalFunctor X₁ X p₁)
  {p₂ : X₂'.total ⟶ X.total} (hp₂ : IsSymmetricMonoidalFunctor X₂' X p₂)
  {q₀ : X₂.total ⟶ X.total} (hq₀ : IsSymmetricMonoidalFunctor X₂ X q₀) (hq : π ≫ p₂ = q₀)
  (w : a ≫ p₁ = b ≫ p₂)
  (β : (underlyingQCat Y).obj ⊗ Δ[1] ⟶ (underlyingQCat X₂').obj)
  (β₀ : ι₀ ≫ β = (underlyingFunctor hb).hom)
  (β₁ : ι₁ ≫ β = (underlyingFunctor hb₀ ≫ underlyingFunctor hπ).hom)

include hq β₀ β₁ in
/-- **Base change up to an equivalence of the source.**  If `b` is `b₀` followed by an
equivalence `π`, up to an invertible transformation `β`, and the square of `b₀` filled by `β`
followed by `p₂` has invertible exchange map, then the commutative square of `b` has invertible
exchange maps on homotopy categories. -/
theorem isIso_exchangeMap_of_sourceEquivalence (hβ : IsInvertibleTransformation β)
    (hπe : InfinityCat.IsEquivalence (underlyingMap π hπ.1))
    {G₀ : underlyingQCat X₂ ⟶ underlyingQCat Y}
    (adj₀ : InfinityCat.Adjunction (underlyingFunctor hb₀) G₀)
    {Q : underlyingQCat X ⟶ underlyingQCat X₁}
    (adjQ : InfinityCat.Adjunction (underlyingFunctor hp₁) Q)
    (hbc : IsExchangeEquivalence adj₀ adjQ (underlyingFunctor ha) (underlyingFunctor hq₀)
      (β ≫ (underlyingFunctor hp₂).hom))
    {Γ : Colours (isOperatorCategory_homotopyIndex X₂') ⥤
      Colours (isOperatorCategory_homotopyIndex Y)}
    (adjC : colourMap hb ⊣ Γ)
    {Ψ : Colours (isOperatorCategory_homotopyIndex X) ⥤
      Colours (isOperatorCategory_homotopyIndex X₁)}
    (adjD : colourMap hp₁ ⊣ Ψ) (A : Colours (isOperatorCategory_homotopyIndex X₂')) :
    IsIso (Adjunction.exchangeMap adjC adjD (colourStrictSquare ha hp₁ hb hp₂ w).hom A) := by
  have := isEquivalence_colourMap hπ hπe
  have := isLeftAdjoint_colourFunctor hb₀ adj₀
  let adjC₀ : colourMap hb₀ ⊣ (colourMap hb₀).rightAdjoint :=
    CategoryTheory.Adjunction.ofIsLeftAdjoint _
  have hb' : IsSymmetricMonoidalFunctor Y X₂' (b₀ ≫ π) :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (b₀ ≫ ·) hπ.1).trans hb₀.1),
      fun e he => hπ.2 _ (hb₀.2 e he)⟩
  have β₁' : ι₁ ≫ β = (underlyingFunctor hb').hom :=
    β₁.trans (underlyingFunctor_comp hb₀ hπ hb' rfl)
  obtain ⟨i, hi⟩ := exists_colourIso hb hb' β β₀ β₁' hβ
  let βc : colourMap hb ≅ colourMap hb₀ ⋙ colourMap hπ :=
    i ≪≫ (colourMapComp hb₀ hπ hb' rfl).symm
  let e := (colourStrictSquare ha hp₁ hb hp₂ w).hom
  let e₀ : colourMap ha ⋙ colourMap hp₁ ⟶ colourMap hb₀ ⋙ colourMap hπ ⋙ colourMap hp₂ :=
    e ≫ Functor.whiskerRight βc.hom (colourMap hp₂)
  let θ : colourMap hπ ⋙ colourMap hp₂ ≅ colourMap hq₀ := colourMapComp hπ hp₂ hq₀ hq
  refine Adjunction.isIso_exchangeMap_of_source_equivalence adjC adjD e adjC₀ βc e₀
    (fun _ => rfl) (fun A₀ => ?_) A
  refine (Adjunction.isIso_exchangeMap_iff_of_natIso adjC₀ adjD e₀ θ
    (e₀ ≫ Functor.whiskerLeft (colourMap hb₀) θ.hom) (fun _ => rfl) A₀).1 ?_
  have hw : IsSymmetricMonoidalFunctor Y X (a ≫ p₁) :=
    ⟨(Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hp₁.1).trans ha.1),
      fun e he => hp₁.2 _ (ha.2 e he)⟩
  have α₀ : ι₀ ≫ β ≫ (underlyingFunctor hp₂).hom =
      (underlyingFunctor ha ≫ underlyingFunctor hp₁).hom :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) β₀)).trans
      ((underlyingFunctor_comp hb hp₂ hw w.symm).trans (underlyingFunctor_comp ha hp₁ hw rfl).symm)
  have α₁ : ι₁ ≫ β ≫ (underlyingFunctor hp₂).hom =
      (underlyingFunctor hb₀ ≫ underlyingFunctor hq₀).hom :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) β₁)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (underlyingFunctor_comp hπ hp₂ hq₀ hq)))
  refine isIso_exchangeMap hb₀ ha hq₀ hp₁ _ α₀ α₁ adj₀ adjQ hbc adjC₀ adjD _ (fun k => ?_) A₀
  have hp : (colourMap ha ⋙ colourMap hp₁).obj (colourAt Y k) =
      (colourMap hb ⋙ colourMap hp₂).obj (colourAt Y k) :=
    Subtype.ext (congrArg (fun φ : Y.total ⟶ X.total =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj X.total) (φ.app _ k.1)) w)
  subst hq
  simp only [e₀, e, βc, θ, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.trans_hom, Iso.symm_hom, colourStrictSquare_app ha hp₁ hb hp₂ w _ hp,
    colourMapComp_app, colourMapComp_inv_app, hi]
  refine (Category.comp_id _).trans ?_
  erw [Category.comp_id]
  refine (congrArg (eqToHom hp ≫ ·)
    (colourMap_map_component hp₂ β β₀ β₁' α₀ α₁ k hp.symm rfl)).trans ?_
  exact (eqToHom_trans_assoc _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _))

end

section

variable {Y X₁ X₂ X' X : SymmetricMonoidalInfinityCategory.{u}}
  {a : Y.total ⟶ X₁.total} (ha : IsSymmetricMonoidalFunctor Y X₁ a)
  {b : Y.total ⟶ X₂.total} (hb : IsSymmetricMonoidalFunctor Y X₂ b)
  {p₁' : X₁.total ⟶ X'.total} (hp₁' : IsSymmetricMonoidalFunctor X₁ X' p₁')
  {p₂' : X₂.total ⟶ X'.total} (hp₂' : IsSymmetricMonoidalFunctor X₂ X' p₂')
  {ψ : X'.total ⟶ X.total} (hψ : IsSymmetricMonoidalFunctor X' X ψ)
  {p₁ : X₁.total ⟶ X.total} (hp₁ : IsSymmetricMonoidalFunctor X₁ X p₁) (hq₁ : p₁' ≫ ψ = p₁)
  {p₂ : X₂.total ⟶ X.total} (hp₂ : IsSymmetricMonoidalFunctor X₂ X p₂) (hq₂ : p₂' ≫ ψ = p₂)
  (w : b ≫ p₂ = a ≫ p₁)
  (α : (underlyingQCat Y).obj ⊗ Δ[1] ⟶ (underlyingQCat X').obj)
  (α₀ : ι₀ ≫ α = (underlyingFunctor hb ≫ underlyingFunctor hp₂').hom)
  (α₁ : ι₁ ≫ α = (underlyingFunctor ha ≫ underlyingFunctor hp₁').hom)

include hq₁ hq₂ α₀ α₁ in
/-- **Base change up to an equivalence of the target.**  If the square filled by `α` has
invertible exchange map and an equivalence `ψ` carries `α` to the constant transformation, then
the commutative square obtained by composing with `ψ` has invertible exchange maps on homotopy
categories. -/
theorem isIso_exchangeMap_of_targetEquivalence (hα : IsInvertibleTransformation α)
    (hαψ : α ≫ (underlyingFunctor hψ).hom = CartesianMonoidalCategory.fst _ _ ≫
      (underlyingFunctor hb ≫ underlyingFunctor hp₂).hom)
    (hψe : InfinityCat.IsEquivalence (underlyingMap ψ hψ.1))
    {G : underlyingQCat X₁ ⟶ underlyingQCat Y}
    (adj : InfinityCat.Adjunction (underlyingFunctor ha) G)
    {Q : underlyingQCat X' ⟶ underlyingQCat X₂}
    (adjQ : InfinityCat.Adjunction (underlyingFunctor hp₂') Q)
    (hbc : IsExchangeEquivalence adj adjQ (underlyingFunctor hb) (underlyingFunctor hp₁') α)
    {Γ : Colours (isOperatorCategory_homotopyIndex X₁) ⥤
      Colours (isOperatorCategory_homotopyIndex Y)}
    (adjC : colourMap ha ⊣ Γ)
    {Ψ : Colours (isOperatorCategory_homotopyIndex X) ⥤
      Colours (isOperatorCategory_homotopyIndex X₂)}
    (adjD : colourMap hp₂ ⊣ Ψ) (A : Colours (isOperatorCategory_homotopyIndex X₁)) :
    IsIso (Adjunction.exchangeMap adjC adjD (colourStrictSquare hb hp₂ ha hp₁ w).hom A) := by
  subst hq₁ hq₂
  have := isEquivalence_colourMap hψ hψe
  have := isLeftAdjoint_colourFunctor hp₂' adjQ
  let adjD₀ : colourMap hp₂' ⊣ (colourMap hp₂').rightAdjoint :=
    CategoryTheory.Adjunction.ofIsLeftAdjoint _
  obtain ⟨e₀, he₀⟩ := exists_colourSquare ha hb hp₁' hp₂' α α₀ α₁ hα
  have hi : IsIso (Adjunction.exchangeMap adjC adjD₀ e₀.hom A) :=
    isIso_exchangeMap ha hb hp₁' hp₂' α α₀ α₁ adj adjQ hbc adjC adjD₀ e₀.hom he₀ A
  let βp : colourMap hp₂ ≅ colourMap hp₂' ⋙ colourMap hψ := (colourMapComp hp₂' hψ hp₂ rfl).symm
  let βq : colourMap hp₁ ≅ colourMap hp₁' ⋙ colourMap hψ := (colourMapComp hp₁' hψ hp₁ rfl).symm
  refine Adjunction.isIso_exchangeMap_of_target_equivalence adjC adjD _ adjD₀ βp βq e₀.hom ?_ A
  have hext : (colourStrictSquare hb hp₂ ha hp₁ w).hom ≫
      Functor.whiskerLeft (colourMap ha) βq.hom =
      Functor.whiskerLeft (colourMap hb) βp.hom ≫ Functor.whiskerRight e₀.hom (colourMap hψ) := by
    refine natTrans_ext_colourAt fun k => ?_
    have hp : (colourMap hb ⋙ colourMap hp₂).obj (colourAt Y k) =
        (colourMap ha ⋙ colourMap hp₁).obj (colourAt Y k) :=
      Subtype.ext (congrArg (fun φ : Y.total ⟶ X.total =>
        Truncated.HomotopyCategory.mk (V := (truncation 2).obj X.total) (φ.app _ k.1)) w)
    have hc₀ : ι₀ ≫ α ≫ (underlyingFunctor hψ).hom =
        (underlyingFunctor hb ≫ underlyingFunctor hp₂).hom := by
      rw [hαψ]; exact ι₀_fst_assoc _ _
    have hc₁ : ι₁ ≫ α ≫ (underlyingFunctor hψ).hom =
        (underlyingFunctor hb ≫ underlyingFunctor hp₂).hom := by
      rw [hαψ]; exact ι₁_fst_assoc _ _
    simp only [βp, βq, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Iso.symm_hom, colourStrictSquare_app hb hp₂ ha hp₁ w _ hp, colourMapComp_inv_app, he₀]
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Eq.symm ((colourMap_map_component hψ α α₀ α₁ hc₀ hc₁ k rfl hp).trans ?_)
    have hid : HoCat.component (α ≫ (underlyingFunctor hψ).hom) hc₀ hc₁ k = 𝟙 _ := by
      let c := underlyingFunctor hb ≫ underlyingFunctor hp₂
      have key : ∀ (h : (underlyingQCat Y).obj ⊗ Δ[1] ⟶ (underlyingQCat X).obj)
          (h₀ : ι₀ ≫ h = c.hom) (h₁ : ι₁ ≫ h = c.hom),
          h = CartesianMonoidalCategory.fst _ _ ≫ c.hom → HoCat.component h h₀ h₁ k = 𝟙 _ := by
        rintro h h₀ h₁ rfl
        exact HoCat.component_fst c k
      exact key _ hc₀ hc₁ hαψ
    rw [hid]
    simp
    exact Category.id_comp _
  exact fun x => congr_app hext x

end

end Operators

end InfinityCat
