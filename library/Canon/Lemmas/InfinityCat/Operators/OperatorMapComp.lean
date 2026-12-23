import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor

/-!
# Composites of maps of categories of operators

The monoidal functor of a composite of maps of categories of operators is the composite of their
monoidal functors, and that of an identity is the identity, as monoidal functors; equal maps give
monoidally isomorphic functors.

## Main definitions

* `InfinityCat.Operators.OperatorMap.comp`, `InfinityCat.Operators.OperatorMap.id`.
* `InfinityCat.Operators.colourFunctorComp`, `InfinityCat.Operators.colourFunctorId`,
  `InfinityCat.Operators.colourFunctorCongr`: the monoidal isomorphisms.
-/

universe w u u' u'' v v' v''

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}}
  {E'' : Type u''} [Category.{v''} E''] {P'' : E'' ⥤ FinPtd.{w}}

/-- The composite of maps of categories of operators. -/
def OperatorMap.comp (R : OperatorMap P P') (R' : OperatorMap P' P'') : OperatorMap P P'' where
  functor := R.functor ⋙ R'.functor
  over_eq := (Functor.assoc _ _ _).trans
    ((congrArg (R.functor ⋙ ·) R'.over_eq).trans R.over_eq)
  preservesUniversal _ hf := R'.preservesUniversal _ (R.preservesUniversal _ hf)

variable (P) in
/-- The identity map of a category of operators. -/
def OperatorMap.id : OperatorMap P P where
  functor := 𝟭 E
  over_eq := Functor.id_comp P
  preservesUniversal _ hf := hf

/-- Maps of categories of operators with the same functor are equal. -/
theorem OperatorMap.ext' {R R' : OperatorMap P P'} (h : R.functor = R'.functor) : R = R' := by
  obtain ⟨F, _, _⟩ := R
  obtain ⟨F', _, _⟩ := R'
  subst h
  rfl

variable (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') (hP'' : IsOperatorCategory P'')
  (R : OperatorMap P P') (R' : OperatorMap P' P'')

/-- The comparison of a composite is the composite of the comparisons. -/
theorem tensorComparison_comp (x y : Colour P) :
    (tensorComparison hP hP'' (R.comp R') x y).hom =
      (tensorComparison hP' hP'' R' (R.colour x) (R.colour y)).hom ≫
        (colourFunctor hP' hP'' R').map (tensorComparison hP hP' R x y).hom := by
  refine colourHom_ext (isUniversalArrow_pairing hP hP'' (R.comp R') x y) ?_
  have H := disjoint_pairProj hP x y
  refine (combine_tensorComparison hP hP'' (R.comp R') _ _ H).trans (Eq.symm ?_)
  refine (congrArg (_ ≫ ·) (colourHom_comp_val _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (combine_tensorComparison hP' hP'' R' (R.op (pairFst hP x y))
    (R.op (pairSnd hP x y)) (disjoint_op R H))).trans ?_
  exact (R'.functor.map_comp _ _).symm.trans
    (congrArg R'.functor.map (combine_tensorComparison hP hP' R _ _ H))

/-- The comparison of units of a composite is the composite of the comparisons. -/
theorem unitComparison_comp :
    (unitComparison hP hP'' (R.comp R')).hom =
      (unitComparison hP' hP'' R').hom ≫
        (colourFunctor hP' hP'' R').map (unitComparison hP hP' R).hom := by
  refine colourHom_ext
    (isUniversalArrow_unitOp hP'' ((R.comp R').functor.obj (emptyObj hP))) ?_
  refine (unitOp_unitComparison hP hP'' (R.comp R') (emptyObj hP)).trans (Eq.symm ?_)
  refine (congrArg (_ ≫ ·) (colourHom_comp_val _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (unitOp_unitComparison hP' hP'' R' _)).trans ?_
  exact (R'.functor.map_comp _ _).symm.trans
    (congrArg R'.functor.map (unitOp_unitComparison hP hP' R (emptyObj hP)))

/-- The functor of a composite is the composite of the functors. -/
noncomputable def colourFunctorComp :
    colourFunctor hP hP'' (R.comp R') ≅ colourFunctor hP hP' R ⋙ colourFunctor hP' hP'' R' :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

instance : NatTrans.IsMonoidal (colourFunctorComp hP hP' hP'' R R').hom where
  unit := (Category.comp_id _).trans (unitComparison_comp hP hP' hP'' R R')
  tensor x y := by
    refine (Category.comp_id _).trans ?_
    refine (tensorComparison_comp hP hP' hP'' R R' x y).trans (Eq.symm ?_)
    exact (congrArg (· ≫ μ (colourFunctor hP hP' R ⋙ colourFunctor hP' hP'' R') x y)
      (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp _)

/-- The functor of an identity is the identity. -/
noncomputable def colourFunctorId : colourFunctor hP hP (OperatorMap.id P) ≅ 𝟭 (Colours hP) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison of units of an identity is the identity. -/
theorem unitComparison_id :
    (unitComparison hP hP (OperatorMap.id P)).hom = 𝟙 (unitColour hP) := by
  refine colourHom_ext (isUniversalArrow_unitOp hP (emptyObj hP)) ?_
  exact (unitOp_unitComparison hP hP (OperatorMap.id P) (emptyObj hP)).trans
    (Category.comp_id _).symm

/-- The comparison of an identity is the identity. -/
theorem tensorComparison_id (x y : Colour P) :
    (tensorComparison hP hP (OperatorMap.id P) x y).hom = 𝟙 (tensorColour hP x y) := by
  refine colourHom_ext (isUniversalArrow_pairing hP hP (OperatorMap.id P) x y) ?_
  exact (combine_tensorComparison hP hP (OperatorMap.id P) _ _ (disjoint_pairProj hP x y)).trans
    (Category.comp_id _).symm

instance : NatTrans.IsMonoidal (colourFunctorId hP).hom where
  unit := (Category.comp_id _).trans (unitComparison_id hP)
  tensor x y := by
    refine (Category.comp_id _).trans ((tensorComparison_id hP x y).trans (Eq.symm ?_))
    exact (congrArg (· ≫ μ (𝟭 (Colours hP)) x y) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)

variable {R R₁ : OperatorMap P P'}

/-- Equal maps give isomorphic functors. -/
noncomputable def colourFunctorCongr (h : R = R₁) :
    colourFunctor hP hP' R ≅ colourFunctor hP hP' R₁ :=
  eqToIso (congrArg (colourFunctor hP hP') h)

instance (h : R = R₁) : NatTrans.IsMonoidal (colourFunctorCongr hP hP' h).hom := by
  subst h
  exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 (colourFunctor hP hP' R)))

/-- The components of the isomorphism of equal maps are identifications of the objects. -/
theorem colourFunctorCongr_app (h : R = R₁) (x : Colours hP) :
    (colourFunctorCongr hP hP' h).hom.app x =
      eqToHom (congrArg (fun S : OperatorMap P P' => (colourFunctor hP hP' S).obj x) h) := by
  subst h
  rfl

end Operators

end InfinityCat
