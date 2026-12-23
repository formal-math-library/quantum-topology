import Canon.Lemmas.InfinityCat.Operators.BraidedFunctor
import Canon.Lemmas.InfinityCat.Operators.EvaluationTransport
import Canon.Lemmas.InfinityCat.Operators.PostcompositionNatural

/-!
# Comparisons of restriction, evaluation and postcomposition

Restriction commutes with postcomposition, evaluation of a restriction is evaluation at the
image, and a homotopy of shapes gives a transformation of composites of restrictions; all these
are monoidal, and their components are identifications except that of the homotopy.

See more: Lurie, *Higher algebra*, Remark 2.1.3.4.

## Main definitions and results

* `InfinityCat.Operators.postPreIso`, `InfinityCat.Operators.preEvalIso`,
  `InfinityCat.Operators.preSquareTrans`: the monoidal comparisons, with their components.
* `InfinityCat.Operators.map_post_diagramHom`: postcomposition of the morphism of a homotopy.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

/-- Postcomposition on objects over `{*, 1}`. -/
noncomputable abbrev postFunctor {C D : SymmetricMonoidalInfinityCategory.{u}}
    {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f) (K : SSet.{u}) :
    DiagramColours C K ⥤ DiagramColours D K :=
  colourFunctor _ _ (pointwisePost hf K)

/-- Evaluation on objects over `{*, 1}`. -/
noncomputable abbrev evalFunctor (C : SymmetricMonoidalInfinityCategory.{u}) {K : SSet.{u}}
    (z : K _⦋0⦌) : DiagramColours C K ⥤ Colours (isOperatorCategory_homotopyIndex C) :=
  colourFunctor _ _ (pointwiseEval C K z)

/-- The component of a composite with isomorphisms on both sides whose components are
identifications. -/
theorem comp_app_sandwich {A B : Type*} [Category A] [Category B] {F G G' H : A ⥤ B} (i : F ≅ G)
    (n : G ⟶ G') (j : H ≅ G') (x : A) {a b : B} {g : a ⟶ b}
    (hi : ∃ e, i.hom.app x = eqToHom e)
    (hn : ∃ e e', n.app x = eqToHom e ≫ g ≫ eqToHom e')
    (hj : ∃ e, j.hom.app x = eqToHom e) :
    ∃ h h', (i.hom ≫ n ≫ j.inv).app x = eqToHom h ≫ g ≫ eqToHom h' := by
  obtain ⟨ei, hi⟩ := hi
  obtain ⟨en, en', hn⟩ := hn
  obtain ⟨ej, hj⟩ := hj
  have hinv : j.inv.app x = eqToHom ej.symm := by
    rw [← cancel_epi (j.hom.app x), Iso.hom_inv_id_app, hj, eqToHom_trans, eqToHom_refl]
  exact ⟨ei.trans en, en'.trans ej.symm, by simp [hi, hn, hinv]⟩

section

variable {E : Type*} [Category E] {P : E ⥤ FinPtd.{u}} {E' : Type*} [Category E']
  {P' : E' ⥤ FinPtd.{u}} {E'' : Type*} [Category E''] {P'' : E'' ⥤ FinPtd.{u}}
  {E₁ : Type*} [Category E₁] {P₁ : E₁ ⥤ FinPtd.{u}}
  {hP : IsOperatorCategory P} {hP' : IsOperatorCategory P'} {hP'' : IsOperatorCategory P''}
  {hP₁ : IsOperatorCategory P₁} {R : OperatorMap P P'} {R' : OperatorMap P' P''}
  {S : OperatorMap P P₁} {S' : OperatorMap P₁ P''}

/-- An equality of composites gives a monoidal isomorphism of composite functors. -/
noncomputable def squareIso (h : R.comp R' = S.comp S') :
    colourFunctor hP hP' R ⋙ colourFunctor hP' hP'' R' ≅
      colourFunctor hP hP₁ S ⋙ colourFunctor hP₁ hP'' S' :=
  (colourFunctorComp hP hP' hP'' R R').symm ≪≫ colourFunctorCongr hP hP'' h ≪≫
    colourFunctorComp hP hP₁ hP'' S S'

instance (h : R.comp R' = S.comp S') :
    NatTrans.IsMonoidal (squareIso (hP := hP) (hP' := hP') (hP'' := hP'') (hP₁ := hP₁) h).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((colourFunctorComp hP hP' hP'' R R').inv ≫
    (colourFunctorCongr hP hP'' h).hom ≫ (colourFunctorComp hP hP₁ hP'' S S').hom))

/-- Its components are identifications. -/
theorem squareIso_app (h : R.comp R' = S.comp S') (x : Colours hP) :
    ∃ e, (squareIso (hP := hP) (hP' := hP') (hP'' := hP'') (hP₁ := hP₁) h).hom.app x =
      eqToHom e :=
  ⟨congrArg (fun T => (colourFunctor hP hP'' T).obj x) h,
    (Category.id_comp _).trans ((Category.comp_id _).trans (colourFunctorCongr_app _ _ h x))⟩

/-- An equality with a composite gives a monoidal isomorphism. -/
noncomputable def triangleIso {T : OperatorMap P P''} (h : R.comp R' = T) :
    colourFunctor hP hP' R ⋙ colourFunctor hP' hP'' R' ≅ colourFunctor hP hP'' T :=
  (colourFunctorComp hP hP' hP'' R R').symm ≪≫ colourFunctorCongr hP hP'' h

instance {T : OperatorMap P P''} (h : R.comp R' = T) :
    NatTrans.IsMonoidal (triangleIso (hP := hP) (hP' := hP') (hP'' := hP'') h).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((colourFunctorComp hP hP' hP'' R R').inv ≫
    (colourFunctorCongr hP hP'' h).hom))

/-- Its components are identifications. -/
theorem triangleIso_app {T : OperatorMap P P''} (h : R.comp R' = T) (x : Colours hP) :
    ∃ e, (triangleIso (hP := hP) (hP' := hP') (hP'' := hP'') h).hom.app x = eqToHom e :=
  ⟨congrArg (fun T => (colourFunctor hP hP'' T).obj x) h,
    (Category.id_comp _).trans (colourFunctorCongr_app _ _ h x)⟩

end

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {K L : SSet.{u}}

/-- Postcomposition commutes with restriction, monoidally. -/
noncomputable abbrev postPreIso (a : L ⟶ K) :
    postFunctor hf K ⋙ preFunctor a ≅ preFunctor a ⋙ postFunctor hf L :=
  squareIso (pointwisePre_comp_post hf a).symm

/-- Evaluation of a restriction is evaluation at the image. -/
theorem pointwisePre_comp_eval (a : L ⟶ K) (l : L _⦋0⦌) :
    (pointwisePre C a).comp (pointwiseEval C L l) = pointwiseEval C K (a.app _ l) := by
  refine OperatorMap.ext' (mapHomotopyCategory_congr_comp ?_)
  rw [pointwiseEvalMap, pointwiseEvalMap, ← Category.assoc, comp_lift, comp_const,
    pointwisePreMap_fst]
  have h : lift (SSet.const l) (pointwiseFun C K ≫ (MonoidalClosed.pre a).app C.total) ≫
      (ihom.ev L).app C.total =
      lift (SSet.const l) (pointwiseFun C K) ≫ L ◁ (MonoidalClosed.pre a).app C.total ≫
        (ihom.ev L).app C.total := by
    rw [lift_whiskerLeft_assoc]
  rw [h, MonoidalClosed.id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc, SSet.const_comp]

/-- Evaluation of a restriction, monoidally. -/
noncomputable abbrev preEvalIso (a : L ⟶ K) (l : L _⦋0⦌) :
    preFunctor (C := C) a ⋙ evalFunctor C l ≅ evalFunctor C (a.app _ l) :=
  triangleIso (pointwisePre_comp_eval a l)

variable {V : SSet.{u}}

/-- Restriction along a composite, monoidally. -/
noncomputable abbrev preCompIso (a : L ⟶ K) (b : K ⟶ V) (c : L ⟶ V) (h : a ≫ b = c) :
    preFunctor (C := C) b ⋙ preFunctor a ≅ preFunctor c :=
  triangleIso ((pointwisePre_comp a b).trans (congrArg (pointwisePre C) h))

section

variable {t : V ⟶ V} {P : L ⟶ V} {s : L ⟶ L} (ω : L ⊗ Δ[1] ⟶ V) (ω₀ : ι₀ ≫ ω = P ≫ t)
  (ω₁ : ι₁ ≫ ω = s ≫ P)

/-- The transformation of composites of restrictions of a homotopy between composites. -/
noncomputable def preSquareTrans :
    preFunctor (C := C) t ⋙ preFunctor P ⟶ preFunctor P ⋙ preFunctor s :=
  (preCompIso P t (P ≫ t) rfl).hom ≫ preNatTrans ω ω₀ ω₁ ≫ (preCompIso s P (s ≫ P) rfl).inv

instance : NatTrans.IsMonoidal (preSquareTrans (C := C) ω ω₀ ω₁) := by
  unfold preSquareTrans
  infer_instance

/-- Its component at a map is the composite homotopy. -/
theorem preSquareTrans_app (p : V ⟶ (underlying C.proj : SSet.{u}))
    {p' q' : L ⟶ (underlying C.proj : SSet.{u})} (e₀ : ι₀ ≫ ω ≫ p = p') (e₁ : ι₁ ≫ ω ≫ p = q')
    {X : DiagramColours C V} (hX : X = diagramColour p) :
    ∃ h h', (preSquareTrans ω ω₀ ω₁).app X =
      eqToHom h ≫ diagramHom (ω ≫ p) e₀ e₁ ≫ eqToHom h' := by
  subst hX
  exact comp_app_sandwich _ _ _ _ (triangleIso_app _ _)
    ⟨_, _, preNatTrans_app_diagramColour ω ω₀ ω₁ p e₀ e₁
      ((colour_pre _ p).trans (congrArg diagramColour (((reassoc_of% ω₀) p).symm.trans e₀)))
      ((colour_pre _ p).trans (congrArg diagramColour (((reassoc_of% ω₁) p).symm.trans e₁)))⟩
    (triangleIso_app _ _)

/-- At a constant the component is an identification. -/
theorem preSquareTrans_app_const (y : (underlying C.proj : SSet.{u}) _⦋0⦌)
    {X : DiagramColours C V} (hX : X = diagramColour (SSet.const y)) :
    ∃ h, (preSquareTrans ω ω₀ ω₁).app X = eqToHom h := by
  obtain ⟨h, h', e⟩ := preSquareTrans_app ω ω₀ ω₁ (SSet.const y) (p' := SSet.const y)
    (q' := SSet.const y) (by simp only [comp_const]) (by simp only [comp_const]) hX
  refine ⟨h.trans h', e.trans ?_⟩
  refine (congrArg (fun z => _ ≫ z ≫ _) (diagramHom_comp_const ω y _ _ rfl)).trans ?_
  rw [eqToHom_trans, eqToHom_trans]

end

/-- Postcomposition of the morphism of a homotopy. -/
theorem map_post_diagramHom {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q)
    {p' q' : K ⟶ (underlying D.proj : SSet.{u})} (e₀ : ι₀ ≫ h ≫ (underlyingFunctor hf).hom = p')
    (e₁ : ι₁ ≫ h ≫ (underlyingFunctor hf).hom = q') :
    ∃ hx hy, (postFunctor hf K).map (diagramHom h h₀ h₁) =
      eqToHom hx ≫ diagramHom (h ≫ (underlyingFunctor hf).hom) e₀ e₁ ≫ eqToHom hy := by
  have hp : p ≫ (underlyingFunctor hf).hom = p' := ((reassoc_of% h₀) _).symm.trans e₀
  have hq : q ≫ (underlyingFunctor hf).hom = q' := ((reassoc_of% h₁) _).symm.trans e₁
  refine ⟨(colour_post hf p).trans (congrArg diagramColour hp),
    ((colour_post hf q).trans (congrArg diagramColour hq)).symm, ?_⟩
  refine eq_diagramHom _ e₀ e₁ _ ((colour_post hf p).trans (congrArg diagramColour hp))
    ((colour_post hf q).trans (congrArg diagramColour hq))
    ((diagramEdge h h₀ h₁).map (pointwisePostMap hf K)) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm ?_
  exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (diagramMap_post hf h))

end Operators

end InfinityCat
