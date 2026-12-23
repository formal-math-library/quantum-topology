import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.Lemmas.InfinityCat.Operators.Diagrams
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap

/-!
# Postcomposition of pointwise structures

A symmetric monoidal functor `f` from `C` to `D` gives by postcomposition a map of categories of
operators between the pointwise structures on functors out of `K`, which commutes with the
evaluations; so the square of monoidal functors of homotopy categories commutes up to a monoidal
isomorphism.  A morphism of maps is sent by an evaluation to the class of the component.

## Main definitions and results

* `InfinityCat.Operators.pointwisePost`: postcomposition.
* `InfinityCat.Operators.evalPostIso`: evaluations commute with it, monoidally.
* `InfinityCat.Operators.map_eval_diagramHom`: the values of morphisms of maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)
open SymmetricMonoidalInfinityCategory

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) (K : SSet.{u})

/-- Postcomposition of diagrams. -/
noncomputable def pointwisePostMap : (pointwise C K).total ⟶ (pointwise D K).total :=
  pullback.lift (pointwiseFun C K ≫ (ihom K).map f) (pointwise C K).proj (by
    rw [Category.assoc, ← Functor.map_comp, hf.1, pointwiseFun_comp])

theorem pointwisePostMap_fst :
    pointwisePostMap hf K ≫ pointwiseFun D K = pointwiseFun C K ≫ (ihom K).map f :=
  pullback.lift_fst _ _ _

theorem pointwisePostMap_proj : pointwisePostMap hf K ≫ (pointwise D K).proj = (pointwise C K).proj :=
  pullback.lift_snd _ _ _

/-- Postcomposition commutes with evaluation. -/
theorem pointwisePostMap_evalMap (z : K _⦋0⦌) :
    pointwisePostMap hf K ≫ pointwiseEvalMap D K z = pointwiseEvalMap C K z ≫ f := by
  rw [pointwiseEvalMap, pointwiseEvalMap, ← Category.assoc, comp_lift, comp_const,
    pointwisePostMap_fst, ← lift_whiskerLeft, Category.assoc, ihom.ev_naturality]
  simp only [Category.assoc, Functor.id_map]

/-- Postcomposition, as a map of categories of operators. -/
noncomputable def pointwisePost :
    OperatorMap (homotopyIndex (pointwise C K).proj) (homotopyIndex (pointwise D K).proj) :=
  ofMap (pointwisePostMap hf K) (pointwisePostMap_proj hf K) fun x g hg => by
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_pointwise_lift C K x g hg
    refine ⟨e, he₁, he₂, isCoCartesianEdge_pointwise C K e he₃,
      isCoCartesianEdge_pointwise D K _ fun k => ?_⟩
    refine (congrArg (IsCoCartesianEdge D.proj) ?_).mpr (hf.2 _ (he₃ k))
    refine (pointwiseEvalMap_app_edge D K k _).symm.trans ?_
    refine (congrArg (fun φ => φ.app _ e) (pointwisePostMap_evalMap hf K k)).trans ?_
    exact congrArg (f.app _) (pointwiseEvalMap_app_edge C K k e)

/-- Evaluating after postcomposing is postcomposing after evaluating. -/
theorem pointwisePost_comp_eval (z : K _⦋0⦌) :
    (pointwiseEval C K z).comp (ofSymMon hf) =
      (pointwisePost hf K).comp (pointwiseEval D K z) :=
  OperatorMap.ext' <| Truncated.HomotopyCategory.functor_ext
    (fun x => congrArg (fun φ : (pointwise C K).total ⟶ D.total =>
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.total) (φ.app _ x))
        (pointwisePostMap_evalMap hf K z).symm)
    fun x y e => (TwoCells.eqToHom_homMk_eqToHom (E := D.total)
      (((SSet.Edge.ofTruncated e).map (pointwisePostMap hf K)).map
          (pointwiseEvalMap D K z)).toTruncated
      (((SSet.Edge.ofTruncated e).map (pointwiseEvalMap C K z)).map f).toTruncated
      (congrArg (fun φ : (pointwise C K).total ⟶ D.total => φ.app _ e.edge)
        (pointwisePostMap_evalMap hf K z)) _ _).symm

/-- The square of monoidal functors of evaluations and postcomposition. -/
noncomputable def evalPostIso (z : K _⦋0⦌) :
    colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z) ⋙
      colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf) ≅
    colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex (pointwise D K)) (pointwisePost hf K) ⋙
      colourFunctor (isOperatorCategory_homotopyIndex (pointwise D K))
        (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z) :=
  (colourFunctorComp _ _ _ _ _).symm ≪≫
    colourFunctorCongr _ _ (pointwisePost_comp_eval hf K z) ≪≫ colourFunctorComp _ _ _ _ _

instance (z : K _⦋0⦌) : NatTrans.IsMonoidal (evalPostIso hf K z).hom := by
  unfold evalPostIso
  simp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- The comparison of the square is an identification of objects. -/
theorem evalPostIso_app (z : K _⦋0⦌)
    (a : Colours (isOperatorCategory_homotopyIndex (pointwise C K))) :
    ∃ h, (evalPostIso hf K z).hom.app a = eqToHom h :=
  ⟨congrArg (fun R => (colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
      (isOperatorCategory_homotopyIndex D) R).obj a) (pointwisePost_comp_eval hf K z),
    (Category.id_comp _).trans ((Category.comp_id _).trans (colourFunctorCongr_app _ _ _ a))⟩

variable {K}

/-- Postcomposition carries the object of a map to that of the composite. -/
theorem colour_post (p : K ⟶ (underlying C.proj : SSet.{u})) :
    (colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex (pointwise D K)) (pointwisePost hf K)).obj
      (diagramColour p) = diagramColour (p ≫ (underlyingFunctor hf).hom) := by
  refine Subtype.ext (congrArg Truncated.HomotopyCategory.mk ?_)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePostMap_fst hf K)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (diagramMap_fst _)).trans ?_)
    refine Eq.trans ?_ (diagramMap_fst _).symm
    rw [← MonoidalClosed.curry_natural_right]
    simp only [Category.assoc]
    exact congrArg curry (congrArg (fun t => _ ≫ p ≫ t) (underlyingMap_ι f hf.1).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePostMap_proj hf K)).trans ?_)
    exact (diagramMap_proj _).trans (diagramMap_proj _).symm

/-- An evaluation carries the object of a map to that of its value. -/
theorem colour_eval (p : K ⟶ (underlying C.proj : SSet.{u})) (z : K _⦋0⦌) :
    (colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z)).obj (diagramColour p) =
      colourAt C (p.app _ z) := by
  refine Subtype.ext (congrArg (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total)) ?_)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (diagramMap_evalMap _ z)).trans ?_)
  refine (congrArg SSet.yonedaEquiv ?_).trans (yonedaEquiv_const (p.app _ z).1)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ p) (lift_fst _ _))))).trans (by rw [const_comp, const_comp]; rfl)

/-- An evaluation carries a morphism of maps to the class of the component. -/
theorem map_eval_diagramHom {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p) (h₁ : ι₁ ≫ h = q)
    (z : K _⦋0⦌) :
    (colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z)).map (diagramHom h h₀ h₁) =
      eqToHom (colour_eval p z) ≫ (underlyingToColours C).map
        (Truncated.HomotopyCategory.homMk (MapEdge.component h h₀ h₁ z).toTruncated) ≫
        eqToHom (colour_eval q z).symm := by
  refine Subtype.ext ?_
  rw [transport_colour_val]
  exact (TwoCells.eqToHom_homMk_eqToHom (E := C.total)
    ((MapEdge.component h h₀ h₁ z).map (underlying C.proj).ι).toTruncated
    (((diagramEdge h h₀ h₁).map (pointwiseEvalMap C K z))).toTruncated
    (evalMap_diagramEdge h h₀ h₁ z).symm _ _).symm

end Operators

end InfinityCat
