import Canon.Lemmas.InfinityCat.Operators.PointwiseFunctors

/-!
# Evaluation of pointwise structures

Evaluation at a vertex `k` of `K` is a map of categories of operators from the pointwise
structure on functors out of `K`, so a strong monoidal functor of homotopy categories, and it
is left inverse to the constant functors.

## Main results

* `InfinityCat.Operators.pointwiseEval`: evaluation.
* `InfinityCat.Operators.colourFunctor_const_eval`: evaluation of constants is the identity.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)

namespace Operators

variable (C : SymmetricMonoidalInfinityCategory.{u}) (K : SSet.{u}) (k : K _⦋0⦌)

/-- The evaluation at a vertex. -/
noncomputable def pointwiseEvalMap : (pointwise C K).total ⟶ C.total :=
  lift (SSet.const k) (pointwiseFun C K) ≫ (ihom.ev K).app C.total

/-- Evaluation lies over pointed finite sets. -/
theorem pointwiseEvalMap_proj : pointwiseEvalMap C K k ≫ C.proj = (pointwise C K).proj := by
  rw [pointwiseEvalMap, Category.assoc, ← ihom.ev_naturality, lift_whiskerLeft_assoc,
    pointwiseFun_comp, ← lift_whiskerLeft_assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
    lift_snd]

/-- Evaluation, on an edge. -/
theorem pointwiseEvalMap_app_edge (e : (pointwise C K).total _⦋1⦌) :
    (pointwiseEvalMap C K k).app _ e =
      ((ihom.ev K).app C.total).app _ (K.σ 0 k, (pointwiseFun C K).app _ e) := by
  have h : (SSet.const k : (pointwise C K).total ⟶ K).app (op ⦋1⦌) e = K.σ 0 k :=
    congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)
  rw [← h]
  rfl

/-- Evaluation, as a map of categories of operators. -/
noncomputable def pointwiseEval :
    OperatorMap (homotopyIndex (pointwise C K).proj) (homotopyIndex C.proj) :=
  ofMap (pointwiseEvalMap C K k) (pointwiseEvalMap_proj C K k) fun x f hf => by
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_pointwise_lift C K x f hf
    exact ⟨e, he₁, he₂, isCoCartesianEdge_pointwise C K e he₃,
      (congrArg (IsCoCartesianEdge C.proj) (pointwiseEvalMap_app_edge C K k e)).mpr (he₃ k)⟩

/-- Evaluation of a constant is the identity. -/
theorem pointwiseConstMap_evalMap : pointwiseConstMap C K ≫ pointwiseEvalMap C K k = 𝟙 _ := by
  rw [pointwiseEvalMap, ← Category.assoc, comp_lift, pointwiseConstMap_fst, comp_const,
    ← Category.id_comp (curry (snd K C.total)), ← lift_whiskerLeft, Category.assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_snd]

/-- The underlying morphism of a morphism transported along equalities of objects. -/
theorem transport_colour_val {x x' y y' : Colours (isOperatorCategory_homotopyIndex C)}
    (h : x = x') (u : x' ⟶ y') (h' : y' = y) :
    (eqToHom h ≫ u ≫ eqToHom h').1 =
      eqToHom (congrArg Subtype.val h) ≫ u.1 ≫ eqToHom (congrArg Subtype.val h') := by
  subst h h'
  exact (congrArg Subtype.val ((Category.id_comp _).trans (Category.comp_id u))).trans
    ((Category.id_comp _).trans (Category.comp_id u.1)).symm

/-- Evaluation of constants is the identity of the monoidal homotopy category. -/
theorem colourFunctor_const_eval :
    colourFunctor (isOperatorCategory_homotopyIndex C)
        (isOperatorCategory_homotopyIndex (pointwise C K)) (pointwiseConst C K) ⋙
      colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex C) (pointwiseEval C K k) = 𝟭 _ := by
  have key : (pointwiseConst C K).functor ⋙ (pointwiseEval C K k).functor = 𝟭 _ :=
    Truncated.HomotopyCategory.functor_ext
      (fun x => congrArg (fun φ : C.total ⟶ C.total =>
        Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) (φ.app _ x))
          (pointwiseConstMap_evalMap C K k))
      fun x y e => (TwoCells.eqToHom_homMk_eqToHom (E := C.total) e
        (((SSet.Edge.ofTruncated e).map (pointwiseConstMap C K)).map
          (pointwiseEvalMap C K k)).toTruncated
        (congrArg (fun φ : C.total ⟶ C.total => φ.app _ e.edge)
          (pointwiseConstMap_evalMap C K k)).symm _ _).symm
  refine CategoryTheory.Functor.ext (fun x => Subtype.ext (Functor.congr_obj key x.1))
    fun x y u => ?_
  refine Subtype.ext ((Functor.congr_hom key u.1).trans ?_)
  let F := colourFunctor (isOperatorCategory_homotopyIndex C)
      (isOperatorCategory_homotopyIndex (pointwise C K)) (pointwiseConst C K) ⋙
    colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
      (isOperatorCategory_homotopyIndex C) (pointwiseEval C K k)
  exact (transport_colour_val C (x := F.obj x) (y := F.obj y) _ u _).symm

end Operators

end InfinityCat
