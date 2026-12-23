/-
Words of free left modules and their images under a strict functor.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.EdgeLaws
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleLifts

/-!
# Images of words of free left modules

Let `Φ` be a strict functor of linear Gray monoids.  It carries words of free left modules over
algebroids to words over their images.  The components of transformations between images of strict
2-functors are images of components, if `Φ` is surjective on 1-morphisms and fully faithful on
2-morphisms.

## Main results

* `Algebroid.funOver_word`: words correspond to words.
* `Algebroid.exists_app`: components of transformations lift.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification.Algebroid

open Cells (tensorLeft mapFun)

variable {k : Type w} [Field k] {D D' : LinearGrayCat.{w, u} k (Fin 1)}
  (Φ : LinearGrayCat.Functor D D') {ι κ : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)}
  (hA : ∀ i, (A i).IsCoherent) (f : κ → ι) (hA' : ∀ i, ((A (f i)).map Φ).IsCoherent) {i j : κ}

/-- **Words correspond to words** under a strict functor. -/
theorem funOver_word (g : G (f i)) (r : D.hom 0 0) (h : G (f j)) :
    (mapFamily Φ hA f hA').FunOver (word hA' g (Φ.obj 0 0 r) h) (word hA g r h) := by
  have e (X : modules (hA (f j))) : wordObj (hA' j) (hA' i) g (Φ.obj 0 0 r) h
      (mapModule Φ (hA (f j)) (hA' j) X) =
        mapModule Φ (hA (f i)) (hA' i) (wordObj (hA (f j)) (hA (f i)) g r h X) :=
    congrArg (Prod.mk g) ((congrArg (D'.tensor _) (Φ.obj_tensor _ _).symm).trans
      (Φ.obj_tensor _ _).symm)
  have e' {X Y : modules (hA (f j))} (p : X ⟶ Y) :
      leftArr D' (Φ.obj 0 0 r) (arr (ModuleHom.app
        (((mapModules Φ (hA (f j)) (hA' j)).map X Y).obj p) h)) =
          mapArr (Φ.fn 0 0) (leftArr D r (arr (ModuleHom.app p h))) :=
    (congrArg (leftArr D' _) (arr_mapModules_app Φ _ _ p h)).trans (mapArr_leftArr Φ _ _).symm
  refine ⟨e, fun X Y => ModuleHom.functor_heq (e X) (e Y) (fun p g' => ?_) (fun p g' h' => ?_)
    fun α g' => ?_⟩
  · refine (congrArg (leftArr D' _) (e' p)).trans ((mapArr_leftArr Φ _ _).symm.trans ?_)
    exact (arr_mapModules_app Φ (hA (f i)) (hA' i) (((word hA g r h).fn.map X Y).obj p) g').symm
  · refine (((A (f i)).map Φ).cell_freeNat g _ g' h').trans (Eq.trans ?_
      ((cell_mapModules_nat Φ (hA (f i)) (hA' i) _ g' h').trans (congrArg (mapFun (Φ.fn 0 0))
        ((A (f i)).cell_freeNat g _ g' h'))).symm)
    exact (cross_of_arr_left (arr_map_mulHom Φ g' h' g) _).trans
      ((ModuleHom.cross_of_arr _ (e' p)).trans (Cells.mapFun_cross Φ _ _).symm)
  · refine (congrArg (fun x => tensorLeft D' (((A (f i)).map Φ).obj g' g)
      (tensorLeft D' (Φ.obj 0 0 r) x)) (cell_mapModules_component Φ (hA (f j)) (hA' j) α h)).trans
        (Eq.trans ?_ (cell_mapModules_component Φ (hA (f i)) (hA' i)
          (((word hA g r h).fn.map X Y).map α) g').symm)
    exact (congrArg (tensorLeft D' _) (Cells.mapFun_tensorLeft Φ _ _).symm).trans
      (Cells.mapFun_tensorLeft Φ _ _).symm

/-- 1-morphisms that are equal with their ends are equal, up to the names of the ends. -/
private theorem heq_of_arr_eq {B : Type*} [Bicategory B] {a b a' b' : B} {p : a ⟶ b} {p' : a' ⟶ b'}
    (h : arr p = arr p') : p ≍ p' := by
  cases h
  rfl

/-- **The components of transformations lift** to components that commute with the action on the
right: those at the units lift, and they determine the others. -/
theorem exists_app (hΦ : ∀ x y, ((Φ.fn 0 0).map x y).IsEquivalence)
    (hΦ' : ∀ x y, Function.Surjective ((Φ.fn 0 0).map x y).obj) {U' V' : (moduleFamily hA').Fun i j}
    {U V : (moduleFamily hA).Fun (f i) (f j)} (hU : (mapFamily Φ hA f hA').FunOver U' U)
    (hV : (mapFamily Φ hA f hA').FunOver V' V) (T' : ActedFamily.Trans U' V') :
    ∃ a : ∀ X : (moduleFamily hA).hom (f j), U.obj X ⟶ V.obj X,
      (∀ X, T'.app ((mapFamily Φ hA f hA').obj X) ≍
        (((mapFamily Φ hA f hA').fn i).map _ _).obj (a X)) ∧
      ∀ r X, a ((moduleFamily hA).act r X) ≍ (((moduleFamily hA).fn r).map _ _).obj (a X) := by
  set F := mapFamily Φ hA f hA'
  -- the components at the units
  choose b hb using fun l : G (f j) => surjective_mapModules Φ (hA (f i)) (hA' i) hΦ hΦ'
    (U.obj (l, D.unit 0)) (V.obj (l, D.unit 0))
      (castArr (T'.app (F.obj (l, D.unit 0))) (hU.obj _) (hV.obj _))
  have hb' (l : G (f j)) : T'.app (F.obj (l, D.unit 0)) ≍ ((F.fn i).map _ _).obj (b l) :=
    heq_of_arr_eq ((arr_castArr _ _ _).symm.trans (congrArg arr (hb l).symm))
  have hX (X : (moduleFamily hA).hom (f j)) : X = (moduleFamily hA).act X.2 (X.1, D.unit 0) :=
    Prod.ext rfl (D.unit_tensor _).symm
  have hW (W : (moduleFamily hA).Fun (f i) (f j)) (X : (moduleFamily hA).hom (f j)) :
      (moduleFamily hA).act X.2 (W.obj (X.1, D.unit 0)) = W.obj X :=
    (W.obj_act _ _).symm.trans (congrArg W.obj (hX X).symm)
  have ha (X : (moduleFamily hA).hom (f j)) : ∃ a : U.obj X ⟶ V.obj X,
      a ≍ (((moduleFamily hA).fn X.2).map _ _).obj (b X.1) :=
    ⟨castArr _ (hW U X) (hW V X), heq_of_arr_eq (arr_castArr _ _ _)⟩
  choose a ha using ha
  refine ⟨a, fun X => ?_, fun r X => ?_⟩
  · refine (T'.app_heq ((congrArg F.obj (hX X)).trans (F.obj_act X.2 _))).trans
      ((T'.app_act _ _).trans ((LinearTwoCat.map_obj_heq _ (hU.obj _) (hV.obj _) (hb' X.1)).trans
        (HEq.trans ?_ (LinearTwoCat.map_obj_heq _ (hW U X) (hW V X) (ha X).symm))))
    exact (LinearTwoCat.heq_obj (F.obj_act _ _) (F.obj_act _ _) (F.fn_act X.2 _ _) (b X.1)).symm
  · exact (ha _).trans ((heq_of_arr_eq (arr_act_tensor (hA (f i)) X.2 r (b X.1))).trans
      (LinearTwoCat.map_obj_heq _ (hW U X) (hW V X) (ha X).symm))

end FurtherProofs.MultifusionClassification.Algebroid
