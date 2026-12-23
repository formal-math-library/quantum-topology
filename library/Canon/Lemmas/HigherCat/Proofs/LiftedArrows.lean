import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Adjoints
import Canon.Lemmas.HigherCat.HoCat
import Canon.TensorCat.TC.Presentation

/-!
# Arrows of a small space in a larger universe

A map `φ` from the lift of a small multiple simplicial space `X` to a space `Y` of a larger universe
carries the arrows of `X` to those of `Y`, identities to identities and composition witnesses to
composition witnesses.  So it gives a functor between the homotopy categories.

## Main definitions

* `FurtherProofs.TVRT.homSpaceTo φ x y`: the map of spaces of arrows.
* `AdditionalLemmas.hoCatLift φ`: the functor of homotopy categories.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace CobordismLurie.AnyUniverse

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

universe u

namespace FurtherProofs.TVRT

/-- The first component of a map out of a lifted homotopy fibre product. -/
private theorem hoPullbackUliftTo_fst {A B C : SSet.{0}} {A' B' C' : SSet.{u}} {f : A ⟶ C}
    {g : B ⟶ C} {p : A' ⟶ C'} {q : B' ⟶ C'} (α : SSet.uliftFunctor.{u}.obj A ⟶ A')
    (β : SSet.uliftFunctor.{u}.obj B ⟶ B') (γ : SSet.uliftFunctor.{u}.obj C ⟶ C')
    (hf : SSet.uliftFunctor.{u}.map f ≫ γ = α ≫ p) (hg : SSet.uliftFunctor.{u}.map g ≫ γ = β ≫ q) :
    hoPullbackUliftTo α β γ hf hg ≫ hoPullback.fst p q =
      SSet.uliftFunctor.{u}.map (hoPullback.fst f g) ≫ α := by
  rw [hoPullbackUliftTo, Category.assoc, hoPullback.map_fst, ← Category.assoc, hoPullbackUlift,
    hoPullback.mk_fst]

section Arrows

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The degenerate images of an object are carried to those of its image. -/
private theorem map_objPoint (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) (x : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.uliftFunctor.{u}.map ((X.objPoint x).app K) ≫
        φ.app (op ((consFunctor n).obj (⦋0⦌, K.unop))) =
      (SSet.stdSimplexUliftIso 0).hom ≫ (Y.objPoint (objMap φ (ULift.up x))).app K := by
  change (SSet.stdSimplexUliftIso 0).hom ≫ SSet.const (ULift.up ((X.map (toZero ((consFunctor n).obj
    (⦋0⦌, K.unop))).op).app (op ⦋0⦌) x)) ≫ φ.app (op ((consFunctor n).obj (⦋0⦌, K.unop))) = _
  refine congrArg ((SSet.stdSimplexUliftIso 0).hom ≫ ·) ((SSet.const_comp _ _).trans
    (congrArg SSet.const ?_))
  exact congrArg (fun t => t.app (op ⦋0⦌) (ULift.up x))
    (φ.naturality (toZero ((consFunctor n).obj (⦋0⦌, K.unop))).op)

/-- The lifted spaces of arrows map to the spaces of arrows of a target of the lift. -/
def homSpaceTo (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) (x y : X.Obj) :
    X.homSpace x y ⋙ SSet.uliftFunctor.{u} ⟶
      Y.homSpace (objMap φ (ULift.up x)) (objMap φ (ULift.up y)) where
  app K := hoPullbackUliftTo (φ.app _) (SSet.stdSimplexUliftIso 0).hom
    ((SSet.tensorUliftIso _ _).hom ≫ (φ.app _ ⊗ₘ φ.app _))
    (hom_ext _ _ (φ.naturality _) (φ.naturality _))
    (hom_ext _ _ (map_objPoint φ x K) (map_objPoint φ y K))
  naturality _ _ θ := map_hoPullbackUliftTo (ha := (NatTrans.naturality _ θ).symm)
    (hb := (NatTrans.naturality _ θ).symm) (ha' := (NatTrans.naturality _ θ).symm)
    (hb' := (NatTrans.naturality _ θ).symm) (φ.naturality _) rfl
    (hom_ext _ _
      (congrArg (SSet.uliftFunctor.{u}.map (fst _ _) ≫ ·) (φ.naturality _))
      (congrArg (SSet.uliftFunctor.{u}.map (snd _ _) ≫ ·) (φ.naturality _)))

/-- Isomorphisms induce isomorphisms of the spaces of arrows. -/
theorem isIso_homSpaceTo (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) [IsIso φ] (x y : X.Obj) :
    IsIso (homSpaceTo φ x y) := by
  have h (L : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : IsIso (φ.app L) := inferInstance
  have : ∀ K, IsIso ((homSpaceTo φ x y).app K) := fun K =>
    have h0 := h (op ((consFunctor n).obj (⦋0⦌, K.unop)))
    @isIso_hoPullbackUliftTo _ _ _ _ _ _ _ _ _ _ (φ.app _) (SSet.stdSimplexUliftIso 0).hom
      ((SSet.tensorUliftIso _ _).hom ≫ (φ.app _ ⊗ₘ φ.app _)) (h _) inferInstance
      (IsIso.comp_isIso' inferInstance (@tensor_isIso _ _ _ _ _ _ _ _ h0 _ h0)) _ _
  exact NatIso.isIso_of_isIso_app _

/-- The arrows underlying the images. -/
theorem homSpaceTo_fst (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) (x y : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (homSpaceTo φ x y).app K ≫ (homSpaceArrow Y _ _).app K =
      SSet.uliftFunctor.{u}.map ((homSpaceArrow X x y).app K) ≫
        φ.app (op ((consFunctor n).obj (⦋1⦌, K.unop))) :=
  hoPullbackUliftTo_fst _ _ _ _ _

/-- Identity arrows are carried to identity arrows. -/
theorem objMap_homSpaceTo_idHom (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) (x : X.Obj) :
    objMap (homSpaceTo φ x x) (ULift.up (X.idHom x)) = Y.idHom (objMap φ (ULift.up x)) := by
  refine Eq.trans (b := SSet.yonedaEquiv ((SSet.stdSimplexUliftIso.{u} 0).inv ≫
    SSet.uliftFunctor.{u}.map (hoPullback.lift _) ≫ (homSpaceTo φ x x).app _)) rfl ?_
  refine congrArg SSet.yonedaEquiv ?_
  refine (congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (map_lift_hoPullbackUlift _))).trans (hoPullback.lift_map _ _ _ _ _ _))).trans
      ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ ?_ ?_))
  · refine (congrArg ((SSet.stdSimplexUliftIso 0).inv ≫ ·) ?_).trans (Iso.inv_hom_id_assoc _ _)
    exact ((congrArg (· ≫ _) (SSet.uliftFunctor.{u}.map_comp _ _)).trans
      (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) (φ.naturality _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (map_objPoint φ x (op (zeroIndex n)))).trans (Category.assoc _ _ _))))
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The lifted composition witnesses. -/
def compSpaceTo (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) (x y z : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.uliftFunctor.{u}.obj ((X.compSpace x y z).obj K) ⟶ (Y.compSpace (objMap φ (ULift.up x))
      (objMap φ (ULift.up y)) (objMap φ (ULift.up z))).obj K :=
  hoPullbackUliftTo (φ.app _) (SSet.stdSimplexUliftIso 0).hom ((SSet.tensorUliftIso _ _).hom ≫
      (φ.app _ ⊗ₘ ((SSet.tensorUliftIso _ _).hom ≫ (φ.app _ ⊗ₘ φ.app _))))
    (hom_ext _ _ (φ.naturality _)
      (hom_ext _ _ (φ.naturality _) (φ.naturality _)))
    (hom_ext _ _ (map_objPoint φ x K)
      (hom_ext _ _ (map_objPoint φ y K) (map_objPoint φ z K)))

/-- The vertices of a side of a triangle. -/
private theorem map_const_δ {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (j : Fin 3) (i : Fin 2)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (j.succAbove i)).op).app K =
      (X.curry.δ j).app K ≫ (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app K := by
  rw [← NatTrans.comp_app, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
  rfl

/-- The sides of the lifted composition witnesses. -/
theorem map_sides (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) (x y z : X.Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.uliftFunctor.{u}.map ((X.compFirst x y z).app K) ≫ (homSpaceTo φ x y).app K =
        compSpaceTo φ x y z K ≫ (Y.compFirst _ _ _).app K ∧
      SSet.uliftFunctor.{u}.map ((X.compSecond x y z).app K) ≫ (homSpaceTo φ y z).app K =
        compSpaceTo φ x y z K ≫ (Y.compSecond _ _ _).app K ∧
      SSet.uliftFunctor.{u}.map ((X.compComposite x y z).app K) ≫ (homSpaceTo φ x z).app K =
        compSpaceTo φ x y z K ≫ (Y.compComposite _ _ _).app K := by
  refine ⟨?_, ?_, ?_⟩ <;>
  refine map_hoPullbackUliftTo (ha := ?_) (hb := ?_) (ha' := ?_) (hb' := ?_) (φ.naturality _) rfl
    (hom_ext _ _ rfl rfl)
  exacts [hom_ext _ _ (map_const_δ X 2 0 K) (map_const_δ X 2 1 K), hom_ext _ _ rfl rfl,
    hom_ext _ _ (map_const_δ Y 2 0 K) (map_const_δ Y 2 1 K), hom_ext _ _ rfl rfl,
    hom_ext _ _ (map_const_δ X 0 0 K) (map_const_δ X 0 1 K), hom_ext _ _ rfl rfl,
    hom_ext _ _ (map_const_δ Y 0 0 K) (map_const_δ Y 0 1 K), hom_ext _ _ rfl rfl,
    hom_ext _ _ (map_const_δ X 1 0 K) (map_const_δ X 1 1 K), hom_ext _ _ rfl rfl,
    hom_ext _ _ (map_const_δ Y 1 0 K) (map_const_δ Y 1 1 K), hom_ext _ _ rfl rfl]

end Arrows

end FurtherProofs.TVRT

namespace AdditionalLemmas

open FurtherProofs.TVRT

variable {Z : NUpleSimplicialSpace.{0} 1} {W : NUpleSimplicialSpace.{u} 1}
  (φ : Z ⋙ SSet.uliftFunctor.{u} ⟶ W)

/-- The functor from the homotopy category of a small space to that of a target of its lift. -/
def hoCatLift : hoCat Z ⥤ hoCat W :=
  hoCat.lift (fun x => hoCat.mk (objMap φ (ULift.up x)))
    (fun x y => Quot.lift (fun a => hoCat.homMk (objMap (homSpaceTo φ x y) (ULift.up a)))
      fun _ _ h => hoCat.homMk_eq_of_isEquivalentObj (congrArg
        (fun c => SSet.mapπ₀ ((homSpaceTo φ x y).app (op (zeroIndex 0))) (uliftπ₀ c)) h))
    (fun x => by
      change hoCat.homMk (objMap (homSpaceTo φ x x) (ULift.up (Z.idHom x))) = _
      rw [objMap_homSpaceTo_idHom, hoCat.homMk_idHom])
    fun x y z t => by
      obtain ⟨h1, h2, h3⟩ := map_sides φ x y z (op (zeroIndex 0))
      let t' : (W.compSpace _ _ _).Obj :=
        (compSpaceTo φ x y z (op (zeroIndex 0))).app (op ⦋0⦌) (ULift.up t)
      have e1 : objMap (homSpaceTo φ x y) (ULift.up (objMap (Z.compFirst x y z) t)) =
          objMap (W.compFirst _ _ _) t' :=
        congrArg (fun g => g.app (op ⦋0⦌) (ULift.up t)) h1
      have e2 : objMap (homSpaceTo φ y z) (ULift.up (objMap (Z.compSecond x y z) t)) =
          objMap (W.compSecond _ _ _) t' :=
        congrArg (fun g => g.app (op ⦋0⦌) (ULift.up t)) h2
      have e3 : objMap (homSpaceTo φ x z) (ULift.up (objMap (Z.compComposite x y z) t)) =
          objMap (W.compComposite _ _ _) t' :=
        congrArg (fun g => g.app (op ⦋0⦌) (ULift.up t)) h3
      change hoCat.homMk (objMap (homSpaceTo φ x y) _) ≫ hoCat.homMk (objMap (homSpaceTo φ y z) _) =
        hoCat.homMk (objMap (homSpaceTo φ x z) _)
      rw [e1, e2, e3]
      exact hoCat.homMk_comp t'

/-- The functor on the class of an arrow. -/
theorem hoCatLift_map_homMk {x y : Z.Obj} (a : (Z.homSpace x y).Obj) :
    (hoCatLift φ).map (hoCat.homMk a) = hoCat.homMk (objMap (homSpaceTo φ x y) (ULift.up a)) :=
  hoCat.lift_map_homMk _ _ _ _ a

end AdditionalLemmas

end
