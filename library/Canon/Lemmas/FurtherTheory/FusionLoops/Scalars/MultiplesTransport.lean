import Canon.Lemmas.FurtherTheory.FusionLoops.Arrows.Vertical
import Canon.Lemmas.FurtherTheory.FusionLoops.Families.HoPullback
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.Transfer
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.Vertical

/-!
# Transport of multiples

* `twoHomMap`: a map carries products to products, the ends named.
* `of_twoHomMap`: a map that is an equivalence on the 3-morphisms carries products back.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace
  _root_.TensorCat TensorCat

open BraidedDualizability.Reading

open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion

section Maps

variable {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

variable (Z : C ⟶ D) {x' y' : (D.obj (1 : ℕ)).Obj} (hx : objMap (Z.app (1 : ℕ)) x = x')
  (hy : objMap (Z.app (1 : ℕ)) y = y') {k k' : ((D.obj (1 : ℕ)).homSpace x' y').Obj}
  (hk : objMap (homSpaceMapOfEq (Z.app (1 : ℕ)) hx hy) f = k)
  (hk' : objMap (homSpaceMapOfEq (Z.app (1 : ℕ)) hx hy) f' = k')

/-- A map carries products to products, the ends named. -/
theorem IsUnitMultiple.twoHomMap {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
    {φ : a ⟶ a} {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple
      ((hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) (Z.naturality _))).map φ)
      ((hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).map η)
      ((hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).map θ) := by
  subst hx hy hk hk'
  exact H.map Z

/-- A map that is an equivalence on the 3-morphisms carries products back. -/
theorem IsUnitMultiple.of_twoHomMap (hC : IsSymmetricMonoidalComplete C)
    (hD : IsSymmetricMonoidalComplete D)
    [(hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).IsEquivalence]
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (ψ : a ⟶ a)
    {c : hoCat (closedTwoZero (C.obj (0 : ℕ)))}
    (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj c ≅ a)
    {g h : hoCat (((D.obj (1 : ℕ)).homSpace x' y').homSpace k k')} {η θ : g ⟶ h}
    (H : IsUnitMultiple
      ((hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) (Z.naturality _))).map ψ) η θ) :
    IsUnitMultiple ψ
      ((hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).inv.map η)
      ((hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).inv.map θ) := by
  let e := (hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).asEquivalence
  obtain ⟨θ₀, h₀⟩ := exists_isUnitMultiple hC ψ (e.inverse.map η)
    ((hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).mapIso
      (nonempty_iso_closedTwoZero (hC.2 (0 : ℕ)).1 hC.1.isWeakEquivalence_toUnit_obj_zero _
        c).some ≪≫ i)
  have h₁ := H.comp hD (e.counit.app g) (e.counitInv.app h)
  rw [← e.fun_inv_map, ← e.fun_inv_map] at h₁
  have h₂ : θ₀ = e.inverse.map θ :=
    e.functor.map_injective ((h₀.twoHomMap Z hx hy hk hk').unique hD h₁)
  exact h₂ ▸ h₀

end Maps

/-- Composition with an invertible arrow last is an equivalence. -/
theorem isEquivalence_compositionFunctor_right {Y : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) {a b c : Y.Obj} (j : (Y.homSpace b c).Obj)
    [IsIso (hoCat.homMk j)] :
    (Prod.sectL (hoCat (Y.homSpace a b)) (hoCat.mk j) ⋙
      FusionFieldTheory.Core.compositionFunctor a b c hY).IsEquivalence :=
  isEquivalence_compRight (n := 0) hY j

/-- Composition with an invertible arrow first is an equivalence. -/
theorem isEquivalence_compositionFunctor_left {Y : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) {a b c : Y.Obj} (j : (Y.homSpace a b).Obj)
    [IsIso (hoCat.homMk j)] :
    (Prod.sectR (hoCat.mk j) (hoCat (Y.homSpace b c)) ⋙
      FusionFieldTheory.Core.compositionFunctor a b c hY).IsEquivalence :=
  isEquivalence_compLeft (n := 0) hY j

section Ends

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {x y : (C.obj (1 : ℕ)).Obj} {f f' f'' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

include hC

/-- Composition with a fixed 2-morphism before takes products to products. -/
theorem IsUnitMultiple.compositionFunctor_left
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' f'')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ)
    {l l' : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} (ξ : l ⟶ l') :
    IsUnitMultiple φ
      ((FusionFieldTheory.Core.compositionFunctor f f' f''
        (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)).map (Prod.mkHom ξ η))
      ((FusionFieldTheory.Core.compositionFunctor f f' f''
        (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)).map (Prod.mkHom ξ θ)) := by
  have := FusionFieldTheory.Core.isEquivalence_witnessPair f f' f''
    (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)
  let e := (FusionFieldTheory.Core.witnessPair f f' f'').asEquivalence
  have hp : ∀ (μ : g ⟶ h), (FusionFieldTheory.Core.witnessPair f f' f'').map
      (e.inverse.map (Prod.mkHom ξ μ)) = e.counit.app _ ≫ Prod.mkHom ξ μ ≫ e.counitInv.app _ :=
    fun μ => e.fun_inv_map _ _ _
  refine (isUnitMultiple_compComposite hC (e.inverse.map (Prod.mkHom ξ η))
    (e.inverse.map (Prod.mkHom ξ θ)) φ).2
    ((congrArg Prod.fst (hp η)).trans (congrArg Prod.fst (hp θ)).symm) ?_
  rw [show (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f'')).map
      (e.inverse.map (Prod.mkHom ξ η)) = _ from congrArg Prod.snd (hp η),
    show (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f'')).map
      (e.inverse.map (Prod.mkHom ξ θ)) = _ from congrArg Prod.snd (hp θ)]
  exact H.comp hC _ _

end Ends

section Paths

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The constant paths of every level. -/
def pathGammaConst : C ⟶ pathGamma C where
  app m :=
    { app := fun M => pathSpace.const ((C.obj m).obj M)
      naturality := fun _ _ φ => (pathSpace.const_map ((C.obj m).map φ)).symm }
  naturality _ _ f := by
    ext M : 2
    exact (pathSpace.const_map ((C.map f).app M)).symm

/-- Evaluation undoes the constant paths. -/
theorem pathGammaConst_ev (i : Fin 2) (m : SegalGamma) :
    (pathGammaConst C).app m ≫ (pathGamma.ev C i).app m = 𝟙 (C.obj m) :=
  NatTrans.ext (funext fun M => pathSpace.const_ev ((C.obj m).obj M) i)

variable {C} (hC : IsSymmetricMonoidalComplete C)

include hC

/-- The paths form a symmetric monoidal complete 3-fold Segal space. -/
theorem isSymmetricMonoidalComplete_pathGamma : IsSymmetricMonoidalComplete (pathGamma C) := by
  have kP : ∀ m M, SSet.KanComplex (((pathGamma C).obj m).obj M) := fun m M =>
    have : SSet.KanComplex ((C.obj m).obj M) := (hC.2 m).2.1 M.unop
    kanComplex_pathSpace _
  refine CobordismLow.Local.isSymmetricMonoidalComplete_of_levelwise (pathGammaConst C) hC kP
    fun m M => ?_
  refine (isWeakEquivalence_pathSpace_ev ((C.obj m).obj M) 0).of_comp_right ?_
  have : pathSpace.const ((C.obj m).obj M) ≫ pathSpace.ev _ 0 = 𝟙 _ := pathSpace.const_ev _ 0
  rw [show ((pathGammaConst C).app m).app M = pathSpace.const _ from rfl, this]
  exact isWeakEquivalence_of_isIso _

variable {u u' : (C.obj (1 : ℕ)).Obj}

omit hC in
/-- An endomorphism of a closed 2-morphism is the conjugate of the image of its constant path. -/
theorem exists_conj_pathGammaConst (i : Fin 2)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) :
    ∃ j : (hoCat.map (closedTwoMap ((pathGamma.ev C i).app (0 : ℕ)) ((pathGamma.ev C i).app (1 : ℕ))
        ((pathGamma.ev C i).naturality _))).obj
        ((hoCat.map (closedTwoMap ((pathGammaConst C).app (0 : ℕ)) ((pathGammaConst C).app (1 : ℕ))
          ((pathGammaConst C).naturality _))).obj a) ≅ a,
      φ = j.inv ≫ (hoCat.map (closedTwoMap ((pathGamma.ev C i).app (0 : ℕ))
          ((pathGamma.ev C i).app (1 : ℕ)) ((pathGamma.ev C i).naturality _))).map
        ((hoCat.map (closedTwoMap ((pathGammaConst C).app (0 : ℕ))
          ((pathGammaConst C).app (1 : ℕ)) ((pathGammaConst C).naturality _))).map φ) ≫ j.hom := by
  have e : closedTwoMap ((pathGammaConst C).app (0 : ℕ)) ((pathGammaConst C).app (1 : ℕ))
      ((pathGammaConst C).naturality (SegalGamma.unitHom (1 : ℕ))) ≫
        closedTwoMap ((pathGamma.ev C i).app (0 : ℕ)) ((pathGamma.ev C i).app (1 : ℕ))
          ((pathGamma.ev C i).naturality (SegalGamma.unitHom (1 : ℕ))) = 𝟙 _ :=
    relHomMap_comp_eq_id _ _ _ _ _ _
      (relHomMap_comp_eq_id _ _ _ _ _ _ (pathGammaConst_ev C i _) (pathGammaConst_ev C i _))
      (relHomMap_comp_eq_id _ _ _ _ _ _ (pathGammaConst_ev C i _) (pathGammaConst_ev C i _))
  let w := hoCatCompIso e
  exact ⟨w.app a, ((Iso.inv_comp_eq _).2 (w.hom.naturality φ)).symm⟩

/-- Products pass from the images of paths at one end to those at the other. -/
theorem IsUnitMultiple.pathEnds {p q : ((pathGamma C).obj (1 : ℕ)).Obj}
    {k k' : (((pathGamma C).obj (1 : ℕ)).homSpace p q).Obj} {x y x' y' : (C.obj (1 : ℕ)).Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {l l' : ((C.obj (1 : ℕ)).homSpace x' y').Obj}
    (hx : objMap ((pathGamma.ev C 0).app (1 : ℕ)) p = x)
    (hy : objMap ((pathGamma.ev C 0).app (1 : ℕ)) q = y)
    (hk : objMap (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) hx hy) k = f)
    (hk' : objMap (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) hx hy) k' = f')
    (hx' : objMap ((pathGamma.ev C 1).app (1 : ℕ)) p = x')
    (hy' : objMap ((pathGamma.ev C 1).app (1 : ℕ)) q = y')
    (hl : objMap (homSpaceMapOfEq ((pathGamma.ev C 1).app (1 : ℕ)) hx' hy') k = l)
    (hl' : objMap (homSpaceMapOfEq ((pathGamma.ev C 1).app (1 : ℕ)) hx' hy') k' = l')
    [(hoCat.map
      (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) hx hy hk hk')).IsEquivalence]
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ
      ((hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 1).app (1 : ℕ)) hx' hy' hl hl')).map
        ((hoCat.map
          (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) hx hy hk hk')).inv.map η))
      ((hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C 1).app (1 : ℕ)) hx' hy' hl hl')).map
        ((hoCat.map
          (HigherFusion.twoHomMap ((pathGamma.ev C 0).app (1 : ℕ)) hx hy hk hk')).inv.map θ)) := by
  obtain ⟨-, -, -, -, i, -⟩ := id H
  obtain ⟨c₀, e₀⟩ := exists_conj_pathGammaConst (C := C) 0 φ
  obtain ⟨c₁, e₁⟩ := exists_conj_pathGammaConst (C := C) 1 φ
  let κ := hoCat.map (closedTwoMap ((pathGammaConst C).app (0 : ℕ))
    ((pathGammaConst C).app (1 : ℕ))
    ((pathGammaConst C).naturality (SegalGamma.unitHom (1 : ℕ))))
  have H₁ := H.conj c₀
  rw [e₀] at H₁
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at H₁
  have e : hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ)))) ⋙ κ =
      hoCat.map (closedTwoZeroMap ((pathGammaConst C).app (0 : ℕ))) ⋙
        hoCat.map (closedTwoUnit ((pathGamma C).map (SegalGamma.unitHom (1 : ℕ)))) :=
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
      (closedTwoUnit_comp_closedTwoMap _ _ _)).trans (hoCat.map_comp _ _))
  have H₂ := IsUnitMultiple.of_twoHomMap (pathGamma.ev C 0) hx hy hk hk'
    (isSymmetricMonoidalComplete_pathGamma hC) hC (κ.map φ)
    (eqToIso (Functor.congr_obj e _).symm ≪≫ κ.mapIso i) H₁
  have H₃ := (H₂.twoHomMap (pathGamma.ev C 1) hx' hy' hl hl').conj c₁.symm
  rwa [Iso.symm_hom, Iso.symm_inv, ← e₁] at H₃

end Paths

end HigherFusion

end

end FurtherTheory.FusionLoops
