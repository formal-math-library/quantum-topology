import Canon.Lemmas.FurtherTheory.FusionLoops.DoubleLoops.LabelFunctor
import Canon.Lemmas.FurtherTheory.FusionLoops.ModelLoops
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.RegularHom

/-!
# 1-morphisms from a unit to itself

A 1-morphism from a unit to itself in the fully dualizable part of the target of framed theories is
a finite semisimple bimodule category over vector spaces, up to equivalence: the 2-morphisms from
the identity to it are the objects of this category.

## Main results

* `FurtherTheory.exists_linearComparison_unitArrow`
-/

noncomputable section

namespace FurtherTheory

namespace FusionLoops

open FurtherTheory.FusionLoops

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace
  _root_.HigherFusion _root_.TensorCat TensorCat _root_.FusionFieldTheory FusionFieldTheory
  BraidedDualizability.Reading

open TCPresentation (homSpaceArrow)

open scoped Bicategory CategoryTheory.Prod

section Vect

open MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

set_option backward.isDefEq.respectTransparency false in
/-- Every object of a bimodule category over `Vect` on both sides is, up to isomorphism, the
image of the one-dimensional space under a bimodule functor. -/
theorem exists_bimoduleFunctor_unit_iso
    (Q : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k)) (q : Q.carrier) :
    ∃ χ : FinBimodCat.regular (FinTensorCat.vect k) ⟶ Q,
      Nonempty (χ.toFunctor.obj (𝟙_ (FinTensorCat.vect k).carrier) ≅ q) := by
  let R := FinBimodCat.regular (FinTensorCat.vect k)
  let : MonoidalLeftAction (FGModuleCat.{w} k) Q.carrier := Q.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} k) Q.carrier := Q.rightAction
  let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) Q.carrier := Q.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} k) R.carrier := R.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} k) R.carrier := R.rightAction
  let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) R.carrier := R.bimodule
  obtain ⟨χ, hχ⟩ := FiniteModules.exists_bimoduleFunctor_of_isRightExactLinear
    (M := R.carrier) (N := Q.carrier)
    (FinBimodCat.regular (FinTensorCat.vect k)).leftAction_bilinear Q.leftAction_bilinear
    (FinBimodCat.regular (FinTensorCat.vect k)).rightAction_bilinear Q.rightAction_bilinear
    (Q.leftAction_bilinear.2 q)
  refine ⟨χ, ⟨?_⟩⟩
  exact eqToIso (congrArg (fun F => F.obj (𝟙_ (FinTensorCat.vect k).carrier)) hχ) ≪≫
    λₗ[(FinTensorCat.vect k).carrier] q

end Vect

namespace HigherFusion

section Arrows

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- At a vertex of a level. -/
theorem homSpaceArrow_app_homSpaceMapOfEq (f : X ⟶ Y) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : objMap f x = x') (hy : objMap f y = y') (K : (Fin n → SimplexCategory)ᵒᵖ)
    (v : ((X.homSpace x y).obj K) _⦋0⦌) :
    ((homSpaceArrow Y x' y').app K).app (op ⦋0⦌)
        (((homSpaceMapOfEq f hx hy).app K).app (op ⦋0⦌) v) =
      (((curryMap f).app (op ⦋1⦌)).app K).app (op ⦋0⦌)
        (((homSpaceArrow X x y).app K).app (op ⦋0⦌) v) :=
  congrArg (fun t => (t.app K).app (op ⦋0⦌) v) (homSpaceMapOfEq_comp_homSpaceArrow f hx hy)

/-- The two ends of a path lie in one component. -/
theorem π₀_mk_pathSpace_ev (Z : SSet.{0}) (d : (pathSpace Z) _⦋0⦌) :
    SSet.π₀.mk ((pathSpace.ev Z 0).app (op ⦋0⦌) d) =
      SSet.π₀.mk ((pathSpace.ev Z 1).app (op ⦋0⦌) d) := by
  have he : ∀ i, SSet.yonedaEquiv.symm d ≫ pathSpace.ev Z i =
      SSet.const ((pathSpace.ev Z i).app (op ⦋0⦌) d) := fun i => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1 ⟨_, he 0, he 1⟩
  exact SSet.π₀.sound e

end Arrows

section Ends

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {x y : (C.obj (1 : ℕ)).Obj} {f f' f'' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

include hC

/-- The 2-morphisms into equivalent targets correspond, products included. -/
theorem exists_multiples_equivalence_target
    (h : IsEquivalentObj ((C.obj (1 : ℕ)).homSpace x y) f' f'') :
    ∃ T : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤
        hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f''),
      T.IsEquivalence ∧ ∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
        {g g'} (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (T.map η) (T.map θ) := by
  have hX := isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y
  obtain ⟨j₀⟩ := hoCat.nonempty_iso_of_isEquivalentObj h
  obtain ⟨j, hj⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice j₀.hom
  have : IsIso (hoCat.homMk j) := hj ▸ j₀.isIso_hom
  exact ⟨_, isEquivalence_compositionFunctor_right hX (a := f) j,
    fun φ _ _ η θ H => H.compositionFunctor hC (𝟙 (hoCat.mk j))⟩

/-- The 2-morphisms out of equivalent sources correspond, products included. -/
theorem exists_multiples_equivalence_source
    (h : IsEquivalentObj ((C.obj (1 : ℕ)).homSpace x y) f f') :
    ∃ T : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' f'') ⥤
        hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f''),
      T.IsEquivalence ∧ ∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
        {g g'} (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (T.map η) (T.map θ) := by
  have hX := isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y
  obtain ⟨j₀⟩ := hoCat.nonempty_iso_of_isEquivalentObj h
  obtain ⟨j, hj⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice j₀.hom
  have : IsIso (hoCat.homMk j) := hj ▸ j₀.isIso_hom
  exact ⟨_, isEquivalence_compositionFunctor_left hX (c := f'') j,
    fun φ _ _ η θ H => H.compositionFunctor_left hC (𝟙 (hoCat.mk j))⟩

end Ends

section Paths

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {u u' : (C.obj (1 : ℕ)).Obj}

include hC

/-- An object of the paths lies over a given arrow up to equivalence. -/
theorem exists_path_arrow {γ : ((pathGamma C).obj (1 : ℕ)).Obj}
    (h₀ : objMap ((pathGamma.ev C 0).app (1 : ℕ)) γ = u) (w : ((C.obj (1 : ℕ)).homSpace u u).Obj) :
    ∃ k : (((pathGamma C).obj (1 : ℕ)).homSpace γ γ).Obj,
      IsEquivalentObj ((C.obj (1 : ℕ)).homSpace u u) w
        (objMap (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) h₀ h₀) k) := by
  have hw : IsWeakEquivalence
      ((homSpaceMapOfEq (pathUple.ev (C.obj (1 : ℕ)) 0) h₀ h₀).app (op (zeroIndex 2))) :=
    FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev (hC.2 (1 : ℕ)) 0 h₀ h₀ _
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk w)
  obtain ⟨k, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨k, (isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) u u) _ _).2 hc.symm⟩

omit hC in
/-- The arrows underneath the two ends of a path of arrows lie in one component. -/
theorem π₀_mk_homSpaceArrow_pathEnds {γ : ((pathGamma C).obj (1 : ℕ)).Obj}
    (h₀ : objMap ((pathGamma.ev C 0).app (1 : ℕ)) γ = u)
    (h₁ : objMap ((pathGamma.ev C 1).app (1 : ℕ)) γ = u')
    (k : (((pathGamma C).obj (1 : ℕ)).homSpace γ γ).Obj) :
    SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow _ u' u')
        (objMap (homSpaceMapOfEq ((pathGamma.ev C 1).app (1 : ℕ)) h₁ h₁) k)) =
      SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow _ u u)
        (objMap (homSpaceMapOfEq ((pathGamma.ev C 0).app (1 : ℕ)) h₀ h₀) k)) :=
  (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq _ h₁ h₁ (op (zeroIndex 2)) k)).trans
    ((π₀_mk_pathSpace_ev _ _).symm.trans
      (congrArg SSet.π₀.mk (homSpaceArrow_app_homSpaceMapOfEq _ h₀ h₀ (op (zeroIndex 2)) k)).symm)

/-- Along a path from `u` to `u'` the 2-morphisms from the identity of `u` to an arrow become
those from the identity of `u'` to an arrow in the same component, products included. -/
theorem exists_multiples_equivalence_of_isEquivalentObj
    (h : IsEquivalentObj (C.obj (1 : ℕ)) u u') (w : ((C.obj (1 : ℕ)).homSpace u u).Obj) :
    ∃ (w' : ((C.obj (1 : ℕ)).homSpace u' u').Obj)
      (T : hoCat (((C.obj (1 : ℕ)).homSpace u u).homSpace ((C.obj (1 : ℕ)).idHom u) w) ⥤
        hoCat (((C.obj (1 : ℕ)).homSpace u' u').homSpace ((C.obj (1 : ℕ)).idHom u') w')),
      SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow _ u' u') w') =
          SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow _ u u) w) ∧
      T.IsEquivalence ∧ ∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a)
        {g g'} (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (T.map η) (T.map θ) := by
  obtain ⟨γ, h₀, h₁⟩ := FusionFieldTheory.Core.exists_pathUple_obj (hC.2 (1 : ℕ)) h
  obtain ⟨k, hk⟩ := exists_path_arrow hC (γ := γ) h₀ w
  obtain ⟨T₀, hT₀, hm⟩ := exists_multiples_equivalence_target hC
    (f := (C.obj (1 : ℕ)).idHom u) hk
  let F := fun (i : Fin 2) {v : (C.obj (1 : ℕ)).Obj}
      (hv : objMap ((pathGamma.ev C i).app (1 : ℕ)) γ = v) =>
    hoCat.map (HigherFusion.twoHomMap ((pathGamma.ev C i).app (1 : ℕ)) hv hv
      (f := ((pathGamma C).obj (1 : ℕ)).idHom γ) (f' := k) (objMap_homSpaceMapOfEq_idHom _ hv) rfl)
  have hF : ∀ (i : Fin 2) {v : (C.obj (1 : ℕ)).Obj}
      (hv : objMap ((pathGamma.ev C i).app (1 : ℕ)) γ = v), (F i hv).IsEquivalence :=
    fun i {v} hv =>
    FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq
      (isCompleteNFoldSegal_homSpace ((isSymmetricMonoidalComplete_pathGamma hC).2 (1 : ℕ)) γ γ)
      (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) v v)
      (FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev (hC.2 (1 : ℕ)) i hv hv) _ _
  have := hF 0 h₀
  have := hF 1 h₁
  refine ⟨_, T₀ ⋙ (F 0 h₀).inv ⋙ F 1 h₁,
    (π₀_mk_homSpaceArrow_pathEnds h₀ h₁ k).trans (HigherCat.Bridge.π₀_mk_app_eq
      ((TCPresentation.homSpaceArrow _ u u).app (op (zeroIndex 2)))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) u u) _ _).1 hk).symm),
    inferInstance, fun {a} φ {g g'} η θ H => ?_⟩
  exact @IsUnitMultiple.pathEnds C hC γ γ (((pathGamma C).obj (1 : ℕ)).idHom γ) k u u u' u' _ _ _ _
    h₀ h₀ (objMap_homSpaceMapOfEq_idHom _ h₀) rfl h₁ h₁ (objMap_homSpaceMapOfEq_idHom _ h₁) rfl
    (hF 0 h₀) _ _ _ _ _ _ (hm φ η θ H)

end Paths

section Presentation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)
  (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ))

/-- The product of a scalar label with a transformation is its multiple. -/
theorem scalarLabel_whisker (z : ℂ)
    {f f' : FinBimodCat.regular (FinTensorCat.vect ℂ) ⟶ M} (b : f ⟶ f') :
    scalarLabel z ▷ f ≫ 𝟙 (FinBimodCat.regular (FinTensorCat.vect ℂ)) ◁ b =
      (λ_ f).hom ≫ (z • b) ≫ (λ_ f').inv := by
  refine BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => ?_))
  have : Functor.Linear ℂ f.toFunctor := f.isRightExactLinear.2.1
  have : f.toFunctor.Additive := f.isRightExactLinear.1
  change f.toFunctor.map (z • 𝟙 m) ≫ b.1.app m = 𝟙 _ ≫ (z • b.1.app m) ≫ 𝟙 _
  rw [f.toFunctor.map_smul, f.toFunctor.map_id, Linear.smul_comp, Category.id_comp,
    Category.id_comp, Category.comp_id]

/-- A product with the scalar `z` is carried to `z` times the label. -/
theorem inv_map_eq_smul {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {z : ℂ} (hφ : IsUnitMultiple φ (vectScalar P 1) (vectScalar P z))
    {g h : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect ℂ)))
      (P.one M))} {η θ : g ⟶ h} (H : IsUnitMultiple φ η θ) :
    haveI := isEquivalence_threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M
    (threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M).inv.map θ =
      z • (threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M).inv.map η := by
  have := isEquivalence_threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M
  have hC := P.monoidal
  let R := FinBimodCat.regular (FinTensorCat.vect ℂ)
  let F := threeFunctor P R M
  let e := F.asEquivalence
  obtain ⟨i, hi⟩ := exists_compositionFunctor_iso P R R M
  have key : ∀ {f f' : R ⟶ M} (b : f ⟶ f'), IsUnitMultiple φ (F.map b) (F.map (z • b)) := by
    intro f f' b
    have h₂ := hφ.compositionFunctor hC (F.map b)
    have conj : ∀ w : ℂ, (i (𝟙 R) f).inv ≫
        (Core.compositionFunctor (P.one R) (P.one R) (P.one M)
          (isCompleteNFoldSegal_oneHom P _ _)).map (Prod.mkHom (vectScalar P w) (F.map b)) ≫
        (i (𝟙 R) f').hom = F.map (λ_ f).hom ≫ F.map (w • b) ≫ F.map (λ_ f').inv := fun w => by
      rw [← F.map_comp, ← F.map_comp, ← scalarLabel_whisker M w b, Iso.inv_comp_eq]
      exact hi (scalarLabel w) b
    have h₃ := h₂.comp hC (i (𝟙 R) f).inv (i (𝟙 R) f').hom
    have h₄ := (conj 1 ▸ conj z ▸ h₃ : IsUnitMultiple φ
      (F.map (λ_ f).hom ≫ F.map ((1 : ℂ) • b) ≫ F.map (λ_ f').inv)
      (F.map (λ_ f).hom ≫ F.map (z • b) ≫ F.map (λ_ f').inv)).comp hC
        (F.map (λ_ f).inv) (F.map (λ_ f').hom)
    rw [one_smul] at h₄
    simpa only [Category.assoc, ← F.map_comp, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc] using h₄
  have h₅ := H.comp hC (e.counit.app g) (e.counitInv.app h)
  rw [← e.fun_inv_map, ← e.fun_inv_map] at h₅
  exact F.map_injective (h₅.unique hC (key _))

/-- Evaluation at the one-dimensional space is an equivalence. -/
theorem isEquivalence_evalAt_unit :
    (ArrowModule.evalAt M (M := FinBimodCat.regular (FinTensorCat.vect ℂ))
      (MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier)).IsEquivalence := by
  let o : (FinBimodCat.regular (FinTensorCat.vect ℂ)).carrier :=
    MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier
  have : (ArrowModule.orbit o).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (NatIso.ofComponents (fun c : (FinTensorCat.vect ℂ).carrier =>
        (MonoidalCategory.leftUnitor c).symm)
        fun {c d : (FinTensorCat.vect ℂ).carrier} g =>
          MonoidalCategory.leftUnitor_inv_naturality g :
        𝟭 (FinTensorCat.vect ℂ).carrier ≅ ArrowModule.orbit o)
      (CategoryTheory.Equivalence.refl (C := (FinTensorCat.vect ℂ).carrier)).isEquivalence_functor
  exact { faithful := ArrowModule.faithful_evalAt (N := M) o
          full := ArrowModule.full_evalAt (N := M) o
          essSurj := ⟨fun q => by
            obtain ⟨χ, ⟨i⟩⟩ := exists_bimoduleFunctor_unit_iso M q
            exact ⟨χ, ⟨i⟩⟩⟩ }

/-- The 2-morphisms out of the identity bimodule category of vector spaces into `M` form a
category equivalent to `M`, products with scalars going to multiples. -/
theorem exists_equivalence_multiples :
    ∃ G : hoCat (twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect ℂ)))
        (P.one M)) ⥤ M.carrier,
      G.IsEquivalence ∧
        ∀ {a : hoCat (closedTwo (A.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) (z : ℂ),
          IsUnitMultiple φ (vectScalar P 1) (vectScalar P z) →
            ∀ {g h} (η θ : g ⟶ h), IsUnitMultiple φ η θ → G.map θ = z • G.map η := by
  have := isEquivalence_threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M
  have := isEquivalence_evalAt_unit M
  refine ⟨(threeFunctor P (FinBimodCat.regular (FinTensorCat.vect ℂ)) M).inv ⋙
    ArrowModule.evalAt M (M := FinBimodCat.regular (FinTensorCat.vect ℂ))
      (MonoidalCategory.tensorUnit (FinTensorCat.vect ℂ).carrier), inferInstance,
    fun {_} φ z hφ {g h} η θ H => ?_⟩
  rw [Functor.comp_map, inv_map_eq_smul P M hφ H]
  rfl

end Presentation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation ℂ A)

/-- The images over `⟨1⟩` of the objects over `⟨0⟩` are equivalent units. -/
theorem isEquivalentObj_unit_image {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) (e e' : (C.obj (0 : ℕ)).Obj) :
    IsEquivalentObj (C.obj (1 : ℕ)) (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e)
      (objMap (C.map (SegalGamma.unitHom (1 : ℕ))) e') :=
  (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 (1 : ℕ)) _ _).2
    (congrArg (SSet.mapπ₀ ((C.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 3))))
      (π₀_mk_eq_of_isWeakEquivalence_toUnit (hC.1.isWeakEquivalence_toUnit_obj_zero _) e e'))

/-- In a presentation the 2-morphisms from the identity of an object equivalent to that of vector
spaces to a 1-morphism are the objects of a bimodule category in the component of the 1-morphism,
products with scalars going to multiples. -/
theorem exists_multiples_equivalence_unit {v : (A.obj (1 : ℕ)).Obj}
    (hv : IsEquivalentObj (A.obj (1 : ℕ)) v (P.obj (FinTensorCat.vect ℂ)))
    (k : ((A.obj (1 : ℕ)).homSpace v v).Obj) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow _ v v) k) = SSet.π₀.mk (labelPoint P M) ∧
      ∃ L : hoCat (((A.obj (1 : ℕ)).homSpace v v).homSpace ((A.obj (1 : ℕ)).idHom v) k) ⥤ M.carrier,
        L.IsEquivalence ∧ IsLinearFor (fun z {_ _} η θ => IsMultipleBy (fun {_} φ =>
          IsUnitMultiple φ (vectScalar P 1) (vectScalar P z)) η θ) L := by
  obtain ⟨w₃, T₃, hw₃, hT₃, hm₃⟩ :=
    exists_multiples_equivalence_of_isEquivalentObj P.monoidal hv k
  obtain ⟨M, hM⟩ := P.one_essSurj w₃
  obtain ⟨T₄, hT₄, hm₄⟩ := exists_multiples_equivalence_target P.monoidal
    (f := (A.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect ℂ))) (isEquivalentObj_symm hM)
  obtain ⟨T₅, hT₅, hm₅⟩ := exists_multiples_equivalence_source P.monoidal
    (f'' := P.one M) (P.one_regular (FinTensorCat.vect ℂ))
  obtain ⟨G₀, hG₀, hm₀⟩ := exists_equivalence_multiples P M
  refine ⟨M, hw₃.symm.trans (HigherCat.Bridge.π₀_mk_app_eq
      ((TCPresentation.homSpaceArrow _ _ _).app (op (zeroIndex 2)))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_oneHom P _ _) _ _).1 hM).symm), T₃ ⋙ T₄ ⋙ T₅ ⋙ G₀, inferInstance, ?_⟩
  rintro z g h η θ ⟨a, φ, hφ, hm⟩
  have h₅ := hm₅ φ _ _ (hm₄ φ _ _ (hm₃ φ _ _ hm))
  simp only [Functor.comp_map]
  exact @hm₀ _ φ z hφ _ _ _ _ h₅

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- The image among finite tensor categories of a 1-morphism of the model is one of `Fus`. -/
theorem homSpaceArrow_toTC_mem {x y : (E.model.obj (1 : ℕ)).Obj}
    (k : ((E.model.obj (1 : ℕ)).homSpace x y).Obj) :
    objMap (TCPresentation.homSpaceArrow _ _ _)
        (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) k) ∈
      fusArrows E.pres := by
  rw [show objMap (TCPresentation.homSpaceArrow _ _ _)
      (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) x y) k) = _ from
    (congrArg (objMap (TCPresentation.homSpaceArrow _ _ _))
      (congrArg (fun t => objMap t k) (homSpaceMapOfEq_rfl _ x y).symm)).trans
      (homSpaceArrow_app_homSpaceMapOfEq _ rfl rfl (op (zeroIndex 2)) k)]
  have h := ((((E.toFus.app (1 : ℕ)).app (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))).app (op ⦋0⦌)
    (objMap (TCPresentation.homSpaceArrow _ x y) k)).2 (𝟙 _) (𝟙 _)).2 (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, types_id_apply] at h
  exact h

/-- The 2-morphisms from the identity to an image of the model from a unit to itself are linearly
a semisimple bimodule category over vector spaces, which labels the image among finite tensor
categories. -/
theorem exists_linearComparison_modelUnit (e : (E.model.obj (0 : ℕ)).Obj)
    (k : ((E.model.obj (1 : ℕ)).homSpace (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)
      (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)).Obj) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      labelPoint E.pres M ∈ fusArrows E.pres ∧
      SSet.π₀.mk (objMap (TCPresentation.homSpaceArrow _ _ _)
          (objMap (homSpaceMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) _ _) k)) =
        SSet.π₀.mk (labelPoint E.pres M) ∧
      ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace
          (objMap (E.incl.app (1 : ℕ)) (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e))
          (objMap (E.incl.app (1 : ℕ)) (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e))
            ).homSpace
            ((E.part.obj (1 : ℕ)).idHom _) (objMap (homSpaceMap (E.incl.app (1 : ℕ)) _ _) k)) ⥤
          M.carrier, G.IsEquivalence ∧ E.PreservesScalarMultiples G := by
  let P := E.pres
  let v := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  obtain ⟨-, e', he'⟩ := P.obj_vect
  have hv : IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap τ v) (P.obj (FinTensorCat.vect ℂ)) :=
    isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
      (congrArg (fun t => objMap t e) ((E.toFus ≫ fusGamma.ι E.pres).naturality
        (SegalGamma.unitHom (1 : ℕ))) ▸ isEquivalentObj_unit_image P.monoidal _ e') he'
  obtain ⟨M, hM, L, hLe, hL⟩ := exists_multiples_equivalence_unit P hv
    (objMap (homSpaceMap τ v v) k)
  refine ⟨M, mem_fusArrows_of_π₀_mk_eq P (homSpaceArrow_toTC_mem E k) hM, hM, ?_⟩
  let I := hoCat.map (twoHomMap (E.incl.app (1 : ℕ)) rfl rfl
    (f := (E.model.obj (1 : ℕ)).idHom v) (f' := k)
    (h := (E.part.obj (1 : ℕ)).idHom (objMap (E.incl.app (1 : ℕ)) v))
    (h' := objMap (homSpaceMap (E.incl.app (1 : ℕ)) v v) k)
    (objMap_homSpaceMapOfEq_idHom _ rfl) rfl)
  let J := hoCat.map (twoHomMap τ rfl rfl (f := (E.model.obj (1 : ℕ)).idHom v) (f' := k)
    (h := (E.tc.obj (1 : ℕ)).idHom (objMap τ v)) (h' := objMap (homSpaceMap τ v v) k)
    (objMap_homSpaceMapOfEq_idHom _ rfl) rfl)
  have : I.IsEquivalence := isEquivalence_map_twoHomMap _ (E.model_complete.2 (1 : ℕ)).1
    (E.part_complete.2 (1 : ℕ)).1 (E.fullyFaithful v v) _ _ _ _
  have : J.IsEquivalence := E.isEquivalence_twoHomMap_tc _ _ _ _
  refine ⟨I.inv ⋙ J ⋙ L, inferInstance, E.preservesScalarMultiples_of_model (x := v) (y := v)
    (f := (E.model.obj (1 : ℕ)).idHom v) (f' := k) _ _ (objMap_homSpaceMapOfEq_idHom _ rfl) rfl
    _ _ (objMap_homSpaceMapOfEq_idHom _ rfl) rfl _ L hL ?_⟩
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight I.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _

end FusEmbedding

end HigherFusion

end FusionLoops

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherFusion
  TensorCat TensorCat.TCPresentation FusionLoops FusionLoops.HigherCat FusionLoops.HigherFusion

/-- **1-morphisms from a unit to itself are bimodule categories.** The 2-morphisms from the identity
of a unit to a 1-morphism `w` of the fully dualizable part form, linearly, a category equivalent to
a semisimple bimodule category over vector spaces. -/
theorem exists_linearComparison_unitArrow {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (E : FusEmbedding C) {u : (E.part.obj (1 : ℕ)).Obj}
    (hu : IsUnitObj E.part u) (w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj) :
    ∃ M : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ),
      objMap (homSpaceArrow _ _ _) (E.pres.one M) ∈ fusArrows E.pres ∧
      ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w) ⥤
          M.carrier, G.IsEquivalence ∧ E.PreservesScalarMultiples G := by
  obtain ⟨-, e', he'⟩ := hu
  obtain ⟨e⟩ := nonempty_obj_zero E.model_complete
  let v := objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e
  have hv : IsEquivalentObj (E.part.obj (1 : ℕ)) u (objMap (E.incl.app (1 : ℕ)) v) := by
    refine isEquivalentObj_trans_of_isCompleteNFoldSegal (E.part_complete.2 (1 : ℕ))
      (isEquivalentObj_symm he') ?_
    exact (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))).symm ▸
      isEquivalentObj_unit_image E.part_complete e' _
  obtain ⟨w', T, -, hT, hm⟩ :=
    exists_multiples_equivalence_of_isEquivalentObj E.part_complete hv w
  obtain ⟨k, hk⟩ := (E.fullyFaithful v v).1 w'
  obtain ⟨T₂, hT₂, hm₂⟩ := exists_multiples_equivalence_target E.part_complete
    (f := (E.part.obj (1 : ℕ)).idHom (objMap (E.incl.app (1 : ℕ)) v)) (isEquivalentObj_symm hk)
  obtain ⟨M, hM, -, G, hG, hl⟩ := E.exists_linearComparison_modelUnit e k
  refine ⟨M, hM, T ⋙ T₂ ⋙ G, inferInstance, ?_⟩
  rintro z g h η θ ⟨a, φ, hφ, H⟩
  have h₁ := hm φ _ _ H
  have h₂ := hm₂ φ _ _ h₁
  simp only [Functor.comp_map]
  exact hl z _ _ ⟨a, φ, hφ, h₂⟩

end FurtherTheory
