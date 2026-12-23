/-
An invertible braided tensor category has no idempotent object but the trivial ones.
-/
import Canon.BraidedDualizability.Invertible
import Canon.Lemmas.BraidedDualizability.UnitEndScalar
import Canon.Lemmas.BraidedDualizability.UnitEndTransfer
import Canon.Lemmas.PrTensor.BalancedFamily
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.UnitFunctor

/-!
# Idempotent objects and invertibility

Let `P` have an equivalence with the vector spaces through central algebras `C` and `D`, and let
`ι : 𝟙 ⟶ e` become invertible after tensoring with `e` on either side. The central algebras
with an invertible bimodule to the regular one invert the same morphisms, so `e ⊠ ι` and
`ι ⊠ e` are invertible in `C ⊠ D`. Applying a functional on `D` that is not zero at the unit
shows that `C` either kills `e` or inverts `ι`, and then so does `P`. Invertibility of `X` in a
product `X ⊠ Y` brings this back to `X`: an invertible object has no idempotent objects other
than the zero one and the unit, even when the endomorphisms of its unit are the scalars.

## Main results

* `HigherFusion.isIso_functor_map_of_invertible`: invertible bimodules preserve inverted pairs.
* `HigherFusion.isIso_or_isZero_of_isEquivalentObject`: the statement for `P`.
* `HigherFusion.isIso_or_isZero_of_isInvertibleObject`: the statement for `X`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor BraidedDualizability

open Functor.LaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe u

namespace HigherFusion

variable {k : Type u} [Field k]

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

/-- A natural transformation is invertible at an object that is a retract of one at which it
is. -/
theorem isIso_app_of_retract {A B : Type*} [Category A] [Category B] {F G : A ⥤ B} (α : F ⟶ G)
    {x y : A} (v : x ⟶ y) (l : y ⟶ x) (h : v ≫ l = 𝟙 x) [IsIso (α.app y)] :
    IsIso (α.app x) := by
  refine ⟨G.map v ≫ inv (α.app y) ≫ F.map l, ?_, ?_⟩
  · rw [← Category.assoc, ← α.naturality, Category.assoc, IsIso.hom_inv_id_assoc,
      ← F.map_comp, h, F.map_id]
  · rw [Category.assoc, Category.assoc, α.naturality, IsIso.inv_hom_id_assoc, ← G.map_comp, h,
      G.map_id]

/-- Pairs inverted by `C` are inverted by `D` when a composite `N ⊠_C M` is equivalent to the
identity 2-morphism of `D`. -/
theorem isIso_functor_map_of_invertible {A B : BrTensCat k} {C D : CentralAlg A B}
    {N : CenteredBimod D C} {M : CenteredBimod C D} {Q : CenteredBimod D D}
    (c : CenteredBimod.Composite N M Q) (e : Bicategory.Equivalence Q (CenteredBimod.regular D))
    {p q : A.carrier × B.bop.carrier} (f : p ⟶ q) (h : IsIso (C.functor.map f).f) :
    IsIso (D.functor.map f).f := by
  have hN : ∀ n : N.carrier, IsIso ((D.functor.map f).f ⊵ₗ n) := by
    intro n
    have : IsIso (n ⊴ᵣ (C.functor.map f).f) := inferInstanceAs
      (IsIso (((MonoidalRightAction.curriedAction C.carrier N.carrier).flip.obj n).map
        (C.functor.map f).f))
    have e1 := CenteredBimod.actionHomLeft_comp_centering N f n
    have : IsIso ((D.functor.map f).f ⊵ₗ n ≫ (N.centering q n).hom) := by
      rw [e1]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (N.centering q n).hom
  have := Q.toBimodCatB.isLocallyPresentable
  let α := (MonoidalLeftAction.curriedAction D.carrier Q.carrier).map (D.functor.map f).f
  have hα : IsIso α :=
    PrTensorLemmas.isIso_of_isIso_balanced c.toComposite.isRelativeDeligneKellyProduct
      (Q.toBimodCatB.leftAction_bilinear.1 _) (Q.toBimodCatB.leftAction_bilinear.1 _) α
      (fun n m => by
        let _ := c.toComposite.bimoduleStructure.1.1 m
        have l := Functor.LaxLeftLinear.μₗ_naturality_left
          (c.toComposite.functor.functor.flip.obj m) (D.functor.map f).f n
        have := hN n
        let μ₁ := Functor.LeftLinear.μₗIso (c.toComposite.functor.functor.flip.obj m)
          (D.functor.obj p).1 n
        let μ₂ := Functor.LeftLinear.μₗIso (c.toComposite.functor.functor.flip.obj m)
          (D.functor.obj q).1 n
        have : IsIso (μ₁.hom ≫ (c.toComposite.functor.functor.flip.obj m).map
            ((D.functor.map f).f ⊵ₗ n)) := inferInstance
        have : IsIso (α.app ((c.toComposite.functor.functor.obj n).obj m) ≫ μ₂.hom) :=
          l.symm ▸ this
        exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ μ₂.hom μ₂.isIso_hom this)
  let F := e.hom.toHom.toBimoduleFunctor
  let x : Q.carrier := e.inv.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ D.carrier)
  let ι : @Iso D.carrier _ (F.toFunctor.obj x) (𝟙_ D.carrier) :=
    { hom := e.counit.hom.1.app (𝟙_ D.carrier)
      inv := e.counit.inv.1.app (𝟙_ D.carrier)
      hom_inv_id := congrArg (fun t => t.1.app (𝟙_ D.carrier)) e.counit.hom_inv_id
      inv_hom_id := congrArg (fun t => t.1.app (𝟙_ D.carrier)) e.counit.inv_hom_id }
  have hF : IsIso ((D.functor.map f).f ▷ (F.toFunctor.obj x : D.carrier)) := by
    have e1 := Functor.LaxLeftLinear.μₗ_naturality_left F.toFunctor (D.functor.map f).f x
    have : IsIso (α.app x) := inferInstance
    have : IsIso (F.toFunctor.map ((D.functor.map f).f ⊵ₗ x)) :=
      @Functor.map_isIso _ _ _ _ _ _ F.toFunctor _ this
    let μ₁ := Functor.LeftLinear.μₗIso F.toFunctor (D.functor.obj p).1 x
    let μ₂ := Functor.LeftLinear.μₗIso F.toFunctor (D.functor.obj q).1 x
    have : IsIso (μ₁.hom ≫ F.toFunctor.map ((D.functor.map f).f ⊵ₗ x)) := inferInstance
    have : IsIso ((D.functor.map f).f ▷ (F.toFunctor.obj x : D.carrier) ≫ μ₂.hom) :=
      e1.symm ▸ this
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ μ₂.hom μ₂.isIso_hom this
  have h1 : IsIso ((D.functor.map f).f ▷ 𝟙_ D.carrier) := by
    exact @isIso_app_of_retract _ _ _ _ (tensorLeft (D.functor.obj p).1)
      (tensorLeft (D.functor.obj q).1) ((curriedTensor D.carrier).map (D.functor.map f).f)
      _ _ ι.inv ι.hom ι.inv_hom_id hF
  have : IsIso ((D.functor.map f).f ▷ 𝟙_ D.carrier ≫ (ρ_ _).hom) := inferInstance
  rw [rightUnitor_naturality] at this
  exact IsIso.of_isIso_comp_left (ρ_ _).hom _

variable {P : BrTensCat k} {C : CentralAlg P (BrTensCat.vect k)}
  {D : CentralAlg (BrTensCat.vect k) P} {E : CentralAlg P P}

/-- A pair inverted by a composite over the vector spaces is inverted by every cocontinuous
bilinear functor. -/
theorem isIso_of_composite_vect {X : BrTensCat k} {D : CentralAlg (BrTensCat.vect k) X}
    {E : CentralAlg P X} (c : CentralAlg.Composite C D E)
    {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] {H : C.carrier ⥤ D.carrier ⥤ L}
    (hH : IsCocontinuousBilinear k H) {m m' : C.carrier} {n n' : D.carrier} (f : m ⟶ m')
    (g : n ⟶ n') (h : IsIso ((c.balanced.functor.map f).app n ≫
      (c.balanced.functor.obj m').map g)) :
    IsIso ((H.map f).app n ≫ (H.obj m').map g) := by
  let : MonoidalRightAction (ModuleCat.{u} k) C.carrier := C.rightAction
  let : MonoidalLeftAction (ModuleCat.{u} k) D.carrier := D.leftAction
  obtain ⟨B, hB⟩ := exists_balancedFunctor_of_bilinear (k := k) (M := C.carrier) (N := D.carrier)
    (fun x => C.rightAction_isCocontinuousBilinear.2 x)
    (fun y => (PrTensorLemmas.leftAction_isCocontinuousBilinear D).2 y) hH
  subst hB
  have hU := c.isRelativeDeligneKellyProduct
  let Φ : (cocontinuousBalanced k (BrTensCat.vect k).carrier C.carrier D.carrier
      L).FullSubcategory := ⟨B, hH⟩
  have key : (hU.extend.obj Φ).map ((c.balanced.functor.map f).app n ≫
        (c.balanced.functor.obj m').map g) ≫ (hU.extendIso Φ m' n').hom =
      (hU.extendIso Φ m n).hom ≫ (B.functor.map f).app n ≫ (B.functor.obj m').map g := by
    rw [Functor.map_comp, Category.assoc, hU.extendIso_naturality_right,
      hU.extendIso_naturality_left_assoc]
  have : IsIso ((hU.extendIso Φ m n).hom ≫ (B.functor.map f).app n ≫
      (B.functor.obj m').map g) := by
    rw [← key]
    infer_instance
  exact IsIso.of_isIso_comp_left (hU.extendIso Φ m n).hom _

/-- An equivalence with the vector spaces gives a functional on `D` that is not zero at the
unit. -/
theorem exists_functional {F : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
    (cF : CentralAlg.Composite D C F)
    {M : CenteredBimod F (CentralAlg.regular (BrTensCat.vect k))}
    {N : CenteredBimod (CentralAlg.regular (BrTensCat.vect k)) F}
    {Q : CenteredBimod (CentralAlg.regular (BrTensCat.vect k))
      (CentralAlg.regular (BrTensCat.vect k))}
    (c : CenteredBimod.Composite N M Q)
    (e : Bicategory.Equivalence Q
      (CenteredBimod.regular (CentralAlg.regular (BrTensCat.vect k)))) :
    ∃ W : D.carrier ⥤ ModuleCat.{u} k, IsCocontinuousLinear k W ∧
      ¬ IsZero (W.obj (D.right.obj (𝟙_ P.bop.carrier)).1) := by
  obtain ⟨W, hW, hW1⟩ := exists_functor_not_isZero_of_invertible c e
  let c1 : C.carrier := (C.left.obj (𝟙_ P.carrier)).1
  refine ⟨cF.balanced.functor.flip.obj c1 ⋙ W,
    (cF.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 c1).comp k hW,
    fun h => hW1 (h.of_iso (W.mapIso
      (Functor.Monoidal.εIso (Functor.uncurry.obj cF.balanced.functor) ≪≫
        (Functor.uncurry.obj cF.balanced.functor).mapIso
          (Iso.prod ((Center.forget D.carrier).mapIso (Functor.Monoidal.εIso D.functor))
            ((Center.forget C.carrier).mapIso (Functor.Monoidal.εIso C.functor))))))⟩

/-- An equivalence with the vector spaces gives a functional on `P` that is not zero at the
unit. -/
theorem exists_functional_of_isEquivalentObject {S : SubBrTens k} {P : S.Obj}
    (h : IsEquivalentObject S P ⟨BrTensCat.vect k, S.obj_vect⟩) :
    ∃ W : P.1.carrier ⥤ ModuleCat.{u} k, IsCocontinuousLinear k W ∧
      ¬ IsZero (W.obj (𝟙_ P.1.carrier)) := by
  obtain ⟨C, D, E, F, -, -, ⟨cF⟩, ⟨MF, NF, -, QF', -, -, ⟨cQF'⟩, ⟨eF', -, -⟩⟩⟩ := h
  obtain ⟨W, hW, hW1⟩ := exists_functional cF cQF' eF'
  exact ⟨(Functor.curry.obj (D.1.functor ⋙ Center.forget D.1.carrier)).obj
      (𝟙_ (BrTensCat.vect k).carrier) ⋙ W,
    (D.1.isCocontinuousBilinear.1 _).comp k hW, hW1⟩

/-- In a braided tensor category equivalent to the vector spaces an object that is idempotent
under the unit is zero or the unit. -/
theorem isIso_or_isZero_of_isEquivalentObject {S : SubBrTens k} {P : S.Obj}
    (h : IsEquivalentObject S P ⟨BrTensCat.vect k, S.obj_vect⟩) {e : P.1.carrier}
    (ι : 𝟙_ P.1.carrier ⟶ e) (hl : IsIso (e ◁ ι)) (hr : IsIso (ι ▷ e)) :
    IsIso ι ∨ IsZero e := by
  obtain ⟨C, D, E, F, ⟨cE⟩, ⟨M, N, Q, Q', ⟨cQ⟩, ⟨eQ, -, -⟩, ⟨cQ'⟩, ⟨eQ', -, -⟩⟩, ⟨cF⟩,
    ⟨MF, NF, -, QF', -, -, ⟨cQF'⟩, ⟨eF', -, -⟩⟩⟩ := h
  obtain ⟨W, hW, hW1⟩ := exists_functional cF cQF' eF'
  have := C.1.toTensCat.isPrTensor.locallyPresentable
  let : MonoidalRightAction (ModuleCat.{u} k) C.1.carrier := C.1.rightAction
  let H : C.1.carrier ⥤ D.1.carrier ⥤ C.1.carrier :=
    (W ⋙ MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier C.1.carrier).flip
  have hH : IsCocontinuousBilinear k H :=
    ⟨fun x => hW.comp k (C.1.rightAction_isCocontinuousBilinear.2 x),
      fun y => C.1.rightAction_isCocontinuousBilinear.1 (W.obj y)⟩
  -- a pair inverted by the regular algebra is inverted by the functional
  have key : ∀ {a a' : P.1.carrier} {b b' : P.1.bop.carrier} (f : a ⟶ a') (g : b ⟶ b'),
      IsIso ((CentralAlg.regular P.1).functor.map (Prod.mkHom f g)).f →
      IsIso ((H.map (C.1.left.map f).f).app (D.1.right.obj b).1 ≫
        (H.obj (C.1.left.obj a').1).map (D.1.right.map g).f) := fun {a a' b b'} f g hfg => by
    have hE : IsIso (E.1.functor.map (Prod.mkHom f g)).f :=
      isIso_functor_map_of_invertible cQ eQ (Prod.mkHom f g) hfg
    have n1 := cE.centralIso.hom.naturality (Prod.mkHom f g : (a, b) ⟶ (a', b'))
    have : IsIso (cE.centralIso.hom.app (a, b) ≫
        (E.1.functor ⋙ Center.forget E.1.carrier).map (Prod.mkHom f g)) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hE
    rw [← n1] at this
    exact isIso_of_composite_vect cE hH _ _
      (@IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (cE.centralIso.app (a', b')).isIso_hom this)
  obtain ⟨v, l, hvl⟩ := exists_retract_of_not_isZero hW1
  let A : C.1.carrier ⥤ ModuleCat.{u} k ⥤ C.1.carrier :=
    (MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier C.1.carrier).flip
  by_cases hz : IsZero (W.obj (D.1.right.obj (e : P.1.bop.carrier)).1)
  · -- `C` kills `e`
    refine Or.inr ?_
    have h' := key (a := e) (a' := e) (b := 𝟙_ P.1.bop.carrier) (b' := e) (𝟙 e) ι (by
      change IsIso (𝟙 e ⊗ₘ ι)
      rw [id_tensorHom]
      exact hl)
    let x : C.1.carrier := (C.1.left.obj e).1
    have hx : IsZero ((A.obj x).obj (W.obj (D.1.right.obj (𝟙_ P.1.bop.carrier)).1)) := by
      have hadd : (A.obj x).Additive := (C.1.rightAction_isCocontinuousBilinear.2 x).1
      exact ((A.obj x).map_isZero hz).of_iso (@asIso _ _ _ _ _ h')
    have hx1 : IsZero x := by
      have : IsZero ((A.obj x).obj (𝟙_ (ModuleCat.{u} k))) :=
        (IsZero.iff_id_eq_zero _).2 (by
          rw [← (A.obj x).map_id, ← hvl, (A.obj x).map_comp, hx.eq_of_tgt ((A.obj x).map v) 0,
            zero_comp])
      exact this.of_iso (ρᵣ x).symm
    have hC : (C.1.left.map (𝟙 e)).f = 0 := hx1.eq_of_src _ _
    have hE : (E.1.functor.map (Prod.mkHom (𝟙 e) (𝟙 (𝟙_ P.1.bop.carrier)))).f = 0 := by
      have n1 := cE.centralIso.hom.naturality
        (Prod.mkHom (𝟙 e) (𝟙 (𝟙_ P.1.bop.carrier)) : (e, 𝟙_ P.1.bop.carrier) ⟶ (e, _))
      have hs : IsZero ((cE.balanced.functor.obj x).obj
          (D.1.right.obj (𝟙_ P.1.bop.carrier)).1) := by
        have := (cE.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2
          (D.1.right.obj (𝟙_ P.1.bop.carrier)).1).1
        exact (cE.balanced.functor.flip.obj _).map_isZero hx1
      exact (cancel_epi (cE.centralIso.hom.app (e, 𝟙_ P.1.bop.carrier))).1
        (hs.eq_of_src _ _)
    have hR : ((CentralAlg.regular P.1).functor.map
        (Prod.mkHom (𝟙 e) (𝟙 (𝟙_ P.1.bop.carrier)))).f = 0 :=
      functor_map_eq_zero_of_invertible cQ' eQ' hE
    change 𝟙 e ⊗ₘ 𝟙 (𝟙_ P.1.carrier) = 0 at hR
    rw [id_tensorHom_id] at hR
    exact IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 hR) (ρ_ e).symm
  · -- `C` inverts `ι`
    refine Or.inl ?_
    obtain ⟨v', l', hvl'⟩ := exists_retract_of_not_isZero hz
    have h' := key (a := 𝟙_ P.1.carrier) (a' := e) (b := e) (b' := e) ι (𝟙 _) (by
      change IsIso (ι ⊗ₘ 𝟙 e)
      rw [tensorHom_id]
      exact hr)
    have : IsIso ((A.map (C.1.left.map ι).f).app
        (W.obj (D.1.right.obj (e : P.1.bop.carrier)).1)) := by
      rw [show (D.1.right.map (𝟙 (e : P.1.bop.carrier))).f = 𝟙 _ from
        congrArg Center.Hom.f (D.1.right.map_id _), CategoryTheory.Functor.map_id,
        Category.comp_id] at h'
      exact h'
    have h1 : IsIso ((A.map (C.1.left.map ι).f).app (𝟙_ (ModuleCat.{u} k))) :=
      isIso_app_of_retract _ v' l' hvl'
    have hC : IsIso (C.1.left.map ι).f := by
      have : IsIso ((C.1.left.map ι).f ⊵ᵣ 𝟙_ (ModuleCat.{u} k)) := h1
      let ρ := fun x : C.1.carrier =>
        MonoidalRightActionStruct.actionUnitIso (C := ModuleCat.{u} k) x
      have e1 : (ρ _).hom ≫ (C.1.left.map ι).f =
          (C.1.left.map ι).f ⊵ᵣ 𝟙_ (ModuleCat.{u} k) ≫ (ρ _).hom :=
        MonoidalRightAction.actionUnitIso_hom_naturality _
      have h2 : IsIso ((C.1.left.map ι).f ⊵ᵣ 𝟙_ (ModuleCat.{u} k) ≫ (ρ _).hom) := inferInstance
      rw [← e1] at h2
      exact IsIso.of_isIso_comp_left (ρ _).hom _
    have hE : IsIso (E.1.functor.map (Prod.mkHom ι (𝟙 (𝟙_ P.1.bop.carrier)))).f := by
      have n1 := cE.centralIso.hom.naturality
        (Prod.mkHom ι (𝟙 (𝟙_ P.1.bop.carrier)) :
          (𝟙_ P.1.carrier, 𝟙_ P.1.bop.carrier) ⟶ (e, 𝟙_ P.1.bop.carrier))
      have hD : IsIso (D.1.right.map (𝟙 (𝟙_ P.1.bop.carrier))).f :=
        inferInstanceAs (IsIso ((D.1.right ⋙ Center.forget D.1.carrier).map _))
      have : IsIso ((((C.1.left ⋙ Center.forget C.1.carrier).prod
          (D.1.right ⋙ Center.forget D.1.carrier)) ⋙
            Functor.uncurry.obj cE.balanced.functor).map
          (Prod.mkHom ι (𝟙 (𝟙_ P.1.bop.carrier)) :
            (𝟙_ P.1.carrier, 𝟙_ P.1.bop.carrier) ⟶ (e, 𝟙_ P.1.bop.carrier))) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _
          (@Functor.map_isIso _ _ _ _ _ _ (cE.balanced.functor.flip.obj _) _ hC)
          (@Functor.map_isIso _ _ _ _ _ _ (cE.balanced.functor.obj _) _ hD)
      have : IsIso (cE.centralIso.hom.app (𝟙_ P.1.carrier, 𝟙_ P.1.bop.carrier) ≫
          (E.1.functor ⋙ Center.forget E.1.carrier).map
            (Prod.mkHom ι (𝟙 (𝟙_ P.1.bop.carrier)))) := by
        rw [← n1]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ this (cE.centralIso.app _).isIso_hom
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
        (cE.centralIso.app (𝟙_ P.1.carrier, 𝟙_ P.1.bop.carrier)).isIso_hom this
    have hR : IsIso ((CentralAlg.regular P.1).functor.map
        (Prod.mkHom ι (𝟙 (𝟙_ P.1.bop.carrier)))).f :=
      isIso_functor_map_of_invertible cQ' eQ' _ hE
    have hR' : IsIso (ι ▷ 𝟙_ P.1.carrier) := by
      rw [← tensorHom_id]
      exact hR
    have : IsIso (ι ▷ 𝟙_ P.1.carrier ≫ (ρ_ _).hom) := inferInstance
    rw [rightUnitor_naturality] at this
    exact IsIso.of_isIso_comp_left (ρ_ _).hom _

/-- An invertible braided tensor category has no idempotent object under the unit other than
the zero one and the unit. -/
theorem isIso_or_isZero_of_isInvertibleObject {S : SubBrTens k} {X : S.Obj}
    (h : IsInvertibleObject S X) {e : X.1.carrier} (ι : 𝟙_ X.1.carrier ⟶ e)
    (hι : IsIso (e ◁ ι)) : IsIso ι ∨ IsZero e := by
  obtain ⟨Y, P, ⟨T⟩, hP⟩ := h
  let _ : T.functor.Monoidal := T.monoidal
  have hι' : IsIso (ι ▷ e) := by
    have : IsIso ((β_ _ _).hom ≫ e ◁ ι) := inferInstance
    rw [← BraidedCategory.braiding_naturality_left] at this
    exact IsIso.of_isIso_comp_right _ (β_ _ _).hom
  -- the image in the product
  let T₁ : X.1.carrier ⥤ P.1.carrier := (Functor.curry.obj T.functor).flip.obj (𝟙_ Y.1.carrier)
  let ι' : 𝟙_ P.1.carrier ⟶ T₁.obj e := ε T.functor ≫ T₁.map ι
  have hμ : IsIso (T₁.obj e ◁ T₁.map ι) ∧ IsIso (T₁.map ι ▷ T₁.obj e) := by
    constructor
    · have : IsIso (T₁.obj e ◁ T₁.map ι ≫
          μ T.functor (e, 𝟙_ Y.1.carrier) (e, 𝟙_ Y.1.carrier)) := by
        have hm : IsIso (T.functor.map ((e, 𝟙_ Y.1.carrier) ◁
            (Prod.mkHom ι (𝟙 (𝟙_ Y.1.carrier)) : (𝟙_ X.1.carrier, 𝟙_ Y.1.carrier) ⟶ (e, _)))) :=
          @Functor.map_isIso _ _ _ _ _ _ T.functor _
            ((isIso_prod_iff _ _).2 ⟨hι, inferInstanceAs (IsIso (_ ◁ 𝟙 (𝟙_ Y.1.carrier)))⟩)
        have := μ_natural_right T.functor (e, 𝟙_ Y.1.carrier)
          (Prod.mkHom ι (𝟙 (𝟙_ Y.1.carrier)) : (𝟙_ X.1.carrier, 𝟙_ Y.1.carrier) ⟶ (e, _))
        exact this ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ (μ T.functor (e, 𝟙_ Y.1.carrier) (e, 𝟙_ Y.1.carrier))
    · have : IsIso (T₁.map ι ▷ T₁.obj e ≫
          μ T.functor (e, 𝟙_ Y.1.carrier) (e, 𝟙_ Y.1.carrier)) := by
        have hm : IsIso (T.functor.map
            ((Prod.mkHom ι (𝟙 (𝟙_ Y.1.carrier)) : (𝟙_ X.1.carrier, 𝟙_ Y.1.carrier) ⟶ (e, _)) ▷
              (e, 𝟙_ Y.1.carrier))) :=
          @Functor.map_isIso _ _ _ _ _ _ T.functor _
            ((isIso_prod_iff _ _).2 ⟨hι', inferInstanceAs (IsIso (𝟙 (𝟙_ Y.1.carrier) ▷ _))⟩)
        have := μ_natural_left T.functor
          (Prod.mkHom ι (𝟙 (𝟙_ Y.1.carrier)) : (𝟙_ X.1.carrier, 𝟙_ Y.1.carrier) ⟶ (e, _))
          (e, 𝟙_ Y.1.carrier)
        exact this ▸ inferInstance
      exact IsIso.of_isIso_comp_right _ (μ T.functor (e, 𝟙_ Y.1.carrier) (e, 𝟙_ Y.1.carrier))
  have hl : IsIso (T₁.obj e ◁ ι') := by
    have := hμ.1
    rw [MonoidalCategory.whiskerLeft_comp]
    infer_instance
  have hr : IsIso (ι' ▷ T₁.obj e) := by
    have := hμ.2
    rw [comp_whiskerRight]
    infer_instance
  -- back from the product
  obtain ⟨W, hW, hW1⟩ := exists_functional_of_isEquivalentObject hP
  let WY : Y.1.carrier ⥤ ModuleCat.{u} k := (Functor.curry.obj T.functor).obj (𝟙_ _) ⋙ W
  have hWY : IsCocontinuousLinear k WY :=
    (T.isDeligneKellyProduct.isCocontinuousBilinear.1 _).comp k hW
  have hWY1 : ¬ IsZero (WY.obj (𝟙_ Y.1.carrier)) := fun hz =>
    hW1 (hz.of_iso (W.mapIso (Functor.Monoidal.εIso T.functor)))
  obtain ⟨v, l, hvl⟩ := exists_retract_of_not_isZero hWY1
  have : MonoidalPreadditive X.1.carrier := X.1.toTensCat.isPrTensor.monoidalPreadditiveB
  have : MonoidalLinear k X.1.carrier := X.1.toTensCat.isPrTensor.monoidalLinear
  have : IsLocallyPresentable.{u} X.1.carrier := X.1.toTensCat.isPrTensor.locallyPresentable
  obtain ⟨κ, hκ, _⟩ := IsLocallyPresentable.exists_cardinal.{u} (C := X.1.carrier)
  have : HasCoproducts.{u} X.1.carrier := fun J => inferInstance
  let U := PrTensorLemmas.unitFunctor k X.1.carrier
  have hU : IsCocontinuousLinear k U := ⟨inferInstance, inferInstance,
    (PrTensorLemmas.unitAdjunction k X.1.carrier).leftAdjoint_preservesColimits⟩
  let H : X.1.carrier ⥤ Y.1.carrier ⥤ X.1.carrier :=
    ((WY ⋙ U) ⋙ (curriedTensor X.1.carrier).flip).flip
  have hH : IsCocontinuousBilinear k H :=
    ⟨fun x => (hWY.comp k hU).comp k (X.1.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x),
      fun y => X.1.isPrTensor.isCocontinuousBilinear_curriedTensor.2 _⟩
  have := T.isDeligneKellyProduct.isEquivalence X.1.carrier
  obtain ⟨G, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
    (F := postcompBilinear k X.1.carrier _ T.isDeligneKellyProduct.isCocontinuousBilinear) ⟨H, hH⟩
  let i' := (ObjectProperty.ι _).mapIso i
  have nat : G.obj.map (T₁.map ι) ≫ (i'.hom.app e).app (𝟙_ Y.1.carrier) =
      (i'.hom.app (𝟙_ X.1.carrier)).app (𝟙_ Y.1.carrier) ≫ (H.map ι).app (𝟙_ Y.1.carrier) :=
    NatTrans.congr_app (i'.hom.naturality ι) (𝟙_ Y.1.carrier)
  have hU1 : (𝟙_ X.1.carrier) ≅ U.obj (𝟙_ (ModuleCat.{u} k)) :=
    haveI := PrTensorLemmas.isIso_η_unitFunctor k X.1.carrier
    (asIso (@Functor.OplaxMonoidal.η _ _ _ _ _ _ U
      (PrTensorLemmas.unitFunctorOplaxMonoidal k X.1.carrier))).symm
  rcases isIso_or_isZero_of_isEquivalentObject hP ι' hl hr with h1 | h1
  · refine Or.inl ?_
    have : IsIso (T₁.map ι) := IsIso.of_isIso_comp_left (ε T.functor) _
    have : IsIso ((i'.hom.app (𝟙_ X.1.carrier)).app (𝟙_ Y.1.carrier) ≫
        (H.map ι).app (𝟙_ Y.1.carrier)) := by
      rw [← nat]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (@Functor.map_isIso _ _ _ _ _ _ G.obj _ this) ((i'.app e).app _).isIso_hom
    have h2 : IsIso (ι ▷ U.obj (WY.obj (𝟙_ Y.1.carrier))) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
        ((i'.app (𝟙_ X.1.carrier)).app (𝟙_ Y.1.carrier)).isIso_hom (by assumption)
    have h3 : IsIso (ι ▷ 𝟙_ X.1.carrier) := by
      refine @isIso_app_of_retract _ _ _ _ (tensorLeft _) (tensorLeft _)
        ((curriedTensor X.1.carrier).map ι) _ _ (hU1.hom ≫ U.map v) (U.map l ≫ hU1.inv) ?_ h2
      rw [Category.assoc, ← U.map_comp_assoc, hvl, U.map_id, Category.id_comp, hU1.hom_inv_id]
    have : IsIso (ι ▷ 𝟙_ X.1.carrier ≫ (ρ_ _).hom) := inferInstance
    rw [rightUnitor_naturality] at this
    exact IsIso.of_isIso_comp_left (ρ_ _).hom _
  · refine Or.inr ?_
    have := G.property.1
    have h2 : IsZero (e ⊗ U.obj (WY.obj (𝟙_ Y.1.carrier))) :=
      (G.obj.map_isZero h1).of_iso ((i'.app e).app (𝟙_ Y.1.carrier)).symm
    have h3 : IsZero (e ⊗ 𝟙_ X.1.carrier) := (IsZero.iff_id_eq_zero _).2 (by
      have hid : (hU1.hom ≫ U.map v) ≫ U.map l ≫ hU1.inv = 𝟙 _ := by
        rw [Category.assoc, ← U.map_comp_assoc, hvl, U.map_id, Category.id_comp,
          hU1.hom_inv_id]
      rw [← MonoidalCategory.whiskerLeft_id, ← hid, MonoidalCategory.whiskerLeft_comp,
        h2.eq_of_tgt (e ◁ (hU1.hom ≫ U.map v)) 0, zero_comp])
    exact h3.of_iso (ρ_ e).symm

end HigherFusion

end
