import Canon.LanglandsStatement.Hecke.BaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.LeftAdjointClauses

/-!
# The base change square of the maps over `h'`

The square of the maps over `h'` on the gerbes of roots and a map `t : T' ⟶ T` commutes strictly
and is 2-cartesian, so pushing along `h'` commutes with base change once it is universally left
adjointable.

## Main results

* `LanglandsSpectral.leftAdjointsCommute_heckeGerbeTarget`
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory
open ClassicalLanglands LanglandsStatement DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd fiberProductMap
  fiberInclusion_comp_eq)

noncomputable section

namespace LanglandsSpectral

section Square

variable {k : Type u} [CommRing k] {R S P T T' : ClassicalPrestack k}
  (a : R.toBasedCategory ⥤ᵇ P.toBasedCategory) (c : R.toBasedCategory ⥤ᵇ S.toBasedCategory)
  (g : T.toBasedCategory ⥤ᵇ P.toBasedCategory) (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)

/-- The map `R ×_P T ⟶ S × T` given by a map `R ⟶ S`. -/
def imageProd : (fiberProduct a g).toBasedCategory ⥤ᵇ (S.prod T).toBasedCategory :=
  ClassicalPrestack.prodLift ((fiberProductFst a g).comp c) (fiberProductSnd a g)

/-- The map `S × T' ⟶ S × T` of a map `T' ⟶ T`. -/
def prodBaseChange (S : ClassicalPrestack k) :
    (S.prod T').toBasedCategory ⥤ᵇ (S.prod T).toBasedCategory :=
  ClassicalPrestack.prodLift (fiberProductFst _ _) ((fiberProductSnd _ _).comp t)

/-- The maps of `R ×_P T` to `S × T` commute with a change of `T`. -/
theorem fiberProductMap_comp_imageProd :
    (fiberProductMap a g t).comp (imageProd a c g) =
      (imageProd a c (t.comp g)).comp (prodBaseChange t S) :=
  rfl

/-- The points of `R ×_P T'` in the 2-fibre product of the square. -/
def imageProdLift : (fiberProduct a (t.comp g)).toBasedCategory ⥤ᵇ
    (fiberProduct (imageProd a c g)
      ((prodBaseChange t S).comp (BasedFunctor.id _))).toBasedCategory where
  obj Q :=
    { fst := (fiberProductMap a g t).obj Q
      snd := (imageProd a c (t.comp g)).obj Q
      iso := Iso.refl _
      isHomLift := IsHomLift.id ((imageProd a c g).w_obj ((fiberProductMap a g t).obj Q)) }
  map m :=
    { fst := (fiberProductMap a g t).map m
      snd := (imageProd a c (t.comp g)).map m
      w := (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id Q := ClassicalPrestack.FiberProductPoint.Hom.ext
    ((fiberProductMap a g t).map_id Q) ((imageProd a c (t.comp g)).map_id Q)
  map_comp m n := ClassicalPrestack.FiberProductPoint.Hom.ext
    ((fiberProductMap a g t).map_comp m n) ((imageProd a c (t.comp g)).map_comp m n)
  w := rfl

/-- The square of the maps of `R ×_P T` to `S × T` is 2-cartesian, over each algebra. -/
theorem isEquivalence_fiber_imageProdLift (A : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (imageProdLift a c g t) A)).IsEquivalence := by
  let E := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (imageProdLift a c g t) A)
  have : E.Faithful := ⟨fun {a b} m n h => Subtype.ext
    (ClassicalPrestack.FiberProductPoint.Hom.ext
    (congrArg (fun f => f.fst.fst) (congrArg Subtype.val h) :)
    (congrArg (fun f => f.snd.snd) (congrArg Subtype.val h) :))⟩
  have : E.Full := ⟨fun {Q Q'} f => by
    have w₁ := congrArg ClassicalPrestack.FiberProductPoint.Hom.fst
      ((Category.comp_id _).symm.trans (f.1.w.trans (Category.id_comp _)))
    have w₂ := congrArg ClassicalPrestack.FiberProductPoint.Hom.snd
      ((Category.comp_id _).symm.trans (f.1.w.trans (Category.id_comp _)))
    let m : Q.1 ⟶ Q'.1 :=
      { fst := f.1.fst.fst
        snd := f.1.snd.snd
        w := f.1.fst.w.trans (congrArg (fun s => _ ≫ g.map s) w₂) }
    refine ⟨⟨m, ?_⟩, Subtype.ext (ClassicalPrestack.FiberProductPoint.Hom.ext
      (ClassicalPrestack.FiberProductPoint.Hom.ext rfl w₂.symm)
      (ClassicalPrestack.FiberProductPoint.Hom.ext w₁ rfl))⟩
    exact IsHomLift.of_fac' (fiberProduct a (t.comp g)).p _ m Q.2 Q'.2
      (@IsHomLift.fac' _ _ _ _ (fiberProduct _ _).p _ _ _ _ _ f.1 f.2)⟩
  have : E.EssSurj := ⟨fun Z => by
    let Q := Z.1.fst
    let V := Z.1.snd
    let θ := Z.1.iso
    let θ₂ : Q.snd ≅ t.obj V.snd := (fiberProductSnd S.toFinal T.toFinal).toFunctor.mapIso θ
    let θ₁ := (fiberProductFst S.toFinal T.toFinal).toFunctor.mapIso θ
    have hθ : (S.prod T).p.IsHomLift (𝟙 (R.p.obj Q.fst)) θ.hom := Z.1.isHomLift
    have h₁ : S.p.IsHomLift (𝟙 (R.p.obj Q.fst)) θ₁.hom :=
      (fiberProductFst S.toFinal T.toFinal).preserves_isHomLift _ θ.hom
    have h₂ : T.p.IsHomLift (𝟙 (R.p.obj Q.fst)) θ₂.hom :=
      (fiberProductSnd S.toFinal T.toFinal).preserves_isHomLift _ θ.hom
    have := Q.isHomLift
    have := g.preserves_isHomLift (𝟙 (R.p.obj Q.fst)) θ₂.hom
    let P₀ : (fiberProduct a (t.comp g)).obj :=
      { fst := Q.fst
        snd := V.snd
        iso := Q.iso ≪≫ g.toFunctor.mapIso θ₂
        isHomLift := IsHomLift.comp_lift_id_left' P.p (R.p.obj Q.fst) Q.iso.hom
          (𝟙 (R.p.obj Q.fst)) (g.map θ₂.hom) }
    let a₀ : (fiberProductMap a g t).obj P₀ ⟶ Q :=
      { fst := 𝟙 _
        snd := θ₂.inv
        w := by
          refine (congrArg (· ≫ Q.iso.hom) (CategoryTheory.Functor.map_id _ _)).trans ?_
          change 𝟙 _ ≫ Q.iso.hom = (Q.iso.hom ≫ g.map θ₂.hom) ≫ g.map θ₂.inv
          rw [Category.id_comp, Category.assoc, ← g.map_comp, θ₂.hom_inv_id,
            CategoryTheory.Functor.map_id, Category.comp_id] }
    let b₀ : (imageProd a c (t.comp g)).obj P₀ ⟶ V :=
      { fst := θ₁.hom
        snd := 𝟙 _
        w := by
          have e₁ := IsHomLift.fac' S.p (𝟙 (R.p.obj Q.fst)) θ₁.hom
          have := V.isHomLift
          have e₂ := IsHomLift.fac' (ClassicalPrestack.base k).p (𝟙 (S.p.obj V.fst)) V.iso.hom
          have e₃ : V.iso.hom = _ := e₂
          refine (congrArg₂ (· ≫ ·) e₁ e₃).trans ?_
          refine Eq.trans ?_ ((Category.comp_id _).symm.trans
            (congrArg (_ ≫ ·) (T'.p.map_id _).symm))
          simp
          exact (congrArg (· ≫ _) (eqToHom_trans _ _)).trans (eqToHom_trans _ _) }
    let m : (imageProdLift a c g t).obj P₀ ⟶ Z.1 :=
      { fst := a₀
        snd := b₀
        w := by
          refine Eq.trans ?_ (Category.id_comp _).symm
          exact ClassicalPrestack.FiberProductPoint.Hom.ext
            ((congrArg (· ≫ θ₁.hom) (CategoryTheory.Functor.map_id c.toFunctor Q.fst)).trans
              (Category.id_comp _))
            (θ₂.inv_hom_id.trans (CategoryTheory.Functor.map_id _ _).symm) }
    let W := fiberProduct (imageProd a c g) ((prodBaseChange t S).comp (BasedFunctor.id _))
    have hm : W.p.IsHomLift (𝟙 A) m :=
      IsHomLift.of_fac' _ _ _ Z.2 Z.2 (eq_eqToHom_conj_id Z.2 (R.p.map_id _))
    have := W.isStronglyCocartesian_of_isHomLift (𝟙 A) m
    have hiso : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso W.p (𝟙 A) m
    exact ⟨⟨P₀, Z.2⟩, ⟨⟨⟨m, hm⟩,
      ⟨@inv _ _ _ _ m hiso, @IsHomLift.lift_id_inv_isIso _ _ _ _ W.p A _ _ m hiso hm⟩,
      Subtype.ext (@IsIso.hom_inv_id _ _ _ _ m hiso),
      Subtype.ext (@IsIso.inv_hom_id _ _ _ _ m hiso)⟩⟩⟩⟩
  exact { }

end Square

/-- Push-forward along the maps of `R ×_P T` to `S × T` commutes with a change of `T`, once these
maps are universally left adjointable. -/
theorem leftAdjointsCommute_imageProd {k : Type u} [Field k] [CharZero k]
    {R S P T T' : ClassicalPrestack k} (a : R.toBasedCategory ⥤ᵇ P.toBasedCategory)
    (c : R.toBasedCategory ⥤ᵇ S.toBasedCategory) (g : T.toBasedCategory ⥤ᵇ P.toBasedCategory)
    (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)
    (hf : IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap (imageProd a c g)))
    (hb : IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (imageProd a c (t.comp g)))) :
    InfinityCat.LeftAdjointsCommute
      (underlyingPullback (ClassicalPrestack.deRhamMap (imageProd a c g)))
      (underlyingPullback (ClassicalPrestack.deRhamMap (imageProd a c (t.comp g))))
      (underlyingPullback (ClassicalPrestack.deRhamMap (fiberProductMap a g t)))
      (underlyingPullback (ClassicalPrestack.deRhamMap (prodBaseChange t S))) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : SSet.Quasicategory (moduleFamily k) :=
    SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have w : ClassicalPrestack.deRhamMap (fiberProductMap a g t) ≫
      ClassicalPrestack.deRhamMap (imageProd a c g) =
    ClassicalPrestack.deRhamMap (imageProd a c (t.comp g)) ≫
      ClassicalPrestack.deRhamMap (prodBaseChange t S) :=
    (deRhamMap_comp' _ _).symm.trans ((congrArg ClassicalPrestack.deRhamMap
      (fiberProductMap_comp_imageProd a c g t)).trans (deRhamMap_comp' _ _))
  exact leftAdjointsCommute_of_isEquivalence hf hb w
    (isEquivalence_sheafPullback_lift_deRhamMap (imageProdLift a c g t) rfl rfl
      (fun A _ => isEquivalence_fiber_imageProdLift a c g t A) w)

variable {k : Type u} [Field k] [CharZero k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSeparated X.hom] {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G))
  {H : ClassicalPrestack k} (ρ : StackLine H)
  (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory) {T T' : ClassicalPrestack k}
  (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)
  (t : T'.toBasedCategory ⥤ᵇ T.toBasedCategory)
  (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
    (L.pullback (heckeModified X G ι)))

/-- **Push-forward along `h'` commutes with base change**, once it is universally left
adjointable over both bases. -/
theorem leftAdjointsCommute_heckeGerbeTarget
    (hf : IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)))
    (hb : IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r (t.comp g) φ))) :
    InfinityCat.LeftAdjointsCommute
      (underlyingPullback (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)))
      (underlyingPullback (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r (t.comp g) φ)))
      (underlyingPullback (ClassicalPrestack.deRhamMap (heckeGerbeBaseChange L ρ r g t)))
      (underlyingPullback (ClassicalPrestack.deRhamMap (rootGerbeBaseChange L t))) :=
  leftAdjointsCommute_imageProd (heckeRootsPoints L ρ r)
    ((squareRootGerbeTensor _ _).comp (squareRootGerbeMap (heckeModified X G ι) φ)) g t hf hb

end LanglandsSpectral
