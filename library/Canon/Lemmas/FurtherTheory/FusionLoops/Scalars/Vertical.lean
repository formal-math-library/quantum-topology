import Canon.Lemmas.FurtherTheory.FusionLoops.Families.Composition
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.Calculus
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.RelativeComposite

/-!
# Products along vertical composition

* `sideFactor_eq_targetSide`: the factor at the unit, read among arrows with ends in the source.
* `zeroFactor_eq_sourceSide`: the image in the source, read among arrows with ends in it.
* `isUnitMultiple_compComposite`: Composition with a fixed 2-morphism on either side takes products
  to products.
* `compositionFunctor`: Composition with a fixed 2-morphism after takes products to products.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory _root_.HigherCat
  HigherCat HigherCat.NUpleSimplicialSpace TensorCat BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Readings

/-- Two maps of arrows followed by the comparison with the arrows with ends in a source, the ends
named through a composite, compose. -/
theorem homSpaceMapOfEq_comp_toRelHom {n : ℕ} {X Y Z R R' X₀ : NUpleSimplicialSpace.{0} (n + 1)}
    {v : R ⟶ Z} (r₁ : X₀ ⟶ R') (r₂ : R' ⟶ R) (f : X ⟶ Y) (g : Y ⟶ Z) {x y : X.Obj}
    {k k' : X₀.Obj} {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    (hx' : objMap g x' = objMap v (objMap r₂ (objMap r₁ k)))
    (hy' : objMap g y' = objMap v (objMap r₂ (objMap r₁ k')))
    (hx'' : objMap (f ≫ g) x = objMap v (objMap (r₁ ≫ r₂) k))
    (hy'' : objMap (f ≫ g) y = objMap v (objMap (r₁ ≫ r₂) k')) :
    homSpaceMapOfEq f hx hy ≫ homSpaceMapOfEq g hx' hy' ≫
        homSpaceToRelHom v (objMap r₂ (objMap r₁ k)) (objMap r₂ (objMap r₁ k')) =
      homSpaceMapOfEq (f ≫ g) hx'' hy'' ≫
        homSpaceToRelHom v (objMap (r₁ ≫ r₂) k) (objMap (r₁ ≫ r₂) k') :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ homSpaceToRelHom v _ _)
      (homSpaceMapOfEq_comp f g hx hy hx' hy' hx'' hy'').symm)

/-- An image of arrows, the ends carried to the arrows with ends in a further space, is the image
under the composite. -/
theorem homSpaceMap_comp_toRelId_comp {m : ℕ} {X₀ R' R : NUpleSimplicialSpace.{0} (m + 2)}
    (r₁ : X₀ ⟶ R') (r₂ : R' ⟶ R) (h : 𝟙 R' ≫ r₂ = r₂ ≫ 𝟙 R) (k k' : X₀.Obj) :
    homSpaceMap r₁ k k' ≫ homSpaceToRelHom (𝟙 R') (objMap r₁ k) (objMap r₁ k') ≫
        relHomMap r₂ r₂ h =
      sourceSide (r₁ ≫ r₂) k k' := by
  refine (congrArg (homSpaceMap r₁ k k' ≫ ·) (homSpaceMapOfEq_comp_toRelId r₂
    (e := objMap r₁ k) (e' := objMap r₁ k') rfl rfl).symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ homSpaceToRelHom (𝟙 R) (objMap (r₁ ≫ r₂) k) (objMap (r₁ ≫ r₂) k'))
      (homSpaceMap_comp r₁ r₂ k k').symm)

/-- A map of arrows induced by an equal map is the map induced. -/
theorem homSpaceMapOfEq_eq_homSpaceMap {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}
    {c c' : X ⟶ Y} (h : c = c') {k k' : X.Obj} (hk : objMap c k = objMap c' k)
    (hk' : objMap c k' = objMap c' k') :
    homSpaceMapOfEq c hk hk' = homSpaceMap c' k k' := by
  subst h
  rfl

variable {U X A B : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X} {p : A ⟶ B} {q : B ⟶ X} {r : A ⟶ U}

/-- The images of arrows between images from `A` among the arrows with ends in the source. -/
def sideArrow (h : p ≫ q = r ≫ u) (a b : A.Obj) :
    B.homSpace (objMap p a) (objMap p b) ⟶ relHom u :=
  homSpaceMapOfEq q (congrArg (fun t => objMap t a) h) (congrArg (fun t => objMap t b) h) ≫
    homSpaceToRelHom u (objMap r a) (objMap r b)

/-- The square of arrows over a square of objects. -/
theorem homSpaceMap_comp_sideArrow (h : p ≫ q = r ≫ u) (a b : A.Obj) :
    homSpaceMap p a b ≫ sideArrow h a b =
      (homSpaceMap r a b ≫ toRelId U (objMap r a) (objMap r b)) ≫ endsRel u :=
  homSpaceMap_comp_targetSide h a b

/-- The factor at the unit, read among arrows with ends in the source. -/
theorem sideFactor_eq_targetSide (h : p ≫ q = r ≫ u) {a b : A.Obj} (f f' : (A.homSpace a b).Obj) :
    sideFactor (f := f) (f' := f') h =
      targetSide (homSpaceMap_comp_sideArrow h a b) f f' := by
  have e := homSpaceToRelHom_comp_relHomMap (toRelId U (objMap r a) (objMap r b))
    (homSpaceToRelHom u (objMap r a) (objMap r b))
    (homSpaceMap_comp_homSpaceToRelHom u (objMap r a) (objMap r b))
    (objMap (homSpaceMap r a b) f) (objMap (homSpaceMap r a b) f')
  unfold sideFactor toClosedTwo targetSide twoHomMap sideArrow
  refine (congrArg (homSpaceMapOfEq _ _ _ ≫ ·) e).trans ?_
  exact homSpaceMapOfEq_comp_toRelHom (homSpaceMap r a b)
    (toRelId U (objMap r a) (objMap r b))
    (homSpaceMapOfEq q (congrArg (fun t => objMap t a) h) (congrArg (fun t => objMap t b) h))
    (homSpaceToRelHom u (objMap r a) (objMap r b)) _ _ _ _ _ _

/-- The image in the source, read among arrows with ends in it. -/
theorem zeroFactor_eq_sourceSide (r : A ⟶ U) {a b : A.Obj} (f f' : (A.homSpace a b).Obj) :
    zeroFactor r f f' =
      sourceSide (homSpaceMap r a b ≫ toRelId U (objMap r a) (objMap r b)) f f' := by
  have hi : twoHomImage r f f' = homSpaceMap (homSpaceMap r a b) f f' :=
    homSpaceMapOfEq_eq_homSpaceMap (homSpaceMapOfEq_rfl r a b)
      (congrArg (fun t => objMap t f) (homSpaceMapOfEq_rfl r a b))
      (congrArg (fun t => objMap t f') (homSpaceMapOfEq_rfl r a b))
  unfold zeroFactor
  rw [hi]
  exact homSpaceMap_comp_toRelId_comp (homSpaceMap r a b) (toRelId U (objMap r a) (objMap r b))
    (by simp) f f'

/-- The images of 2-morphisms are the images of arrows of arrows. -/
theorem twoHomImage_eq (i : A ⟶ B) {a b : A.Obj} (f f' : (A.homSpace a b).Obj) :
    twoHomImage i f f' = homSpaceMapOfEq (homSpaceMap i a b) rfl rfl :=
  homSpaceMapOfEq_eq_homSpaceMap (homSpaceMapOfEq_rfl i a b)
    (congrArg (fun t => objMap t f) (homSpaceMapOfEq_rfl i a b))
    (congrArg (fun t => objMap t f') (homSpaceMapOfEq_rfl i a b))

/-- The retractions of 2-morphisms are retractions of arrows of arrows. -/
theorem twoHomRetract_eq {i : A ⟶ B} {g : B ⟶ A} (h : i ≫ g = 𝟙 A) {a b : A.Obj}
    (h' : homSpaceMap i a b ≫ homSpaceMapOfEq g (objMap_retract h a) (objMap_retract h b) = 𝟙 _)
    (f f' : (A.homSpace a b).Obj) :
    twoHomRetract (f := f) (f' := f') h = retractSide h' f f' :=
  rfl

end Readings

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' f'' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

-- Unifying the spaces of witnesses with the generic statement takes many heartbeats.
set_option maxHeartbeats 400000 in
/-- Composition with a fixed 2-morphism on either side takes products to products. -/
theorem isUnitMultiple_compComposite (hC : IsSymmetricMonoidalComplete C)
    {P Q : hoCat (((C.obj (1 : ℕ)).homSpace x y).compSpace f f' f'')} (w w' : P ⟶ Q)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) :
    ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f'')).map w =
        (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f'')).map w' →
      IsUnitMultiple φ ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'')).map w)
          ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'')).map w') →
        IsUnitMultiple φ
          ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compComposite f f' f'')).map w)
          ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compComposite f f' f'')).map w')) ∧
    ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'')).map w =
        (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'')).map w' →
      IsUnitMultiple φ ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f'')).map w)
          ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f'')).map w') →
        IsUnitMultiple φ
          ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compComposite f f' f'')).map w)
          ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compComposite f f' f'')).map w')) := by
  obtain ⟨e⟩ := nonempty_obj_zero hC
  have s0 := (hC.2 (0 : ℕ)).1
  have c0 := hC.1.isWeakEquivalence_toUnit_obj_zero
  have k0 := s0.kanComplex_level
  have hR : ∀ {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (hg : inclSecond ≫ g = 𝟙 _),
      homSpaceMap (C.map inclSecond) x y ≫
        homSpaceMapOfEq (C.map g) (objMap_retract (map_inclSecond_comp C hg) x)
          (objMap_retract (map_inclSecond_comp C hg) y) = 𝟙 _ := fun hg =>
    homSpaceMap_comp_retractSide (map_inclSecond_comp C hg) x y
  let h₁ := map_inclSecond_comp C inclSecond_comp_segalMorphism_one
  let h₂ := map_inclSecond_comp C inclSecond_comp_foldMorphism
  let h₃ := map_inclSecond_comp_segalMorphism_zero C
  have key := exists_factor_compComposite (m := 0) (hR inclSecond_comp_segalMorphism_one)
    (hR inclSecond_comp_foldMorphism) (homSpaceMap_comp_sideArrow h₃ x y)
    (CellSeparation.isNFoldSegal_relHom (𝟙 (C.obj (0 : ℕ))) s0 s0)
    (isWeakEquivalence_toUnit_relHom (𝟙 (C.obj (0 : ℕ))) c0 k0 k0 c0)
    (isCompleteNFoldSegal_relHom (C.map (SegalGamma.unitHom (1 : ℕ))) c0 k0 (hC.2 (1 : ℕ)) e)
    (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)
    (isCompleteNFoldSegal_homSpace (hC.2 (2 : ℕ)) _ _)
    (objMap (toRelId (C.obj (0 : ℕ)) e e) ((C.obj (0 : ℕ)).idHom e))
    (Iab := twoHomImage (C.map inclSecond) f f') (twoHomImage_eq _ f f')
    (Ibc := twoHomImage (C.map inclSecond) f' f'') (twoHomImage_eq _ f' f'')
    (Iac := twoHomImage (C.map inclSecond) f f'') (twoHomImage_eq _ f f'')
    (Rab := twoHomRetract h₁) (Qab := twoHomRetract h₂)
    (twoHomRetract_eq h₁ _ f f') (twoHomRetract_eq h₂ _ f f')
    (Rbc := twoHomRetract h₁) (Qbc := twoHomRetract h₂)
    (twoHomRetract_eq h₁ _ f' f'') (twoHomRetract_eq h₂ _ f' f'')
    (Rac := twoHomRetract h₁) (Qac := twoHomRetract h₂)
    (twoHomRetract_eq h₁ _ f f'') (twoHomRetract_eq h₂ _ f f'')
    (Fab := sideFactor h₃) (sideFactor_eq_targetSide h₃ f f')
    (Fbc := sideFactor h₃) (sideFactor_eq_targetSide h₃ f' f'')
    (Fac := sideFactor h₃) (sideFactor_eq_targetSide h₃ f f'')
    (Zab := zeroFactor (C.map toZeroHom) f f') (zeroFactor_eq_sourceSide _ f f')
    (Zbc := zeroFactor (C.map toZeroHom) f' f'') (zeroFactor_eq_sourceSide _ f' f'')
    (Zac := zeroFactor (C.map toZeroHom) f f'') (zeroFactor_eq_sourceSide _ f f'')
    (p := P) (q := Q) w w'
  dsimp only [Nat.reduceAdd] at key
  exact key (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
    (hoCat_retract_comp inclSecond_comp_foldMorphism) hoCat_side_comp
    (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
    (hoCat_retract_comp inclSecond_comp_foldMorphism) hoCat_side_comp
    (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
    (hoCat_retract_comp inclSecond_comp_foldMorphism) hoCat_side_comp φ

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

open FusionFieldTheory

open scoped Bicategory CategoryTheory.Prod

noncomputable section

namespace HigherFusion

section Composition

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' f'' : ((C.obj (1 : ℕ)).homSpace x y).Obj}

/-- Composition with a fixed 2-morphism after takes products to products. -/
theorem IsUnitMultiple.compositionFunctor (hC : IsSymmetricMonoidalComplete C)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ)
    {l l' : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f' f'')} (ξ : l ⟶ l') :
    IsUnitMultiple φ
      ((Core.compositionFunctor f f' f'' (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)).map
        (Prod.mkHom η ξ))
      ((Core.compositionFunctor f f' f'' (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)).map
        (Prod.mkHom θ ξ)) := by
  have := Core.isEquivalence_witnessPair f f' f'' (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y)
  let e := (Core.witnessPair f f' f'').asEquivalence
  have hp : ∀ (μ : g ⟶ h), (Core.witnessPair f f' f'').map (e.inverse.map (Prod.mkHom μ ξ)) =
      e.counit.app _ ≫ Prod.mkHom μ ξ ≫ e.counitInv.app _ := fun μ => e.fun_inv_map _ _ _
  refine (isUnitMultiple_compComposite hC (e.inverse.map (Prod.mkHom η ξ))
    (e.inverse.map (Prod.mkHom θ ξ)) φ).1
    ((congrArg Prod.snd (hp η)).trans (congrArg Prod.snd (hp θ)).symm) ?_
  rw [show (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'')).map
      (e.inverse.map (Prod.mkHom η ξ)) = _ from congrArg Prod.fst (hp η),
    show (hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'')).map
      (e.inverse.map (Prod.mkHom θ ξ)) = _ from congrArg Prod.fst (hp θ)]
  exact H.comp hC _ _

end Composition

end HigherFusion

end

end FurtherTheory.FusionLoops
