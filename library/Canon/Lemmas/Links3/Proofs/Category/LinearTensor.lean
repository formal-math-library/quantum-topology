import Canon.Other.Proofs.Category.LinearTensor.Linear
import Canon.Published3.Category.LinearTensor

/-!
# The linear product of linear categories

The tensor product `Canon.LinearTensor k C D` of two linear categories over a commutative ring has
pairs of objects as objects and tensor products of spaces of morphisms as spaces of morphisms. For a
field `k` it is isomorphic to the official linear product, by a functor that is the identity on
pairs and on morphisms. Under this isomorphism the functor of two variables into the product, the
functors and the natural transformations out of it are the official ones.

## Main definitions

* `Published3.Links.LinearTensor.toOfficial`: the isomorphism, with the inverse `ofOfficial`.

## Main results

* `Published3.Links.LinearTensor.toOfficial_mk`, `toOfficial_homMk`: pairs of objects and of
  morphisms.
* `Published3.Links.LinearTensor.pair_toOfficial`: the functor `(f, g) ↦ f ⊗ g`.
* `Published3.Links.LinearTensor.toOfficial_lift`: the functor given by a bilinear functor.
* `Published3.Links.LinearTensor.whiskerLeft_natTrans`: the transformation given by a family that is
  natural for the morphisms `f ⊗ g`.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Published3.Links.LinearTensor

universe w v₁ v₂ v₃ u₁ u₂ u₃

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D]

variable {k C D} in
/-- The compositions agree. -/
theorem compBilin_eq (X Y Z : Canon.LinearTensor k C D)
    (f : (X.fst ⟶ Y.fst) ⊗[k] (X.snd ⟶ Y.snd)) (g : (Y.fst ⟶ Z.fst) ⊗[k] (Y.snd ⟶ Z.snd)) :
    Canon.LinearTensor.compBilin X Y Z f g =
      LinearTensor.compₗ (k := k) ⟨X.fst, X.snd⟩ ⟨Y.fst, Y.snd⟩ ⟨Z.fst, Z.snd⟩ f g := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | tmul c d => simp [Canon.LinearTensor.compBilin, LinearTensor.compₗ]

/-- The tensor product of two linear categories as the official linear product: the functor that is
the identity on pairs and on morphisms. -/
def toOfficial : Canon.LinearTensor k C D ⥤ LinearTensor k C D where
  obj X := ⟨X.fst, X.snd⟩
  map f := f
  map_id _ := rfl
  map_comp f g := compBilin_eq _ _ _ f g

/-- The inverse of the isomorphism. -/
def ofOfficial : LinearTensor k C D ⥤ Canon.LinearTensor k C D where
  obj X := (X.fst, X.snd)
  map f := f
  map_id _ := rfl
  map_comp {X Y Z} f g :=
    (compBilin_eq (k := k) (X.fst, X.snd) (Y.fst, Y.snd) (Z.fst, Z.snd) f g).symm

/-- The functors are inverse to each other. -/
theorem toOfficial_comp_ofOfficial : toOfficial k C D ⋙ ofOfficial k C D = 𝟭 _ :=
  rfl

/-- The functors are inverse to each other, in the other order. -/
theorem ofOfficial_comp_toOfficial : ofOfficial k C D ⋙ toOfficial k C D = 𝟭 _ :=
  rfl

instance : (toOfficial k C D).Additive where
  map_add := rfl

/-- The isomorphism is linear. -/
instance : (toOfficial k C D).Linear k where
  map_smul _ _ := rfl

/-- **Pairs of objects.** -/
theorem toOfficial_mk (X : C) (Y : D) :
    (toOfficial k C D).obj (Canon.LinearTensor.mk X Y) = ⟨X, Y⟩ :=
  rfl

/-- **Pairs of morphisms.** -/
theorem toOfficial_homMk {X Y : Canon.LinearTensor k C D} (f : X.fst ⟶ Y.fst)
    (g : X.snd ⟶ Y.snd) : (toOfficial k C D).map (Canon.LinearTensor.homMk f g) = f ⊗ₜ[k] g :=
  rfl

/-- **The functor of two variables into the linear product.** -/
theorem pair_toOfficial : Canon.LinearTensor.pair k C D ⋙
    (Functor.whiskeringRight D _ _).obj (toOfficial k C D) = LinearTensor.pair k C D :=
  rfl

variable {k C D} {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E]

/-- **The functor on the linear product given by a bilinear functor.** -/
theorem toOfficial_lift (F : C ⥤ D ⥤ E) [∀ X, (F.obj X).Additive] [∀ X, (F.obj X).Linear k]
    [∀ Y, (F.flip.obj Y).Additive] [∀ Y, (F.flip.obj Y).Linear k] :
    toOfficial k C D ⋙ LinearTensor.lift F = Canon.LinearTensor.lift F :=
  rfl

/-- **The natural transformation given by a family that is natural for pairs of morphisms.** -/
theorem whiskerLeft_natTrans {F G : LinearTensor k C D ⥤ E} [F.Additive] [G.Additive]
    (α : ∀ X, F.obj X ⟶ G.obj X)
    (h : ∀ {X Y : LinearTensor k C D} (f : X.fst ⟶ Y.fst) (g : X.snd ⟶ Y.snd),
      F.map (f ⊗ₜ[k] g : X ⟶ Y) ≫ α Y = α X ≫ G.map (f ⊗ₜ[k] g : X ⟶ Y)) :
    Functor.whiskerLeft (toOfficial k C D) (LinearTensor.natTrans α h) =
      Canon.LinearTensor.natTransMk (fun X => α ((toOfficial k C D).obj X)) fun X Y f g =>
        h (X := (toOfficial k C D).obj X) (Y := (toOfficial k C D).obj Y) f g :=
  rfl

end Published3.Links.LinearTensor
