/-
The pseudofunctor of a family of module 2-functors summed pointwise.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.ActionFaces
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.Cover

/-!
# Pointwise sums of module 2-functors

A family of module 2-functors with a cover of an object by their values at each object, stable
under the actions, gives a pseudofunctor through these objects and components of a candidate `χ`
that are equivalences.

* `HigherFusion.ModuleTwoFunctor.PointwiseSum`: covers at all objects.
* `HigherFusion.ModuleTwoFunctor.PointwiseSum.sumFunctor`: the pseudofunctor.
* `HigherFusion.ModuleTwoFunctor.PointwiseSum.isEquivalence_χApp`: the components of `χ`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {J : Type*}

/-- Covers at all objects by the values of a family of module 2-functors. -/
structure PointwiseSum (F : J → ModuleTwoFunctor A B) where
  /-- The objects. -/
  obj (m : M) : N
  /-- The inclusions. -/
  left (m : M) (j : J) : (F j).obj m ⟶ obj m
  cover (m : M) : IsCover (left m)
  actCover (c : C) (m : M) : IsCover fun j => B.actHom (𝟙 c) (left m j)

namespace PointwiseSum

variable {F : J → ModuleTwoFunctor A B} (S : PointwiseSum F)

/-- Squares over each 1-morphism exist. -/
theorem exists_sq {m m' : M} (x : m ⟶ m') :
    ∃ (v : S.obj m ⟶ S.obj m') (_ : ∀ j, S.left m j ≫ v ≅ (F j).map x ≫ S.left m' j), True :=
  (S.cover m).exists_square (fun j => (F j).map x) (S.left m')

/-- The summed 1-morphism. -/
def map {m m' : M} (x : m ⟶ m') : S.obj m ⟶ S.obj m' := (S.exists_sq x).choose

/-- The square over a 1-morphism. -/
def sq {m m' : M} (x : m ⟶ m') (j : J) :
    S.left m j ≫ S.map x ≅ (F j).map x ≫ S.left m' j :=
  (S.exists_sq x).choose_spec.choose j

/-- The summed 2-morphism. -/
def map₂ {m m' : M} {x y : m ⟶ m'} (φ : x ⟶ y) : S.map x ⟶ S.map y :=
  ((S.cover m).exists_squareComm (S.sq x) (S.sq y) fun j => (F j).map₂ φ).choose

/-- The squares commute with 2-morphisms. -/
theorem squareComm_map₂ {m m' : M} {x y : m ⟶ m'} (φ : x ⟶ y) (j : J) :
    SquareComm (S.sq x j) (S.sq y j) ((F j).map₂ φ) (S.map₂ φ) :=
  ((S.cover m).exists_squareComm (S.sq x) (S.sq y) fun j => (F j).map₂ φ).choose_spec j

/-- The identity constraint. -/
def mapId (m : M) : S.map (𝟙 m) ≅ 𝟙 (S.obj m) :=
  ((S.cover m).exists_iso (S.sq (𝟙 m)) (fun j => idNat (S.left m j))
    fun j => (F j).mapId m).choose

/-- The squares commute with the identity constraints. -/
theorem squareComm_mapId (m : M) (j : J) :
    SquareComm (S.sq (𝟙 m) j) (idNat (S.left m j)) ((F j).mapId m).hom (S.mapId m).hom :=
  ((S.cover m).exists_iso (S.sq (𝟙 m)) (fun j => idNat (S.left m j))
    fun j => (F j).mapId m).choose_spec j

/-- The composition constraint. -/
def mapComp {m m' m'' : M} (x : m ⟶ m') (y : m' ⟶ m'') :
    S.map (x ≫ y) ≅ S.map x ≫ S.map y :=
  ((S.cover m).exists_iso (S.sq (x ≫ y)) (fun j => pasteNat (S.sq x j) (S.sq y j))
    fun j => (F j).mapComp x y).choose

/-- The squares commute with the composition constraints. -/
theorem squareComm_mapComp {m m' m'' : M} (x : m ⟶ m') (y : m' ⟶ m'') (j : J) :
    SquareComm (S.sq (x ≫ y) j) (pasteNat (S.sq x j) (S.sq y j)) ((F j).mapComp x y).hom
      (S.mapComp x y).hom :=
  ((S.cover m).exists_iso (S.sq (x ≫ y)) (fun j => pasteNat (S.sq x j) (S.sq y j))
    fun j => (F j).mapComp x y).choose_spec j

/-- Summed 2-morphisms over the same ones are equal. -/
theorem eq_of_squareComm {m : M} {d : N} {a' : J → N} {l' : ∀ j, a' j ⟶ d}
    {u u₂ : ∀ j, (F j).obj m ⟶ a' j} {v v₂ : S.obj m ⟶ d}
    {σ : ∀ j, S.left m j ≫ v ≅ u j ≫ l' j} {σ₂ : ∀ j, S.left m j ≫ v₂ ≅ u₂ j ≫ l' j}
    {s s' : ∀ j, u j ⟶ u₂ j} {t t' : v ⟶ v₂} (h : ∀ j, SquareComm (σ j) (σ₂ j) (s j) t)
    (h' : ∀ j, SquareComm (σ j) (σ₂ j) (s' j) t') (hs : ∀ j, s j = s' j) : t = t' :=
  (S.cover m).squareComm_unique h fun j => (hs j).symm ▸ h' j

/-- **The pseudofunctor through the sums.** -/
def sumFunctor : M ⥤ᵖ N where
  obj := S.obj
  map := S.map
  map₂ := S.map₂
  map₂_id f := S.eq_of_squareComm (S.squareComm_map₂ (𝟙 f)) (fun j => SquareComm.refl (S.sq f j))
    fun j => (F j).map₂_id f
  map₂_comp φ ψ := S.eq_of_squareComm (S.squareComm_map₂ (φ ≫ ψ))
    (fun j => (S.squareComm_map₂ φ j).comp (S.squareComm_map₂ ψ j)) fun j => (F j).map₂_comp φ ψ
  mapId := S.mapId
  mapComp := S.mapComp
  map₂_whisker_left f g h φ := S.eq_of_squareComm (S.squareComm_map₂ (f ◁ φ))
    (fun j => (S.squareComm_mapComp f g j).comp
      (((S.squareComm_map₂ φ j).whiskerLeft (S.sq f j)).comp
        (SquareComm.inv _ _ (S.squareComm_mapComp f h j))))
    fun j => (F j).map₂_whisker_left f φ
  map₂_whisker_right φ h := S.eq_of_squareComm (S.squareComm_map₂ (φ ▷ h))
    (fun j => (S.squareComm_mapComp _ h j).comp
      (((S.squareComm_map₂ φ j).whiskerRight (S.sq h j)).comp
        (SquareComm.inv _ _ (S.squareComm_mapComp _ h j))))
    fun j => (F j).map₂_whisker_right φ h
  map₂_associator f g h := S.eq_of_squareComm (S.squareComm_map₂ (α_ f g h).hom)
    (fun j => (S.squareComm_mapComp (f ≫ g) h j).comp <|
      ((S.squareComm_mapComp f g j).whiskerRight (S.sq h j)).comp <|
      (SquareComm.associator_hom _ _ _).comp <|
      ((SquareComm.inv _ _ (S.squareComm_mapComp g h j)).whiskerLeft (S.sq f j)).comp
        (SquareComm.inv _ _ (S.squareComm_mapComp f (g ≫ h) j)))
    fun j => (F j).map₂_associator f g h
  map₂_left_unitor f := S.eq_of_squareComm (S.squareComm_map₂ (λ_ f).hom)
    (fun j => (S.squareComm_mapComp _ f j).comp
      (((S.squareComm_mapId _ j).whiskerRight (S.sq f j)).comp (SquareComm.leftUnitor_hom _)))
    fun j => (F j).map₂_left_unitor f
  map₂_right_unitor f := S.eq_of_squareComm (S.squareComm_map₂ (ρ_ f).hom)
    (fun j => (S.squareComm_mapComp f _ j).comp
      (((S.squareComm_mapId _ j).whiskerLeft (S.sq f j)).comp (SquareComm.rightUnitor_hom _)))
    fun j => (F j).map₂_right_unitor f

/-- Squares over each component of `χ` exist. -/
theorem exists_χSq (c : C) (m : M) :
    ∃ (v : B.actObj c (S.obj m) ⟶ S.obj (A.actObj c m))
      (_ : ∀ j, B.actHom (𝟙 c) (S.left m j) ≫ v ≅
        (F j).χApp c m ≫ S.left (A.actObj c m) j), True :=
  (S.actCover c m).exists_square (fun j => (F j).χApp c m) (S.left (A.actObj c m))

/-- The summed component of `χ`. -/
def χApp (c : C) (m : M) : B.actObj c (S.obj m) ⟶ S.obj (A.actObj c m) :=
  (S.exists_χSq c m).choose

/-- The square over a component of `χ`. -/
def χSq (c : C) (m : M) (j : J) :
    B.actHom (𝟙 c) (S.left m j) ≫ S.χApp c m ≅ (F j).χApp c m ≫ S.left (A.actObj c m) j :=
  (S.exists_χSq c m).choose_spec.choose j

/-- **The summed components of `χ` are equivalences.** -/
theorem isEquivalence_χApp (c : C) (m : M) : IsEquivalence (S.χApp c m) :=
  (S.actCover c m).isEquivalence (S.cover (A.actObj c m))
    (fun j => by
      obtain ⟨e, he⟩ := (F j).χ_isEquivalence (c, m)
      have he' : e.hom = (F j).χApp c m := he
      exact ⟨e.inv, ⟨e.unit ≪≫ whiskerRightIso (eqToIso he') e.inv⟩,
        ⟨whiskerLeftIso e.inv (eqToIso he'.symm) ≪≫ e.counit⟩⟩)
    (S.χSq c m)

end PointwiseSum

end HigherFusion.ModuleTwoFunctor
