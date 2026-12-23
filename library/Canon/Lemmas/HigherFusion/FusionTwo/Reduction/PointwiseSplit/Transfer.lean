/-
The pseudofunctor of a monad on a module 2-functor split pointwise.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.MonadSquares

/-!
# The pseudofunctor of a pointwise split monad

A monad on a module 2-functor `F` whose value at each object is split through some object gives
a pseudofunctor through these objects, receiving linear squares from `F`, and components of a
candidate `χ` that are equivalences.

* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting`: splittings at all objects.
* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.splitFunctor`: the pseudofunctor.
* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.isEquivalence_χApp`: the components of `χ`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctor A B}

/-- Splittings at all objects of a monad on a module 2-functor. -/
structure PointwiseSplitting (P : F ⟶ F) (μ : P ≫ P ⟶ P) (η : 𝟙 F ⟶ P) where
  /-- The objects. -/
  obj (m : M) : N
  /-- The free 1-morphisms. -/
  left (m : M) : F.obj m ⟶ obj m
  /-- The splittings. -/
  descent (m : M) : Codescent (monadMulApp P μ m) (monadOneApp P η m) (left m)

namespace PointwiseSplitting

variable [∀ a b : N, IsIdempotentComplete (a ⟶ b)] {P : F ⟶ F} {μ : P ≫ P ⟶ P} {η : 𝟙 F ⟶ P}
  (S : PointwiseSplitting P μ η)

/-- A linear square over each 1-morphism exists. -/
theorem exists_sq {m m' : M} (x : m ⟶ m') :
    ∃ (v : S.obj m ⟶ S.obj m') (σ : S.left m ≫ v ≅ F.map x ≫ S.left m'),
      IsLinearSquare (S.descent m).act (S.descent m').act (monadNat P x) σ :=
  (S.descent m).exists_linear (S.descent m') _ (isMonadSquare_monadNat P μ η x)

/-- The descended 1-morphism. -/
def map {m m' : M} (x : m ⟶ m') : S.obj m ⟶ S.obj m' := (S.exists_sq x).choose

/-- The square over a 1-morphism. -/
def sq {m m' : M} (x : m ⟶ m') : S.left m ≫ S.map x ≅ F.map x ≫ S.left m' :=
  (S.exists_sq x).choose_spec.choose

/-- The square over a 1-morphism is linear. -/
theorem linear_sq {m m' : M} (x : m ⟶ m') :
    IsLinearSquare (S.descent m).act (S.descent m').act (monadNat P x) (S.sq x) :=
  (S.exists_sq x).choose_spec.choose_spec

/-- A 2-morphism descends. -/
theorem exists_map₂ {m m' : M} {x y : m ⟶ m'} (φ : x ⟶ y) :
    ∃ t, SquareComm (S.sq x) (S.sq y) (F.map₂ φ) t :=
  (S.descent m).exists_squareComm (S.linear_sq x) (S.linear_sq y)
    (P.trans.naturality_symm_map₂ φ)

/-- The descended 2-morphism. -/
def map₂ {m m' : M} {x y : m ⟶ m'} (φ : x ⟶ y) : S.map x ⟶ S.map y := (S.exists_map₂ φ).choose

/-- The squares commute with 2-morphisms. -/
theorem squareComm_map₂ {m m' : M} {x y : m ⟶ m'} (φ : x ⟶ y) :
    SquareComm (S.sq x) (S.sq y) (F.map₂ φ) (S.map₂ φ) :=
  (S.exists_map₂ φ).choose_spec

/-- The identity constraint descends. -/
theorem exists_mapId (m : M) :
    ∃ f : S.map (𝟙 m) ≅ 𝟙 (S.obj m),
      SquareComm (S.sq (𝟙 m)) (idNat (S.left m)) (F.mapId m).hom f.hom :=
  (S.descent m).exists_iso (S.linear_sq (𝟙 m)) (linear_id _) (F.mapId m)
    (P.trans.naturality_symm_mapId m)

/-- The identity constraint. -/
def mapId (m : M) : S.map (𝟙 m) ≅ 𝟙 (S.obj m) := (S.exists_mapId m).choose

/-- The squares commute with the identity constraints. -/
theorem squareComm_mapId (m : M) :
    SquareComm (S.sq (𝟙 m)) (idNat (S.left m)) (F.mapId m).hom (S.mapId m).hom :=
  (S.exists_mapId m).choose_spec

/-- The composition constraint descends. -/
theorem exists_mapComp {m m' m'' : M} (x : m ⟶ m') (y : m' ⟶ m'') :
    ∃ f : S.map (x ≫ y) ≅ S.map x ≫ S.map y,
      SquareComm (S.sq (x ≫ y)) (pasteNat (S.sq x) (S.sq y)) (F.mapComp x y).hom f.hom :=
  (S.descent m).exists_iso (S.linear_sq (x ≫ y)) ((S.linear_sq x).pasteNat (S.linear_sq y))
    (F.mapComp x y) (P.trans.naturality_symm_mapComp x y)

/-- The composition constraint. -/
def mapComp {m m' m'' : M} (x : m ⟶ m') (y : m' ⟶ m'') :
    S.map (x ≫ y) ≅ S.map x ≫ S.map y :=
  (S.exists_mapComp x y).choose

/-- The squares commute with the composition constraints. -/
theorem squareComm_mapComp {m m' m'' : M} (x : m ⟶ m') (y : m' ⟶ m'') :
    SquareComm (S.sq (x ≫ y)) (pasteNat (S.sq x) (S.sq y)) (F.mapComp x y).hom
      (S.mapComp x y).hom :=
  (S.exists_mapComp x y).choose_spec

omit [∀ a b : N, IsIdempotentComplete (a ⟶ b)] in
/-- Descended 2-morphisms over the same one are equal. -/
theorem eq_of_squareComm {m : M} {d a' : N} {l' : a' ⟶ d} {u u₂ : F.obj m ⟶ a'}
    {v v₂ : S.obj m ⟶ d} {σ : S.left m ≫ v ≅ u ≫ l'} {σ₂ : S.left m ≫ v₂ ≅ u₂ ≫ l'}
    {s s' : u ⟶ u₂} {t t' : v ⟶ v₂} (h : SquareComm σ σ₂ s t) (h' : SquareComm σ σ₂ s' t')
    (hs : s = s') : t = t' :=
  (S.descent m).squareComm_unique h (hs ▸ h')

/-- **The pseudofunctor through the splitting objects.** -/
def splitFunctor : M ⥤ᵖ N where
  obj := S.obj
  map := S.map
  map₂ := S.map₂
  map₂_id f := S.eq_of_squareComm (S.squareComm_map₂ (𝟙 f)) (SquareComm.refl _) (F.map₂_id f)
  map₂_comp φ ψ := S.eq_of_squareComm (S.squareComm_map₂ (φ ≫ ψ))
    ((S.squareComm_map₂ φ).comp (S.squareComm_map₂ ψ)) (F.map₂_comp φ ψ)
  mapId := S.mapId
  mapComp := S.mapComp
  map₂_whisker_left f g h φ := S.eq_of_squareComm (S.squareComm_map₂ (f ◁ φ))
    ((S.squareComm_mapComp f g).comp (((S.squareComm_map₂ φ).whiskerLeft (S.sq f)).comp
      (SquareComm.inv _ _ (S.squareComm_mapComp f h)))) (F.map₂_whisker_left f φ)
  map₂_whisker_right φ h := S.eq_of_squareComm (S.squareComm_map₂ (φ ▷ h))
    ((S.squareComm_mapComp _ h).comp (((S.squareComm_map₂ φ).whiskerRight (S.sq h)).comp
      (SquareComm.inv _ _ (S.squareComm_mapComp _ h)))) (F.map₂_whisker_right φ h)
  map₂_associator f g h := S.eq_of_squareComm (S.squareComm_map₂ (α_ f g h).hom)
    ((S.squareComm_mapComp (f ≫ g) h).comp <|
      ((S.squareComm_mapComp f g).whiskerRight (S.sq h)).comp <|
      (SquareComm.associator_hom _ _ _).comp <|
      ((SquareComm.inv _ _ (S.squareComm_mapComp g h)).whiskerLeft (S.sq f)).comp
        (SquareComm.inv _ _ (S.squareComm_mapComp f (g ≫ h)))) (F.map₂_associator f g h)
  map₂_left_unitor f := S.eq_of_squareComm (S.squareComm_map₂ (λ_ f).hom)
    ((S.squareComm_mapComp _ f).comp (((S.squareComm_mapId _).whiskerRight (S.sq f)).comp
      (SquareComm.leftUnitor_hom _))) (F.map₂_left_unitor f)
  map₂_right_unitor f := S.eq_of_squareComm (S.squareComm_map₂ (ρ_ f).hom)
    ((S.squareComm_mapComp f _).comp (((S.squareComm_mapId _).whiskerLeft (S.sq f)).comp
      (SquareComm.rightUnitor_hom _))) (F.map₂_right_unitor f)

/-- A linear square over each component of `χ` exists. -/
theorem exists_χSq (c : C) (m : M) :
    ∃ (v : B.actObj c (S.obj m) ⟶ S.obj (A.actObj c m))
      (σ : B.actHom (𝟙 c) (S.left m) ≫ v ≅ F.χApp c m ≫ S.left (A.actObj c m)),
      IsLinearSquare (B.actDescent c (S.descent m)).act (S.descent (A.actObj c m)).act
        (monadAct P c m) σ :=
  (B.actDescent c (S.descent m)).exists_linear (S.descent (A.actObj c m)) _
    (isMonadSquare_monadAct P μ η c m)

/-- The descended component of `χ`. -/
def χApp (c : C) (m : M) : B.actObj c (S.obj m) ⟶ S.obj (A.actObj c m) :=
  (S.exists_χSq c m).choose

/-- The square over a component of `χ`. -/
def χSq (c : C) (m : M) :
    B.actHom (𝟙 c) (S.left m) ≫ S.χApp c m ≅ F.χApp c m ≫ S.left (A.actObj c m) :=
  (S.exists_χSq c m).choose_spec.choose

/-- The square over a component of `χ` is linear. -/
theorem linear_χSq (c : C) (m : M) :
    IsLinearSquare (B.actDescent c (S.descent m)).act (S.descent (A.actObj c m)).act (monadAct P c m)
      (S.χSq c m) :=
  (S.exists_χSq c m).choose_spec.choose_spec

/-- **The descended components of `χ` are equivalences.** -/
theorem isEquivalence_χApp (c : C) (m : M) : IsEquivalence (S.χApp c m) := by
  obtain ⟨e, he⟩ := F.χ_isEquivalence (c, m)
  have he' : e.hom = F.χApp c m := he
  exact (B.actDescent c (S.descent m)).isEquivalence_of_linear (S.descent (A.actObj c m))
    ⟨e.inv, ⟨e.unit ≪≫ whiskerRightIso (eqToIso he') e.inv⟩,
      ⟨whiskerLeftIso e.inv (eqToIso he'.symm) ≪≫ e.counit⟩⟩
    (isMonadSquare_monadAct P μ η c m) (S.linear_χSq c m)

end PointwiseSplitting

end HigherFusion.ModuleTwoFunctor
