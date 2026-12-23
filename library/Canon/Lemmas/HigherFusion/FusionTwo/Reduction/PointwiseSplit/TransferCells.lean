/-
The cells of the module 2-functor of a pointwise split monad.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.ActionFaces
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Transfer

/-!
# The cells of a pointwise split module 2-functor

The pseudonaturality cells of `χ` and the cells `ω`, `γ` of `F` descend to the pseudofunctor
through the splitting objects.

* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.splitData`: the data of a module 2-functor.
* `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.ω`,
  `HigherFusion.ModuleTwoFunctor.PointwiseSplitting.γ`: the descended cells.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor.PointwiseSplitting

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctor A B}
  {P : F ⟶ F} {μ : P ≫ P ⟶ P} {η : 𝟙 F ⟶ P} (S : PointwiseSplitting P μ η)

/-- Descended 2-morphisms under an action over the same one are equal. -/
theorem eq_of_actSquareComm {c : C} {m : M} {d a' : N} {l' : a' ⟶ d}
    {u u₂ : B.actObj c (F.obj m) ⟶ a'} {v v₂ : B.actObj c (S.obj m) ⟶ d}
    {σ : B.actHom (𝟙 c) (S.left m) ≫ v ≅ u ≫ l'} {σ₂ : B.actHom (𝟙 c) (S.left m) ≫ v₂ ≅ u₂ ≫ l'}
    {s s' : u ⟶ u₂} {t t' : v ⟶ v₂} (h : SquareComm σ σ₂ s t) (h' : SquareComm σ σ₂ s' t')
    (hs : s = s') : t = t' :=
  (B.actDescent c (S.descent m)).squareComm_unique h (hs ▸ h')

variable [∀ a b : N, IsIdempotentComplete (a ⟶ b)]

/-- The naturality cells of `χ` descend. -/
theorem exists_χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    ∃ e : B.actHom f (S.map x) ≫ S.χApp c' m' ≅ S.χApp c m ≫ S.map (A.actHom f x),
      SquareComm (pasteNat (B.actNat (idNat f).symm (S.sq x)) (S.χSq c' m'))
        (pasteNat (S.χSq c m) (S.sq (A.actHom f x))) (F.χNat f x).hom e.hom :=
  (B.actDescent c (S.descent m)).exists_iso
    ((B.linear_actNat f (S.descent m) (S.descent m') (S.linear_sq x)).pasteNat
      (S.linear_χSq c' m'))
    ((S.linear_χSq c m).pasteNat (S.linear_sq _)) (F.χNat f x) (monadAct_χNat P f x)

/-- The descended naturality cell of `χ`. -/
def χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    B.actHom f (S.map x) ≫ S.χApp c' m' ≅ S.χApp c m ≫ S.map (A.actHom f x) :=
  (S.exists_χNat f x).choose

/-- The squares commute with the naturality cells of `χ`. -/
theorem squareComm_χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    SquareComm (pasteNat (B.actNat (idNat f).symm (S.sq x)) (S.χSq c' m'))
      (pasteNat (S.χSq c m) (S.sq (A.actHom f x))) (F.χNat f x).hom (S.χNat f x).hom :=
  (S.exists_χNat f x).choose_spec

/-- The descended transformation `χ`. -/
def χ : ((Pseudofunctor.id C).prod S.splitFunctor).comp B.act ⟶ A.act.comp S.splitFunctor where
  app p := S.χApp p.1 p.2
  naturality f := S.χNat f.1 f.2
  naturality_naturality {p q f g} ζ :=
    S.eq_of_actSquareComm
      (((B.face_map₂ ζ.1 (S.squareComm_map₂ ζ.2)).whiskerRight (S.χSq q.1 q.2)).comp
        (S.squareComm_χNat g.1 g.2))
      ((S.squareComm_χNat f.1 f.2).comp
        ((S.squareComm_map₂ (A.act.map₂ ζ)).whiskerLeft (S.χSq p.1 p.2)))
      (F.χ.naturality_naturality ζ)
  naturality_id p :=
    S.eq_of_actSquareComm
      ((S.squareComm_χNat (𝟙 p.1) (𝟙 p.2)).comp
        (((S.squareComm_map₂ (A.act.mapId p).hom).comp
          (S.squareComm_mapId (A.actObj p.1 p.2))).whiskerLeft (S.χSq p.1 p.2)))
      ((((B.face_map₂ (𝟙 (𝟙 p.1)) (S.squareComm_mapId p.2)).comp
        (B.face_mapId p.1 (S.left p.2))).whiskerRight (S.χSq p.1 p.2)).comp
          ((SquareComm.leftUnitor_hom _).comp
            (SquareComm.inv (ρ_ _) (ρ_ _) (SquareComm.rightUnitor_hom _))))
      (F.χ.naturality_id p)
  naturality_comp {p _ r} f g :=
    S.eq_of_actSquareComm
      ((S.squareComm_χNat (f.1 ≫ g.1) (f.2 ≫ g.2)).comp
        (((S.squareComm_map₂ (A.act.mapComp f g).hom).comp
          (S.squareComm_mapComp _ _)).whiskerLeft (S.χSq p.1 p.2)))
      ((((B.face_map₂ (𝟙 (f.1 ≫ g.1)) (S.squareComm_mapComp f.2 g.2)).comp
        (B.face_mapComp f.1 g.1 _ _)).whiskerRight (S.χSq r.1 r.2)).comp <|
        (SquareComm.associator_hom _ _ _).comp <|
        ((S.squareComm_χNat g.1 g.2).whiskerLeft _).comp <|
        (SquareComm.associator_inv _ _ _).comp <|
        ((S.squareComm_χNat f.1 f.2).whiskerRight _).comp (SquareComm.associator_hom _ _ _))
      (F.χ.naturality_comp f g)

/-- The data of the split module 2-functor. -/
def splitData : ModuleTwoFunctorData A B where
  toPseudofunctor := S.splitFunctor
  χ := S.χ
  χ_isEquivalence p := by
    obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := S.isEquivalence_χApp p.1 p.2
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit i j, rfl⟩

/-- The associativity cell descends. -/
theorem exists_ω (a b : C) (m : M) :
    ∃ e : S.splitData.AssocCell a b m,
      SquareComm (pasteNat (S.χSq (MC.tensorObj a b) m) (S.sq (A.assocApp a b m)))
        (pasteNat (B.assocIdNat a b (S.left m))
          (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b m)) (S.χSq a (A.actObj b m))))
        (F.ω a b m).hom e.hom :=
  (B.actDescent (MC.tensorObj a b) (S.descent m)).exists_iso
    ((S.linear_χSq (MC.tensorObj a b) m).pasteNat (S.linear_sq _))
    ((B.linear_assocIdNat a b (S.descent m)).pasteNat
      ((B.linear_actNat (𝟙 a) (B.actDescent b (S.descent m)) (S.descent (A.actObj b m))
        (S.linear_χSq b m)).pasteNat (S.linear_χSq a (A.actObj b m))))
    (F.ω a b m) (monadAct_ω P a b m)

/-- The descended associativity cell. -/
def ω (a b : C) (m : M) : S.splitData.AssocCell a b m := (S.exists_ω a b m).choose

/-- The squares commute with the associativity cells. -/
theorem squareComm_ω (a b : C) (m : M) :
    SquareComm (pasteNat (S.χSq (MC.tensorObj a b) m) (S.sq (A.assocApp a b m)))
      (pasteNat (B.assocIdNat a b (S.left m))
        (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b m)) (S.χSq a (A.actObj b m))))
      (F.ω a b m).hom (S.ω a b m).hom :=
  (S.exists_ω a b m).choose_spec

/-- The unit cell descends. -/
theorem exists_γ (m : M) :
    ∃ e : S.splitData.UnitCell m,
      SquareComm (B.unitNat (S.left m))
        (pasteNat (S.χSq MC.tensorUnit.unit m) (S.sq (A.unitApp m))) (F.γ m).hom e.hom :=
  (B.actDescent MC.tensorUnit.unit (S.descent m)).exists_iso (B.linear_unitNat (S.descent m))
    ((S.linear_χSq MC.tensorUnit.unit m).pasteNat (S.linear_sq _)) (F.γ m) (monadAct_γ P m)

/-- The descended unit cell. -/
def γ (m : M) : S.splitData.UnitCell m := (S.exists_γ m).choose

/-- The squares commute with the unit cells. -/
theorem squareComm_γ (m : M) :
    SquareComm (B.unitNat (S.left m))
      (pasteNat (S.χSq MC.tensorUnit.unit m) (S.sq (A.unitApp m))) (F.γ m).hom (S.γ m).hom :=
  (S.exists_γ m).choose_spec

end HigherFusion.ModuleTwoFunctor.PointwiseSplitting
