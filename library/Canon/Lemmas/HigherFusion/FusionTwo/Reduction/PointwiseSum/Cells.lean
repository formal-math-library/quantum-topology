/-
The cells of a pointwise sum of module 2-functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.Transfer

/-!
# The cells of a pointwise sum

The pseudonaturality cells of `χ` and the cells `ω`, `γ` of the summands give those of the sum.

* `HigherFusion.ModuleTwoFunctor.PointwiseSum.sumData`: the data of a module 2-functor.
* `HigherFusion.ModuleTwoFunctor.PointwiseSum.ω`, `HigherFusion.ModuleTwoFunctor.PointwiseSum.γ`:
  the cells of the sum.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor.PointwiseSum

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {J : Type*}
  {F : J → ModuleTwoFunctor A B} (S : PointwiseSum F)

/-- Summed 2-morphisms under an action over the same ones are equal. -/
theorem eq_of_actSquareComm {c : C} {m : M} {d : N} {a' : J → N} {l' : ∀ j, a' j ⟶ d}
    {u u₂ : ∀ j, B.actObj c ((F j).obj m) ⟶ a' j} {v v₂ : B.actObj c (S.obj m) ⟶ d}
    {σ : ∀ j, B.actHom (𝟙 c) (S.left m j) ≫ v ≅ u j ≫ l' j}
    {σ₂ : ∀ j, B.actHom (𝟙 c) (S.left m j) ≫ v₂ ≅ u₂ j ≫ l' j}
    {s s' : ∀ j, u j ⟶ u₂ j} {t t' : v ⟶ v₂} (h : ∀ j, SquareComm (σ j) (σ₂ j) (s j) t)
    (h' : ∀ j, SquareComm (σ j) (σ₂ j) (s' j) t') (hs : ∀ j, s j = s' j) : t = t' :=
  (S.actCover c m).squareComm_unique h fun j => (hs j).symm ▸ h' j

/-- The naturality cell of `χ` of the sum exists. -/
theorem exists_χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    ∃ e : B.actHom f (S.map x) ≫ S.χApp c' m' ≅ S.χApp c m ≫ S.map (A.actHom f x),
      ∀ j, SquareComm (pasteNat (B.actNat (idNat f).symm (S.sq x j)) (S.χSq c' m' j))
        (pasteNat (S.χSq c m j) (S.sq (A.actHom f x) j)) ((F j).χNat f x).hom e.hom :=
  (S.actCover c m).exists_iso
    (fun j => pasteNat (B.actNat (idNat f).symm (S.sq x j)) (S.χSq c' m' j))
    (fun j => pasteNat (S.χSq c m j) (S.sq (A.actHom f x) j)) fun j => (F j).χNat f x

/-- The naturality cell of `χ` of the sum. -/
def χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    B.actHom f (S.map x) ≫ S.χApp c' m' ≅ S.χApp c m ≫ S.map (A.actHom f x) :=
  (S.exists_χNat f x).choose

/-- The squares commute with the naturality cells of `χ`. -/
theorem squareComm_χNat {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') (j : J) :
    SquareComm (pasteNat (B.actNat (idNat f).symm (S.sq x j)) (S.χSq c' m' j))
      (pasteNat (S.χSq c m j) (S.sq (A.actHom f x) j)) ((F j).χNat f x).hom (S.χNat f x).hom :=
  (S.exists_χNat f x).choose_spec j

/-- The transformation `χ` of the sum. -/
def χ : ((Pseudofunctor.id C).prod S.sumFunctor).comp B.act ⟶ A.act.comp S.sumFunctor where
  app p := S.χApp p.1 p.2
  naturality f := S.χNat f.1 f.2
  naturality_naturality {p q f g} ζ :=
    S.eq_of_actSquareComm
      (fun j => ((B.face_map₂ ζ.1 (S.squareComm_map₂ ζ.2 j)).whiskerRight (S.χSq q.1 q.2 j)).comp
        (S.squareComm_χNat g.1 g.2 j))
      (fun j => (S.squareComm_χNat f.1 f.2 j).comp
        ((S.squareComm_map₂ (A.act.map₂ ζ) j).whiskerLeft (S.χSq p.1 p.2 j)))
      fun j => (F j).χ.naturality_naturality ζ
  naturality_id p :=
    S.eq_of_actSquareComm
      (fun j => (S.squareComm_χNat (𝟙 p.1) (𝟙 p.2) j).comp
        (((S.squareComm_map₂ (A.act.mapId p).hom j).comp
          (S.squareComm_mapId (A.actObj p.1 p.2) j)).whiskerLeft (S.χSq p.1 p.2 j)))
      (fun j => (((B.face_map₂ (𝟙 (𝟙 p.1)) (S.squareComm_mapId p.2 j)).comp
        (B.face_mapId p.1 (S.left p.2 j))).whiskerRight (S.χSq p.1 p.2 j)).comp
          ((SquareComm.leftUnitor_hom _).comp
            (SquareComm.inv (ρ_ _) (ρ_ _) (SquareComm.rightUnitor_hom _))))
      fun j => (F j).χ.naturality_id p
  naturality_comp {p _ r} f g :=
    S.eq_of_actSquareComm
      (fun j => (S.squareComm_χNat (f.1 ≫ g.1) (f.2 ≫ g.2) j).comp
        (((S.squareComm_map₂ (A.act.mapComp f g).hom j).comp
          (S.squareComm_mapComp _ _ j)).whiskerLeft (S.χSq p.1 p.2 j)))
      (fun j => (((B.face_map₂ (𝟙 (f.1 ≫ g.1)) (S.squareComm_mapComp f.2 g.2 j)).comp
        (B.face_mapComp f.1 g.1 _ _)).whiskerRight (S.χSq r.1 r.2 j)).comp <|
        (SquareComm.associator_hom _ _ _).comp <|
        ((S.squareComm_χNat g.1 g.2 j).whiskerLeft _).comp <|
        (SquareComm.associator_inv _ _ _).comp <|
        ((S.squareComm_χNat f.1 f.2 j).whiskerRight _).comp (SquareComm.associator_hom _ _ _))
      fun j => (F j).χ.naturality_comp f g

/-- The data of the sum. -/
def sumData : ModuleTwoFunctorData A B where
  toPseudofunctor := S.sumFunctor
  χ := S.χ
  χ_isEquivalence p := by
    obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := S.isEquivalence_χApp p.1 p.2
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit i j, rfl⟩

/-- The associativity cell of the sum exists. -/
theorem exists_ω (a b : C) (m : M) :
    ∃ e : S.sumData.AssocCell a b m,
      ∀ j, SquareComm (pasteNat (S.χSq (MC.tensorObj a b) m j) (S.sq (A.assocApp a b m) j))
        (pasteNat (B.assocIdNat a b (S.left m j))
          (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b m j)) (S.χSq a (A.actObj b m) j)))
        ((F j).ω a b m).hom e.hom :=
  (S.actCover (MC.tensorObj a b) m).exists_iso
    (fun j => pasteNat (S.χSq (MC.tensorObj a b) m j) (S.sq (A.assocApp a b m) j))
    (fun j => pasteNat (B.assocIdNat a b (S.left m j))
      (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b m j)) (S.χSq a (A.actObj b m) j)))
    fun j => (F j).ω a b m

/-- The associativity cell of the sum. -/
def ω (a b : C) (m : M) : S.sumData.AssocCell a b m := (S.exists_ω a b m).choose

/-- The squares commute with the associativity cells. -/
theorem squareComm_ω (a b : C) (m : M) (j : J) :
    SquareComm (pasteNat (S.χSq (MC.tensorObj a b) m j) (S.sq (A.assocApp a b m) j))
      (pasteNat (B.assocIdNat a b (S.left m j))
        (pasteNat (B.actNat (idNat (𝟙 a)).symm (S.χSq b m j)) (S.χSq a (A.actObj b m) j)))
      ((F j).ω a b m).hom (S.ω a b m).hom :=
  (S.exists_ω a b m).choose_spec j

/-- The unit cell of the sum exists. -/
theorem exists_γ (m : M) :
    ∃ e : S.sumData.UnitCell m,
      ∀ j, SquareComm (B.unitNat (S.left m j))
        (pasteNat (S.χSq MC.tensorUnit.unit m j) (S.sq (A.unitApp m) j))
        ((F j).γ m).hom e.hom :=
  (S.actCover MC.tensorUnit.unit m).exists_iso (fun j => B.unitNat (S.left m j))
    (fun j => pasteNat (S.χSq MC.tensorUnit.unit m j) (S.sq (A.unitApp m) j)) fun j => (F j).γ m

/-- The unit cell of the sum. -/
def γ (m : M) : S.sumData.UnitCell m := (S.exists_γ m).choose

/-- The squares commute with the unit cells. -/
theorem squareComm_γ (m : M) (j : J) :
    SquareComm (B.unitNat (S.left m j))
      (pasteNat (S.χSq MC.tensorUnit.unit m j) (S.sq (A.unitApp m) j)) ((F j).γ m).hom
      (S.γ m).hom :=
  (S.exists_γ m).choose_spec j

end HigherFusion.ModuleTwoFunctor.PointwiseSum
