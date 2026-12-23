/-
The cells of an action between squares under identities.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.MonadSquares

/-!
# The cells of an action between squares under identities

Every cell of an action commutes with the squares obtained from a square `n` in the acted
bicategory and identity squares in the acting one.

* `HigherFusion.ActionData.face_map₂`, `HigherFusion.ActionData.face_mapId`,
  `HigherFusion.ActionData.face_mapComp`: the cells of the pseudofunctor.
* `HigherFusion.ActionData.face_assocNat`, `HigherFusion.ActionData.face_unitNat`: the squares of
  the associativity and of the unit.
* `HigherFusion.ModuleTwoCategory.face_pentagonator`, `HigherFusion.ModuleTwoCategory.face_mu`:
  the pentagon and middle triangle cells.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b a' b' : B}

/-- Commuting 2-morphisms between ends are read on legs changed compatibly. -/
theorem SquareComm.of_legs {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n₁ : u ≫ x' ≅ x ≫ v} {m₁ : u₂ ≫ x' ≅ x ≫ v₂} {n₂ : u ≫ y' ≅ y ≫ v}
    {m₂ : u₂ ≫ y' ≅ y ≫ v₂} {σ : x ⟶ y} {σ' : x' ⟶ y'} {s : u ⟶ u₂} (t : v ≅ v₂)
    (h₁ : LegsComm n₁ m₁ s t.hom) (h₂ : LegsComm n₂ m₂ s t.hom) (h : SquareComm m₁ m₂ σ σ') :
    SquareComm n₁ n₂ σ σ' := by
  unfold LegsComm SquareComm at *
  rw [← cancel_mono (y ◁ t.hom), Category.assoc, ← h₂, whisker_exchange_assoc, h,
    ← Category.assoc, h₁, Category.assoc, Category.assoc, whisker_exchange σ t.hom]

/-- Identity squares paste to an identity square. -/
theorem pasteNat_idNat_symm {c : B} (f : a ⟶ b) (g : b ⟶ c) :
    pasteNat (idNat f).symm (idNat g).symm = (idNat (f ≫ g)).symm := by
  ext
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- A 2-morphism commutes with the inverse identity squares. -/
theorem squareComm_idNat_symm {f g : a ⟶ b} (α : f ⟶ g) :
    SquareComm (idNat f).symm (idNat g).symm α α := by
  simp only [SquareComm, idNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] (A : ActionData MC N) {a c a' c' : N}

/-- Images of 2-morphisms. -/
theorem face_map₂ {x y : C} {f g : x ⟶ y} (α : f ⟶ g) {l : a ⟶ c} {l' : a' ⟶ c'}
    {u u₂ : a ⟶ a'} {v v₂ : c ⟶ c'} {n : l ≫ v ≅ u ≫ l'} {n₂ : l ≫ v₂ ≅ u₂ ≫ l'}
    {s : u ⟶ u₂} {t : v ⟶ v₂} (h : SquareComm n n₂ s t) :
    SquareComm (A.actNat (idNat f).symm n) (A.actNat (idNat g).symm n₂)
      (A.act.map₂ (f := f ×ₘ u) (g := g ×ₘ u₂) (α ×ₘ s))
      (A.act.map₂ (f := f ×ₘ v) (g := g ×ₘ v₂) (α ×ₘ t)) := by
  let Q : (𝟙 x ×ₘ l : (x, a) ⟶ (x, c)) ≫ (f ×ₘ v) ≅ (f ×ₘ u) ≫ (𝟙 y ×ₘ l') :=
    Iso.prod (idNat f).symm n
  let Q₂ : (𝟙 x ×ₘ l : (x, a) ⟶ (x, c)) ≫ (g ×ₘ v₂) ≅ (g ×ₘ u₂) ≫ (𝟙 y ×ₘ l') :=
    Iso.prod (idNat g).symm n₂
  have hQ : SquareComm Q Q₂ (α ×ₘ s) (α ×ₘ t) := Prod.ext (squareComm_idNat_symm α) h
  exact SquareComm.map A.act hQ

/-- The unit constraint. -/
theorem face_mapId (x : C) (l : a ⟶ c) :
    SquareComm (A.actNat (idNat (𝟙 x)).symm (idNat l)) (idNat (A.actHom (𝟙 x) l))
      (A.act.mapId (x, a)).hom (A.act.mapId (x, c)).hom := by
  have h := SquareComm.mapId_hom A.act (𝟙 x ×ₘ l : (x, a) ⟶ (x, c))
  have e : (idNat (𝟙 x)).symm = idNat (𝟙 x) := by rw [idNat_id_eq_refl]; rfl
  rw [e]
  exact h

/-- The composition constraint. -/
theorem face_mapComp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) {a'' c'' : N} {l : a ⟶ c}
    {l' : a' ⟶ c'} {l'' : a'' ⟶ c''} {u : a ⟶ a'} {v : c ⟶ c'} {u' : a' ⟶ a''} {v' : c' ⟶ c''}
    (n : l ≫ v ≅ u ≫ l') (n' : l' ≫ v' ≅ u' ≫ l'') :
    SquareComm (A.actNat (idNat (f ≫ g)).symm (pasteNat n n'))
      (pasteNat (A.actNat (idNat f).symm n) (A.actNat (idNat g).symm n'))
      (A.act.mapComp (f ×ₘ u : (x, a) ⟶ (y, a')) (g ×ₘ u')).hom
      (A.act.mapComp (f ×ₘ v : (x, c) ⟶ (y, c')) (g ×ₘ v')).hom := by
  let Q : (𝟙 x ×ₘ l : (x, a) ⟶ (x, c)) ≫ (f ×ₘ v) ≅ (f ×ₘ u) ≫ (𝟙 y ×ₘ l') :=
    Iso.prod (idNat f).symm n
  let Q' : (𝟙 y ×ₘ l' : (y, a') ⟶ (y, c')) ≫ (g ×ₘ v') ≅ (g ×ₘ u') ≫ (𝟙 z ×ₘ l'') :=
    Iso.prod (idNat g).symm n'
  have h := SquareComm.mapComp_hom A.act Q Q'
  rw [← pasteNat_idNat_symm]
  exact h

/-- The squares of two identity squares under the tensor. -/
theorem legsComm_tensor_idNat {x y x' y' : C} (f : x ⟶ x') (g : y ⟶ y') :
    LegsComm (idNat (MC.tensorHom f g)).symm
      (MC.tensor.mapSquare (Iso.prod (idNat f).symm (idNat g).symm :
        (𝟙 x ×ₘ 𝟙 y : (x, y) ⟶ (x, y)) ≫ (f ×ₘ g) ≅ (f ×ₘ g) ≫ (𝟙 x' ×ₘ 𝟙 y')))
      (MC.tensorIdIso x y).inv (MC.tensorIdIso x' y').inv := by
  have h := LegsComm.of_squareComm (SquareComm.inv _ _
    (SquareComm.mapId_hom MC.tensor (f ×ₘ g : (x, y) ⟶ (x', y'))))
  rw [← Pseudofunctor.mapSquare_symm] at h
  exact h

/-- The square of the associativity at two identities against that at the identity of the
tensor. -/
theorem legsComm_assocIdNat (i j : C) {z z' : N} (q : z ⟶ z') :
    LegsComm (A.assocIdNat i j q) (A.assocNat (𝟙 i) (𝟙 j) q)
      (A.actHomIso (MC.tensorIdIso i j).symm (Iso.refl q)).hom (𝟙 _) := by
  simp [LegsComm, assocIdNat]

/-- The square of the associativity at two 1-morphisms receiving identities. -/
theorem legsComm_assocNat (i j : C) {f : i ⟶ i} {g : j ⟶ j} (α : 𝟙 i ⟶ f) (β : 𝟙 j ⟶ g)
    {z z' : N} (q : z ⟶ z') :
    LegsComm (A.assocIdNat i j q) (A.assocNat f g q)
      (A.act.map₂ (f := 𝟙 (MC.tensorObj i j) ×ₘ q) (g := MC.tensorHom f g ×ₘ q)
        (((MC.tensorIdIso i j).inv ≫ MC.tensor.map₂ (α ×ₘ β)) ×ₘ 𝟙 q))
      (A.act.map₂ (f := 𝟙 i ×ₘ A.actHom (𝟙 j) q) (g := f ×ₘ A.actHom g q)
        (α ×ₘ A.act.map₂ (f := 𝟙 j ×ₘ q) (g := g ×ₘ q) (β ×ₘ 𝟙 q))) := by
  have h : LegsComm (A.assocNat (𝟙 i) (𝟙 j) q) (A.assocNat f g q)
      (A.act.map₂ (f := MC.tensorHom (𝟙 i) (𝟙 j) ×ₘ q) (g := MC.tensorHom f g ×ₘ q)
        (MC.tensor.map₂ (α ×ₘ β) ×ₘ 𝟙 q))
      (A.act.map₂ (f := 𝟙 i ×ₘ A.actHom (𝟙 j) q) (g := f ×ₘ A.actHom g q)
        (α ×ₘ A.act.map₂ (f := 𝟙 j ×ₘ q) (g := g ×ₘ q) (β ×ₘ 𝟙 q))) :=
    A.assoc.hom.naturality_naturality (f := (𝟙 i ×ₘ 𝟙 j) ×ₘ q) (g := (f ×ₘ g) ×ₘ q)
      ((α ×ₘ β) ×ₘ 𝟙 q)
  have h' := (A.legsComm_assocIdNat i j q).comp h
  rw [Category.id_comp] at h'
  simp only [actHomIso, PrelaxFunctor.map₂Iso_hom, ← A.act.map₂_comp] at h'
  convert h' using 3
  exact Prod.ext rfl (Category.id_comp _).symm

/-- The square of the associativity at a square under identities. -/
theorem face_assocNat {x y x' y' : C} (f : x ⟶ x') (g : y ⟶ y') {l : a ⟶ c} {l' : a' ⟶ c'}
    {u : a ⟶ a'} {v : c ⟶ c'} (n : l ≫ v ≅ u ≫ l') :
    SquareComm (pasteNat (A.actNat (idNat (MC.tensorHom f g)).symm n) (A.assocIdNat x' y' l'))
      (pasteNat (A.assocIdNat x y l) (A.actNat (idNat f).symm (A.actNat (idNat g).symm n)))
      (A.assocNat f g u).hom (A.assocNat f g v).hom := by
  let S : ((C × C) × N) ⥤ᵖ N := (MC.tensor.prod (Pseudofunctor.id N)).comp A.act
  let T : ((C × C) × N) ⥤ᵖ N :=
    (Prod.reassoc C C N).toPseudofunctor.comp (((Pseudofunctor.id C).prod A.act).comp A.act)
  let σ : ((𝟙 x ×ₘ 𝟙 y) ×ₘ l : ((x, y), a) ⟶ ((x, y), c)) ≫ ((f ×ₘ g) ×ₘ v) ≅
      ((f ×ₘ g) ×ₘ u) ≫ ((𝟙 x' ×ₘ 𝟙 y') ×ₘ l') :=
    Iso.prod (Iso.prod (idNat f).symm (idNat g).symm) n
  have h : SquareComm (pasteNat (S.mapSquare σ) (A.assocNat (𝟙 x') (𝟙 y') l'))
      (pasteNat (A.assocNat (𝟙 x) (𝟙 y) l) (T.mapSquare σ))
      (A.assocNat f g u).hom (A.assocNat f g v).hom :=
    SquareComm.transpose (A.assocNat (𝟙 x) (𝟙 y) l).symm (A.assocNat f g v).symm
      (A.assocNat f g u).symm (A.assocNat (𝟙 x') (𝟙 y') l').symm (S.mapSquare σ) (T.mapSquare σ)
      (A.assoc.hom.naturality_cube σ)
  let T' : (x, y) ⟶ (x, y) := 𝟙 x ×ₘ 𝟙 y
  have e₁ : S.mapSquare σ = A.act.mapSquare (Iso.prod (MC.tensor.mapSquare
      (Iso.prod (idNat f).symm (idNat g).symm :
        T' ≫ (f ×ₘ g) ≅ (f ×ₘ g) ≫ (𝟙 x' ×ₘ 𝟙 y'))) n :
      (MC.tensorHom (𝟙 x) (𝟙 y) ×ₘ l : (MC.tensorObj x y, a) ⟶ (MC.tensorObj x y, c)) ≫
        (MC.tensorHom f g ×ₘ v) ≅ (MC.tensorHom f g ×ₘ u) ≫
          (MC.tensorHom (𝟙 x') (𝟙 y') ×ₘ l')) := by
    refine (Pseudofunctor.mapSquare_comp _ _ σ).trans (congrArg A.act.mapSquare ?_)
    refine Iso.ext (Prod.ext rfl ?_)
    change 𝟙 _ ≫ n.hom ≫ 𝟙 _ = n.hom
    simp
  have e₂ : T.mapSquare σ = A.actNat (idNat f).symm (A.actNat (idNat g).symm n) := by
    refine (Pseudofunctor.mapSquare_comp _ _ σ).trans ?_
    refine (Pseudofunctor.mapSquare_comp _ _ _).trans ?_
    refine Iso.ext ?_
    simp only [Pseudofunctor.mapSquare, actNat, actComp, actHomIso, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom]
    refine congrArg (fun t => _ ≫ A.act.map₂ t ≫ _) (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ (𝟙 _ ≫ (idNat f).symm.hom ≫ 𝟙 _) ≫ 𝟙 _ = (idNat f).symm.hom
      simp
    · change (A.act.mapComp (𝟙 y ×ₘ l) (g ×ₘ v)).inv ≫
          A.act.map₂ ((𝟙 _ ≫ (idNat g).symm.hom ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ n.hom ≫ 𝟙 _)) ≫
          (A.act.mapComp (g ×ₘ u) (𝟙 y' ×ₘ l')).hom = _
      simp
  rw [e₂] at h
  have hC := legsComm_tensor_idNat (MC := MC) f g
  have hN : LegsComm (A.actNat (idNat (MC.tensorHom f g)).symm n) (S.mapSquare σ)
      (A.actHomIso (MC.tensorIdIso x y).symm (Iso.refl l)).hom
      (A.actHomIso (MC.tensorIdIso x' y').symm (Iso.refl l')).hom := by
    rw [e₁]
    exact A.act.mapSquare_legsComm
      (n := (Iso.prod (idNat (MC.tensorHom f g)).symm n :
        (𝟙 (MC.tensorObj x y) ×ₘ l : (MC.tensorObj x y, a) ⟶ (MC.tensorObj x y, c)) ≫
          (MC.tensorHom f g ×ₘ v) ≅ (MC.tensorHom f g ×ₘ u) ≫ (𝟙 (MC.tensorObj x' y') ×ₘ l')))
      (s := ((MC.tensorIdIso x y).inv ×ₘ 𝟙 l)) (t := ((MC.tensorIdIso x' y').inv ×ₘ 𝟙 l'))
      (Prod.ext hC (LegsComm.refl n))
  refine SquareComm.of_legs (s := (A.actHomIso (MC.tensorIdIso x y).symm (Iso.refl l)).hom)
    (Iso.refl _) ?_ ?_ h
  · exact sqPaste2_legs hN (A.legsComm_assocIdNat x' y' l')
  · exact sqPaste2_legs (A.legsComm_assocIdNat x y l) (LegsComm.refl _)

/-- The square of the unit at a square under identities. -/
theorem face_unitNat {l : a ⟶ c} {l' : a' ⟶ c'} {u : a ⟶ a'} {v : c ⟶ c'}
    (n : l ≫ v ≅ u ≫ l') :
    SquareComm (pasteNat (A.actNat (idNat (𝟙 MC.tensorUnit.unit)).symm n) (A.unitNat l'))
      (pasteNat (A.unitNat l) n) (A.unitNat u).hom (A.unitNat v).hom := by
  let S := (Prod.sectR MC.tensorUnit.unit N).toPseudofunctor.comp A.act
  have h : SquareComm (pasteNat (S.mapSquare n) (A.unitNat l'))
      (pasteNat (A.unitNat l) ((Pseudofunctor.id N).mapSquare n))
      (A.unitNat u).hom (A.unitNat v).hom :=
    SquareComm.transpose _ _ _ _ _ _ (A.unit.hom.naturality_cube n)
  have e₁ : S.mapSquare n = A.actNat (idNat (𝟙 MC.tensorUnit.unit)).symm n := by
    refine (Pseudofunctor.mapSquare_comp _ _ n).trans (congrArg A.act.mapSquare ?_)
    refine Iso.ext (Prod.ext ?_ ?_)
    · change (ρ_ (𝟙 MC.tensorUnit.unit)).hom ≫ 𝟙 (𝟙 MC.tensorUnit.unit) ≫
          (ρ_ (𝟙 MC.tensorUnit.unit)).inv = (idNat (𝟙 MC.tensorUnit.unit)).symm.hom
      simp [idNat, unitors_equal]
    · change 𝟙 _ ≫ n.hom ≫ 𝟙 _ = n.hom
      simp
  have e₂ : (Pseudofunctor.id N).mapSquare n = n := by
    ext
    change 𝟙 _ ≫ n.hom ≫ 𝟙 _ = n.hom
    simp
  rw [e₁, e₂] at h
  exact h

end HigherFusion.ActionData

namespace HigherFusion.ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] (A : ModuleTwoCategory MC N) {a c : N}

/-- The pentagon cell. -/
theorem face_pentagonator (x y z : C) (l : a ⟶ c) :
    SquareComm
      (pasteNat (A.actNat (idNat (MC.assocApp x y z)).symm (idNat l))
        (pasteNat (A.assocIdNat x (MC.tensorObj y z) l)
          (A.actNat (idNat (𝟙 x)).symm (A.assocIdNat y z l))))
      (pasteNat (A.assocIdNat (MC.tensorObj x y) z l) (A.assocIdNat x y (A.actHom (𝟙 z) l)))
      (A.pentagonator x y z a).hom (A.pentagonator x y z c).hom := by
  let e := (MC.tensorIdIso x y).inv
  let e' := (MC.tensorIdIso y z).inv
  have h : SquareComm (A.pentagonSourceNat (𝟙 x) (𝟙 y) (𝟙 z) l)
      (A.pentagonTargetNat (𝟙 x) (𝟙 y) (𝟙 z) l)
      (A.pentagonator x y z a).hom (A.pentagonator x y z c).hom :=
    A.pentagonator_naturality (𝟙 x) (𝟙 y) (𝟙 z) l
  have hC : LegsComm (idNat (MC.assocApp x y z)).symm (MC.assocNat (𝟙 x) (𝟙 y) (𝟙 z))
      ((MC.tensorIdIso (MC.tensorObj x y) z).inv ≫ MC.tensor.map₂ (e ×ₘ 𝟙 (𝟙 z)))
      ((MC.tensorIdIso x (MC.tensorObj y z)).inv ≫ MC.tensor.map₂ (𝟙 (𝟙 x) ×ₘ e')) := by
    have h₀ := LegsComm.of_squareComm (SquareComm.inv _ _
      (MC.associator.hom.naturality_symm_mapId ((x, y), z)))
    have hL : ((tensorLeftAssoc MC.tensor).mapId ((x, y), z)).inv =
        (MC.tensorIdIso (MC.tensorObj x y) z).inv ≫ MC.tensor.map₂ (e ×ₘ 𝟙 (𝟙 z)) := by
      simp [e]
      rfl
    have hR : ((tensorRightAssoc MC.tensor).mapId ((x, y), z)).inv =
        (MC.tensorIdIso x (MC.tensorObj y z)).inv ≫ MC.tensor.map₂ (𝟙 (𝟙 x) ×ₘ e') := by
      change ((MC.tensorIdIso x (MC.tensorObj y z)).inv ≫
          MC.tensor.map₂ (𝟙 (𝟙 x) ×ₘ (MC.tensorIdIso y z).inv)) ≫
        MC.tensor.map₂ (𝟙 _ ×ₘ MC.tensor.map₂ (𝟙 _)) = _
      rw [MC.tensor.map₂_id]
      exact (congrArg (_ ≫ ·) (MC.tensor.map₂_id
        (𝟙 x ×ₘ MC.tensorHom (𝟙 y) (𝟙 z) :
          (x, MC.tensorObj y z) ⟶ (x, MC.tensorObj y z)))).trans (Category.comp_id _)
    rw [← hL, ← hR]
    exact h₀
  have h₁ : LegsComm (A.actNat (idNat (MC.assocApp x y z)).symm (idNat l))
      (A.actNat (MC.assocNat (𝟙 x) (𝟙 y) (𝟙 z)) (idNat l))
      (A.act.map₂ (((MC.tensorIdIso (MC.tensorObj x y) z).inv ≫
        MC.tensor.map₂ (e ×ₘ 𝟙 (𝟙 z))) ×ₘ 𝟙 l))
      (A.act.map₂ (((MC.tensorIdIso x (MC.tensorObj y z)).inv ≫
        MC.tensor.map₂ (𝟙 (𝟙 x) ×ₘ e')) ×ₘ 𝟙 l)) :=
    A.act.mapSquare_legsComm
      (n := (Iso.prod (idNat (MC.assocApp x y z)).symm (idNat l) :
        (𝟙 (MC.tensorObj (MC.tensorObj x y) z) ×ₘ l :
            (MC.tensorObj (MC.tensorObj x y) z, a) ⟶ (MC.tensorObj (MC.tensorObj x y) z, c)) ≫
          (MC.assocApp x y z ×ₘ 𝟙 c) ≅ (MC.assocApp x y z ×ₘ 𝟙 a) ≫
          (𝟙 (MC.tensorObj x (MC.tensorObj y z)) ×ₘ l)))
      (m := (Iso.prod (MC.assocNat (𝟙 x) (𝟙 y) (𝟙 z)) (idNat l) :
        (MC.tensorHom (MC.tensorHom (𝟙 x) (𝟙 y)) (𝟙 z) ×ₘ l :
            (MC.tensorObj (MC.tensorObj x y) z, a) ⟶ (MC.tensorObj (MC.tensorObj x y) z, c)) ≫
          (MC.assocApp x y z ×ₘ 𝟙 c) ≅ (MC.assocApp x y z ×ₘ 𝟙 a) ≫
          (MC.tensorHom (𝟙 x) (MC.tensorHom (𝟙 y) (𝟙 z)) ×ₘ l)))
      (s := ((MC.tensorIdIso (MC.tensorObj x y) z).inv ≫
        MC.tensor.map₂ (e ×ₘ 𝟙 (𝟙 z))) ×ₘ 𝟙 l)
      (t := ((MC.tensorIdIso x (MC.tensorObj y z)).inv ≫
        MC.tensor.map₂ (𝟙 (𝟙 x) ×ₘ e')) ×ₘ 𝟙 l)
      (Prod.ext hC (LegsComm.refl (idNat l)))
  have h₂ := A.legsComm_assocNat x (MC.tensorObj y z) (𝟙 (𝟙 x)) e' l
  have h₃ : LegsComm (A.actNat (idNat (𝟙 x)).symm (A.assocIdNat y z l))
      (A.actNat (idNat (𝟙 x)) (A.assocNat (𝟙 y) (𝟙 z) l))
      (A.act.map₂ (f := 𝟙 x ×ₘ A.actHom (𝟙 (MC.tensorObj y z)) l)
        (g := 𝟙 x ×ₘ A.actHom (MC.tensorHom (𝟙 y) (𝟙 z)) l)
        (𝟙 (𝟙 x) ×ₘ (A.actHomIso (MC.tensorIdIso y z).symm (Iso.refl l)).hom))
      (A.act.map₂ (𝟙 (𝟙 x ×ₘ A.actHom (𝟙 y) (A.actHom (𝟙 z) l)))) := by
    rw [show (idNat (𝟙 x)).symm = idNat (𝟙 x) by rw [idNat_id_eq_refl]; rfl]
    exact A.act.mapSquare_legsComm
      (n := (Iso.prod (idNat (𝟙 x)) (A.assocIdNat y z l) :
        (𝟙 x ×ₘ A.actHom (𝟙 (MC.tensorObj y z)) l :
            (x, A.actObj (MC.tensorObj y z) a) ⟶ (x, A.actObj (MC.tensorObj y z) c)) ≫
          (𝟙 x ×ₘ A.assocApp y z c) ≅ (𝟙 x ×ₘ A.assocApp y z a) ≫
          (𝟙 x ×ₘ A.actHom (𝟙 y) (A.actHom (𝟙 z) l))))
      (m := (Iso.prod (idNat (𝟙 x)) (A.assocNat (𝟙 y) (𝟙 z) l) :
        (𝟙 x ×ₘ A.actHom (MC.tensorHom (𝟙 y) (𝟙 z)) l :
            (x, A.actObj (MC.tensorObj y z) a) ⟶ (x, A.actObj (MC.tensorObj y z) c)) ≫
          (𝟙 x ×ₘ A.assocApp y z c) ≅ (𝟙 x ×ₘ A.assocApp y z a) ≫
          (𝟙 x ×ₘ A.actHom (𝟙 y) (A.actHom (𝟙 z) l))))
      (s := 𝟙 (𝟙 x) ×ₘ (A.actHomIso (MC.tensorIdIso y z).symm (Iso.refl l)).hom)
      (t := 𝟙 (𝟙 x ×ₘ A.actHom (𝟙 y) (A.actHom (𝟙 z) l)))
      (Prod.ext (LegsComm.refl (idNat (𝟙 x))) (A.legsComm_assocIdNat y z l))
  rw [PrelaxFunctor.map₂_id] at h₃
  have h₄ := A.legsComm_assocNat (MC.tensorObj x y) z e (𝟙 (𝟙 z)) l
  have i₁ : A.act.map₂ (f := 𝟙 (MC.tensorObj x y) ×ₘ A.actHom (𝟙 z) l)
      (g := MC.tensorHom (𝟙 x) (𝟙 y) ×ₘ A.actHom (𝟙 z) l)
      (e ×ₘ A.act.map₂ (f := 𝟙 z ×ₘ l) (g := 𝟙 z ×ₘ l) (𝟙 (𝟙 z) ×ₘ 𝟙 l)) =
      (A.actHomIso (MC.tensorIdIso x y).symm (Iso.refl (A.actHom (𝟙 z) l))).hom :=
    congrArg A.act.map₂ (Prod.ext rfl (A.act.map₂_id _))
  rw [i₁] at h₄
  refine SquareComm.of_legs (s := A.act.map₂
      (f := 𝟙 (MC.tensorObj (MC.tensorObj x y) z) ×ₘ l)
      (g := MC.tensorHom (MC.tensorHom (𝟙 x) (𝟙 y)) (𝟙 z) ×ₘ l)
      (((MC.tensorIdIso (MC.tensorObj x y) z).inv ≫ MC.tensor.map₂ (e ×ₘ 𝟙 (𝟙 z))) ×ₘ 𝟙 l))
    (Iso.refl _) ?_ ?_ h
  · exact sqPaste2_legs h₁ (sqPaste2_legs h₂ h₃)
  · exact sqPaste2_legs h₄ (A.legsComm_assocIdNat x y _)

/-- The middle triangle cell. -/
theorem face_mu (x : C) (l : a ⟶ c) :
    SquareComm (A.actNat (idNat (MC.tensorUnit.rApp x)).symm (idNat l))
      (pasteNat (A.assocIdNat x MC.tensorUnit.unit l)
        (A.actNat (idNat (𝟙 x)).symm (A.unitNat l)))
      (A.mu x a).hom (A.mu x c).hom := by
  have h : SquareComm (A.actNat (MC.tensorUnit.rNat (𝟙 x)) (idNat l))
      (pasteNat (A.assocNat (𝟙 x) (𝟙 MC.tensorUnit.unit) l)
        (A.actNat (idNat (𝟙 x)) (A.unitNat l)))
      (A.mu x a).hom (A.mu x c).hom := A.mu_naturality (𝟙 x) l
  have hC : LegsComm (idNat (MC.tensorUnit.rApp x)).symm (MC.tensorUnit.rNat (𝟙 x))
      (MC.tensorIdIso x MC.tensorUnit.unit).inv (𝟙 (𝟙 x)) := by
    have h₀ := LegsComm.of_squareComm (SquareComm.inv _ _
      (MC.tensorUnit.rightUnitor.hom.naturality_symm_mapId x))
    have hL : (((Bicategory.Prod.sectL C MC.tensorUnit.unit).toPseudofunctor.comp
        MC.tensor).mapId x).inv = (MC.tensorIdIso x MC.tensorUnit.unit).inv := by
      change _ ≫ MC.tensor.map₂ (𝟙 _) = _
      exact (congrArg (_ ≫ ·) (MC.tensor.map₂_id _)).trans (Category.comp_id _)
    rw [← hL]
    exact h₀
  have h₁ : LegsComm (A.actNat (idNat (MC.tensorUnit.rApp x)).symm (idNat l))
      (A.actNat (MC.tensorUnit.rNat (𝟙 x)) (idNat l))
      (A.actHomIso (MC.tensorIdIso x MC.tensorUnit.unit).symm (Iso.refl l)).hom
      (A.act.map₂ (𝟙 (𝟙 x ×ₘ l))) :=
    A.act.mapSquare_legsComm
      (n := (Iso.prod (idNat (MC.tensorUnit.rApp x)).symm (idNat l) :
        (𝟙 (MC.tensorObj x MC.tensorUnit.unit) ×ₘ l :
            (MC.tensorObj x MC.tensorUnit.unit, a) ⟶ (MC.tensorObj x MC.tensorUnit.unit, c)) ≫
          (MC.tensorUnit.rApp x ×ₘ 𝟙 c) ≅ (MC.tensorUnit.rApp x ×ₘ 𝟙 a) ≫ (𝟙 x ×ₘ l)))
      (m := (Iso.prod (MC.tensorUnit.rNat (𝟙 x)) (idNat l) :
        (MC.tensorHom (𝟙 x) (𝟙 MC.tensorUnit.unit) ×ₘ l :
            (MC.tensorObj x MC.tensorUnit.unit, a) ⟶ (MC.tensorObj x MC.tensorUnit.unit, c)) ≫
          (MC.tensorUnit.rApp x ×ₘ 𝟙 c) ≅ (MC.tensorUnit.rApp x ×ₘ 𝟙 a) ≫ (𝟙 x ×ₘ l)))
      (s := (MC.tensorIdIso x MC.tensorUnit.unit).inv ×ₘ 𝟙 l) (t := 𝟙 (𝟙 x ×ₘ l))
      (Prod.ext hC (LegsComm.refl (idNat l)))
  rw [PrelaxFunctor.map₂_id] at h₁
  rw [show (idNat (𝟙 x)).symm = idNat (𝟙 x) by rw [idNat_id_eq_refl]; rfl]
  refine SquareComm.of_legs
    (s := (A.actHomIso (MC.tensorIdIso x MC.tensorUnit.unit).symm (Iso.refl l)).hom)
    (Iso.refl _) h₁ ?_ h
  exact sqPaste2_legs (A.legsComm_assocIdNat x _ l) (LegsComm.refl _)

end HigherFusion.ModuleTwoCategory
