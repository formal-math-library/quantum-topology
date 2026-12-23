/-
Acting with one object of the monoidal bicategory.
-/
import Canon.HigherFusion.FusionTwo.ModuleTwoCategory
import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Lift

/-!
# Acting with a fixed object

* `HigherFusion.Reduction.actLeft`: the pseudofunctor `m ↦ c ▷ m`.
* `HigherFusion.Reduction.chiLeft`: the commutation of a module 2-functor with it.
* `HigherFusion.Reduction.actLeft_actNat`: images of squares against the squares of the action.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

/-- Equal composites of two 2-morphisms have equal images before a third one. -/
theorem map₂_comp_congr {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D]
    (P : B ⥤ᵖ D) {a b : B} {f g g' h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} {η' : f ⟶ g'}
    {θ' : g' ⟶ h} {k : P.obj a ⟶ P.obj b} (e : P.map h ⟶ k) (eq : η ≫ θ = η' ≫ θ') :
    P.map₂ η ≫ P.map₂ θ ≫ e = P.map₂ η' ≫ P.map₂ θ' ≫ e := by
  rw [← P.map₂_comp_assoc, eq, P.map₂_comp_assoc]

/-- The naturality at a composite, moved along an isomorphic composite. -/
theorem naturality_comp_transport {B : Type u} [Bicategory.{w, v} B] (F : B ⥤ᵖ B) {a b o : B}
    {χa : o ⟶ F.obj a} {d : B} {χb : d ⟶ F.obj b} {x y : a ⟶ b} {G G' G'' : o ⟶ d}
    {K : F.obj a ⟶ F.obj b} {N : G ≫ χb ⟶ χa ≫ F.map x} {N' : G' ≫ χb ⟶ χa ≫ F.map y}
    {σ : x ⟶ y} {σF : G ⟶ G'} {z : a ⟶ b} {m : y ⟶ z} {k : F.map z ⟶ K} {R : G' ⟶ G''}
    {R' : G ⟶ G''} {rest : G'' ≫ χb ⟶ χa ≫ K}
    (h' : σF ▷ χb ≫ N' = N ≫ χa ◁ F.map₂ σ)
    (h : N' ≫ χa ◁ (F.map₂ m ≫ k) = R ▷ χb ≫ rest) (hR : σF ≫ R = R') :
    N ≫ χa ◁ (F.map₂ (σ ≫ m) ≫ k) = R' ▷ χb ≫ rest := by
  rw [← hR, F.map₂_comp, Category.assoc, Bicategory.whiskerLeft_comp, ← reassoc_of% h', h,
    comp_whiskerRight, Category.assoc]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] (A : ModuleTwoCategory MC M) (c : C)

/-- Acting with a fixed object. -/
def actLeft : M ⥤ᵖ M := (Bicategory.Prod.sectR c M).toPseudofunctor.comp A.act

/-- The comparison of acting with a fixed object is merging. -/
theorem actLeft_mapComp_inv {X Y Z : M} (x : X ⟶ Y) (y : Y ⟶ Z) :
    ((actLeft A c).mapComp x y).inv = (A.mergeRight c x y).hom := by
  simp [actLeft, ActionData.mergeRight, ActionData.actComp, ActionData.actHomIso,
    unitors_equal]
  rfl

/-- The image of a 2-morphism under acting with a fixed object. -/
theorem actLeft_map₂ {X Y : M} {x x' : X ⟶ Y} (σ : x ⟶ x') :
    (actLeft A c).map₂ σ = A.act.map₂ (f := 𝟙 c ×ₘ x) (g := 𝟙 c ×ₘ x') (𝟙 (𝟙 c) ×ₘ σ) :=
  rfl

/-- The comparison at two composable 1-morphisms. -/
theorem actLeft_mapComp_hom {X Y Z : M} (x : X ⟶ Y) (y : Y ⟶ Z) :
    ((actLeft A c).mapComp x y).hom = (A.mergeRight c x y).inv :=
  congrArg Iso.inv (Iso.ext (actLeft_mapComp_inv A c x y) :
    ((actLeft A c).mapComp x y).symm = A.mergeRight c x y)

/-- The comparison at an identity. -/
theorem actLeft_mapId_hom (X : M) :
    ((actLeft A c).mapId X).hom = (A.act.mapId (c, X)).hom :=
  (congrArg (· ≫ _) (A.act.map₂_id ((Bicategory.Prod.sectR c M).map (𝟙 X)))).trans
    (Category.id_comp _)

/-- The square of the action on an identity and a square, as an image. -/
theorem actLeft_actNat {X Y Z W : M} {a : X ⟶ Y} {b : Y ⟶ W} {a' : X ⟶ Z} {b' : Z ⟶ W}
    (n : a ≫ b ≅ a' ≫ b') :
    ((actLeft A c).mapComp a b).inv ≫ (actLeft A c).map₂ n.hom ≫
        ((actLeft A c).mapComp a' b').hom =
      (A.actNat (idNat (𝟙 c)) n).hom := by
  have h₁ : (idNat (𝟙 c)).hom = (λ_ (𝟙 c)).hom ≫ (λ_ (𝟙 c)).inv := by
    simp [idNat, unitors_equal]
  rw [actLeft_mapComp_inv, actLeft_mapComp_hom]
  change ((A.actComp _ _ a b).hom ≫ A.act.map₂ (f := (𝟙 c ≫ 𝟙 c) ×ₘ (a ≫ b))
      (g := 𝟙 c ×ₘ (a ≫ b)) ((λ_ (𝟙 c)).hom ×ₘ 𝟙 (a ≫ b))) ≫
      A.act.map₂ (f := 𝟙 c ×ₘ (a ≫ b)) (g := 𝟙 c ×ₘ (a' ≫ b')) (𝟙 (𝟙 c) ×ₘ n.hom) ≫
      A.act.map₂ (f := 𝟙 c ×ₘ (a' ≫ b')) (g := (𝟙 c ≫ 𝟙 c) ×ₘ (a' ≫ b'))
        ((λ_ (𝟙 c)).inv ×ₘ 𝟙 (a' ≫ b')) ≫ (A.actComp _ _ a' b').inv =
    (A.actComp _ _ a b).hom ≫ A.act.map₂ (f := (𝟙 c ≫ 𝟙 c) ×ₘ (a ≫ b))
      (g := (𝟙 c ≫ 𝟙 c) ×ₘ (a' ≫ b')) ((idNat (𝟙 c)).hom ×ₘ n.hom) ≫
      (A.actComp _ _ a' b').inv
  rw [Category.assoc, ← A.act.map₂_comp_assoc, ← A.act.map₂_comp_assoc]
  congr 3
  exact Prod.ext (by simp [h₁]) (by simp)

variable {A}

/-- A module 2-functor commutes with acting with a fixed object. -/
def chiLeft (F : ModuleTwoFunctor A A) :
    F.toPseudofunctor.comp (actLeft A c) ⟶ (actLeft A c).comp F.toPseudofunctor where
  app X := F.χApp c X
  naturality x := F.χNat (𝟙 c) x
  naturality_naturality {_ _ f g} η :=
    F.χ.naturality_naturality (f := 𝟙 c ×ₘ f) (g := 𝟙 c ×ₘ g) (𝟙 (𝟙 c) ×ₘ η)
  naturality_id X := by
    have h := F.χ.naturality_id (c, X)
    change (F.χNat (𝟙 c) (𝟙 X)).hom ≫
        F.χApp c X ◁ (F.map₂ ((actLeft A c).mapId X).hom ≫ (F.mapId _).hom) =
      ((actLeft A c).map₂ (F.mapId X).hom ≫ ((actLeft A c).mapId (F.obj X)).hom) ▷ F.χApp c X ≫
        (λ_ _).hom ≫ (ρ_ _).inv
    rw [actLeft_mapId_hom, actLeft_mapId_hom]
    exact h
  naturality_comp {X Y Z} x y := by
    let P : (c, X) ⟶ (c, Z) := (𝟙 c ≫ 𝟙 c) ×ₘ (x ≫ y)
    let Q : (c, X) ⟶ (c, Z) := 𝟙 c ×ₘ (x ≫ y)
    let σ : Q ⟶ P := (λ_ (𝟙 c)).inv ×ₘ 𝟙 (x ≫ y)
    let σF : (𝟙 c ×ₘ F.map (x ≫ y) : (c, F.obj X) ⟶ (c, F.obj Z)) ⟶
        ((𝟙 c ≫ 𝟙 c) ×ₘ F.map (x ≫ y)) :=
      (λ_ (𝟙 c)).inv ×ₘ F.map₂ (𝟙 (x ≫ y))
    have h : (F.χ.naturality P).hom ≫ F.χApp c X ◁
          (F.map₂ (A.act.mapComp (𝟙 c ×ₘ x : (c, X) ⟶ (c, Y)) (𝟙 c ×ₘ y)).hom ≫
          (F.mapComp (A.actHom (𝟙 c) x) (A.actHom (𝟙 c) y)).hom) =
        (A.act.map₂ (f := (𝟙 c ≫ 𝟙 c) ×ₘ F.map (x ≫ y))
            (g := (𝟙 c ≫ 𝟙 c) ×ₘ (F.map x ≫ F.map y))
            (𝟙 (𝟙 c ≫ 𝟙 c) ×ₘ (F.mapComp x y).hom) ≫
          (A.act.mapComp (𝟙 c ×ₘ F.map x) (𝟙 c ×ₘ F.map y)).hom) ▷ F.χApp c Z ≫
          (α_ _ _ _).hom ≫ A.actHom (𝟙 c) (F.map x) ◁ (F.χNat (𝟙 c) y).hom ≫ (α_ _ _ _).inv ≫
          (F.χNat (𝟙 c) x).hom ▷ F.map (A.actHom (𝟙 c) y) ≫ (α_ _ _ _).hom :=
      F.χ.naturality_comp (𝟙 c ×ₘ x : (c, X) ⟶ (c, Y)) (𝟙 c ×ₘ y)
    have h' : A.act.map₂ σF ▷ F.χApp c Z ≫ (F.χ.naturality P).hom =
        (F.χNat (𝟙 c) (x ≫ y)).hom ≫ F.χApp c X ◁ F.map₂ (A.act.map₂ σ) :=
      F.χ.naturality_naturality σ
    change (F.χNat (𝟙 c) (x ≫ y)).hom ≫ F.χApp c X ◁ (F.map₂ ((actLeft A c).mapComp x y).hom ≫
        (F.mapComp (A.actHom (𝟙 c) x) (A.actHom (𝟙 c) y)).hom) =
      ((actLeft A c).map₂ (F.mapComp x y).hom ≫
        ((actLeft A c).mapComp (F.map x) (F.map y)).hom) ▷ F.χApp c Z ≫
        (α_ _ _ _).hom ≫ A.actHom (𝟙 c) (F.map x) ◁ (F.χNat (𝟙 c) y).hom ≫ (α_ _ _ _).inv ≫
        (F.χNat (𝟙 c) x).hom ▷ F.map (A.actHom (𝟙 c) y) ≫ (α_ _ _ _).hom
    rw [show ((actLeft A c).mapComp x y).hom = A.act.map₂ σ ≫
        (A.act.mapComp (𝟙 c ×ₘ x : (c, X) ⟶ (c, Y)) (𝟙 c ×ₘ y)).hom from
      actLeft_mapComp_hom A c x y]
    refine naturality_comp_transport F.toPseudofunctor h' h ?_
    rw [actLeft_mapComp_hom, actLeft_map₂]
    exact map₂_comp_congr A.act _ (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((congrArg (· ≫ (F.mapComp x y).hom) (F.map₂_id (x ≫ y))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)))

end HigherFusion.Reduction
