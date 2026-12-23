/-
Squares over the values of a pseudofunctor that commutes with actions.
-/
import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.Bicategory.OverTriangle
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Module.SquarePasting
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.RightTransformation

/-!
# Squares over the values of a module 2-functor

Let `F` be a pseudofunctor between module 2-categories that commutes with the actions by `χ`. The
squares of `χ` lie over the values of the action, and the action carries squares and triangles over
`F` to such squares.

* `FurtherProofs.EmergentFermions.overCell_χNat_mergeAct`,
  `FurtherProofs.EmergentFermions.overCell_χNat_actNat`: the squares of `χ` at composites and at
  squares.
* `FurtherProofs.EmergentFermions.actOver`, `FurtherProofs.EmergentFermions.actTriangle`: the
  action on squares and triangles over `F`.
* `FurtherProofs.EmergentFermions.idSquare`: the square of `χ` at an identity of the module.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open ModuleTwoFunctorData ActionData Pseudofunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]

section Merge

variable (A : ActionData MC M) {c c' c'' : C} {m m' m'' : M} {f f' : c ⟶ c'} {g g' : c' ⟶ c''}
  {h h' : c ⟶ c''} {x x' : m ⟶ m'} {y y' : m' ⟶ m''} {z z' : m ⟶ m''}

/-- Merging two 1-morphisms under the action and mapping. -/
def mergeAct (ζ : f ≫ g ⟶ h) (ξ : x ≫ y ⟶ z) : A.actHom f x ≫ A.actHom g y ⟶ A.actHom h z :=
  (A.act.mapComp (f ×ₘ x) (g ×ₘ y)).inv ≫
    A.act.map₂ (f := (f ≫ g) ×ₘ (x ≫ y)) (g := h ×ₘ z) (ζ ×ₘ ξ)

/-- Merging and mapping, followed by mapping. -/
theorem mergeAct_map₂ (ζ : f ≫ g ⟶ h) (ξ : x ≫ y ⟶ z) (ζ' : h ⟶ h') (ξ' : z ⟶ z') :
    mergeAct A ζ ξ ≫ A.act.map₂ (f := h ×ₘ z) (g := h' ×ₘ z') (ζ' ×ₘ ξ') =
      mergeAct A (ζ ≫ ζ') (ξ ≫ ξ') := by
  unfold mergeAct
  rw [Category.assoc, ← A.act.map₂_comp]
  rfl

/-- Mapping, followed by merging and mapping. -/
theorem map₂_mergeAct (φ : f ⟶ f') (ξ : x ⟶ x') (ψ : g ⟶ g') (η : y ⟶ y') (ζ : f' ≫ g' ⟶ h)
    (θ : x' ≫ y' ⟶ z) :
    (A.act.map₂ (f := f ×ₘ x) (g := f' ×ₘ x') (φ ×ₘ ξ) ▷ A.actHom g y ≫ A.actHom f' x' ◁
        A.act.map₂ (f := g ×ₘ y) (g := g' ×ₘ y') (ψ ×ₘ η)) ≫ mergeAct A ζ θ =
      mergeAct A ((φ ▷ g ≫ f' ◁ ψ) ≫ ζ) ((ξ ▷ y ≫ x' ◁ η) ≫ θ) := by
  let X : (f ×ₘ x : (c, m) ⟶ (c', m')) ⟶ f' ×ₘ x' := φ ×ₘ ξ
  let Y : (g ×ₘ y : (c', m') ⟶ (c'', m'')) ⟶ g' ×ₘ y' := ψ ×ₘ η
  have nat : (A.act.map₂ X ▷ A.act.map (g ×ₘ y) ≫ A.act.map (f' ×ₘ x') ◁ A.act.map₂ Y) ≫
      (A.act.mapComp (f' ×ₘ x') (g' ×ₘ y')).inv =
      (A.act.mapComp (f ×ₘ x) (g ×ₘ y)).inv ≫
        A.act.map₂ (X ▷ (g ×ₘ y) ≫ (f' ×ₘ x') ◁ Y) := by
    rw [A.act.map₂_comp, A.act.map₂_whisker_right, A.act.map₂_whisker_left]
    simp
  unfold mergeAct
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) nat).trans ?_)
  rw [Category.assoc, ← A.act.map₂_comp]
  rfl

/-- The associativity squares are natural in 2-morphisms of the module. -/
theorem assocNat_natural {a b a' b' : C} {n n' : M} (f : a ⟶ a') (g : b ⟶ b') {x x' : n ⟶ n'}
    (t : x ⟶ x') :
    A.act.map₂ (f := MC.tensorHom f g ×ₘ x) (g := MC.tensorHom f g ×ₘ x')
        (𝟙 (MC.tensorHom f g) ×ₘ t) ▷ A.assocApp a' b' n' ≫ (A.assocNat f g x').hom =
      (A.assocNat f g x).hom ≫ A.assocApp a b n ◁ A.act.map₂ (f := f ×ₘ A.actHom g x)
        (g := f ×ₘ A.actHom g x') (𝟙 f ×ₘ A.act.map₂ (f := g ×ₘ x) (g := g ×ₘ x') (𝟙 g ×ₘ t)) := by
  have h : A.act.map₂ (f := MC.tensorHom f g ×ₘ x) (g := MC.tensorHom f g ×ₘ x')
      (MC.tensor.map₂ (𝟙 (f ×ₘ g : (a, b) ⟶ (a', b'))) ×ₘ t) ▷ A.assocApp a' b' n' ≫
      (A.assocNat f g x').hom = (A.assocNat f g x).hom ≫
        A.assocApp a b n ◁ A.act.map₂ (f := f ×ₘ A.actHom g x) (g := f ×ₘ A.actHom g x')
          (𝟙 f ×ₘ A.act.map₂ (f := g ×ₘ x) (g := g ×ₘ x') (𝟙 g ×ₘ t)) :=
    A.assoc.hom.naturality_naturality (f := (f ×ₘ g) ×ₘ x) (g := (f ×ₘ g) ×ₘ x')
      (𝟙 (f ×ₘ g) ×ₘ t)
  rwa [PrelaxFunctor.map₂_id] at h

end Merge

variable {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctorData A B)

/-- The squares of `χ` paste, over merging and mapping. -/
theorem overCell_χNat_mergeAct {c c' c'' : C} {m m' m'' : M} {f : c ⟶ c'} {g : c' ⟶ c''}
    {h : c ⟶ c''} {x : m ⟶ m'} {y : m' ⟶ m''} {z : m ⟶ m''} (ζ : f ≫ g ⟶ h) (ξ : x ≫ y ⟶ z) :
    F.OverCell (F.compOver (F.χNat f x) (F.χNat g y)) (F.χNat h z)
      (mergeAct B.toActionData ζ ((F.mapComp x y).inv ≫ F.map₂ ξ))
      (mergeAct A.toActionData ζ ξ) := by
  have h := (OverCell.inv (overCell_naturality_comp (F := F.toPseudofunctor) (Q := A.act) F.χ
    (f ×ₘ x : (c, m) ⟶ (c', m')) (g ×ₘ y))).comp (overCell_naturality_map₂ (K := F.toPseudofunctor)
      (T := A.act) F.χ (f := (f ≫ g) ×ₘ (x ≫ y)) (g := h ×ₘ z) (ζ ×ₘ ξ))
  refine h.of_eq ?_ rfl
  change ((B.act.mapComp _ _).inv ≫ B.act.map₂ _) ≫ B.act.map₂ _ = (B.act.mapComp _ _).inv ≫ _
  rw [Category.assoc, ← B.act.map₂_comp]
  exact congrArg (fun t => _ ≫ B.act.map₂ t) (Prod.ext (Category.id_comp _) rfl)

/-- The squares of `χ` at the sides of a square lie over the action on it. -/
theorem overCell_χNat_actNat {a b a' b' : C} {m n m' n' : M} {p : a ⟶ a'} {p' : b ⟶ b'}
    {f : a ⟶ b} {f' : a' ⟶ b'} {q : m ⟶ m'} {q' : n ⟶ n'} {g : m ⟶ n} {g' : m' ⟶ n'}
    (σ : p ≫ f' ≅ f ≫ p') (τ : q ≫ g' ≅ g ≫ q') :
    F.OverCell (F.compOver (F.χNat p q) (F.χNat f' g')) (F.compOver (F.χNat f g) (F.χNat p' q'))
      (B.actNat σ (F.mapSquare τ)).hom (A.actNat σ τ).hom := by
  have h := overCell_naturality_mapSquare (K := F.toPseudofunctor) (T := A.act) F.χ
    (f := (p ×ₘ q : (a, m) ⟶ (a', m'))) (g := f' ×ₘ g') (h := f ×ₘ g) (k := p' ×ₘ q')
    (Iso.prod σ τ)
  rw [SymBicatComp.comp_mapSquare] at h
  have e : ((Pseudofunctor.id C).prod F.toPseudofunctor).mapSquare (p := p ×ₘ q) (x' := f' ×ₘ g')
      (x := f ×ₘ g) (q := p' ×ₘ q') (Iso.prod σ τ) = Iso.prod σ (F.mapSquare τ) := by
    refine Iso.ext (Prod.ext ?_ rfl)
    change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
    simp
  rw [e] at h
  exact h

/-- The action on a square over `F`. -/
def actOver {a a' : C} (f : a ⟶ a') {n n' : N} {m m' : M} {x : n ⟶ F.obj m} {x' : n' ⟶ F.obj m'}
    {q : n ⟶ n'} {y : m ⟶ m'} (Q : q ≫ x' ≅ x ≫ F.map y) :
    B.actHom f q ≫ B.actHom (𝟙 a') x' ≫ F.χApp a' m' ≅
      (B.actHom (𝟙 a) x ≫ F.χApp a m) ≫ F.map (A.actHom f y) :=
  pasteNat (B.actNat (idNat f) Q) (F.χNat f y)

/-- The action on a triangle over `F`. -/
def actTriangle (b : C) {n : N} {m m' : M} {x : n ⟶ F.obj m} {q : n ⟶ F.obj m'} {y : m ⟶ m'}
    (t : q ≅ x ≫ F.map y) : B.actHom (𝟙 b) q ≫ F.χApp b m' ≅
      (B.actHom (𝟙 b) x ≫ F.χApp b m) ≫ F.map (A.actHom (𝟙 b) y) :=
  trianglePaste (B.actComp (𝟙 b) (𝟙 b) x (F.map y) ≪≫ B.actHomIso (λ_ (𝟙 b)) t.symm).symm
    (F.χNat (𝟙 b) y)

/-- The square of `χ` at a 1-morphism and an identity. -/
def idSquare {c c' : C} (f : c ⟶ c') (m : M) :
    B.actHom f (𝟙 (F.obj m)) ≫ F.χApp c' m ≅ F.χApp c m ≫ F.map (A.actHom f (𝟙 m)) :=
  whiskerRightIso (B.actHomIso (Iso.refl f) (F.mapId m)).symm _ ≪≫ F.χNat f (𝟙 m)

/-- The square at an identity is that of `χ`, over the identity comparison of `F`. -/
theorem overCell_idSquare_χNat {c c' : C} (f : c ⟶ c') (m : M) :
    F.OverCell (idSquare F f m) (F.χNat f (𝟙 m)) (B.actHomIso (Iso.refl f) (F.mapId m)).inv
      (𝟙 _) := by
  simp [OverCell, LegsComm, idSquare]

end FurtherProofs.EmergentFermions
