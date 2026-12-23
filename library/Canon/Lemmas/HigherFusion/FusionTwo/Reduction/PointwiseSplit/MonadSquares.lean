/-
The squares of monads of a monad on a module 2-functor.
-/
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.Bicategory.TransformationCubes
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationComp
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Actions
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Cores

/-!
# A monad on a module 2-functor as squares of monads

A monad on a module 2-functor `F` is at each object a monad on the value of `F`. Its naturality
squares and its comparisons are squares of monads, natural in the 1-morphisms and compatible with
the constraints of `F`.

* `HigherFusion.ModuleTwoFunctor.monadNat`, `HigherFusion.ModuleTwoFunctor.monadAct`: the squares.
* `HigherFusion.ModuleTwoFunctor.isMonadSquare_monadNat`,
  `HigherFusion.ModuleTwoFunctor.isMonadSquare_monadAct`: they are squares of monads.
* `HigherFusion.ModuleTwoFunctor.monadAct_χNat`, `HigherFusion.ModuleTwoFunctor.monadAct_ω`,
  `HigherFusion.ModuleTwoFunctor.monadAct_γ`: compatibility with the constraints.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.LegsComm

variable {B : Type*} [Bicategory B] {a b a' b' : B}

/-- Commuting 2-morphisms between ends commute, between legs, with the inverse squares. -/
theorem of_squareComm {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {s : x ⟶ y} {t : x' ⟶ y'}
    (h : SquareComm n m s t) : LegsComm n.symm m.symm s t := by
  unfold SquareComm at h
  unfold LegsComm
  rw [Iso.symm_hom, Iso.symm_hom, ← cancel_epi n.hom, Iso.hom_inv_id_assoc, ← reassoc_of% h,
    Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.Bicategory.LegsComm

namespace HigherFusion.ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C} {M : Type u₂}
  [Bicategory.{w₂, v₂} M] (A : ActionData MC M)

/-- The inverse of the action at a pair of squares. -/
theorem actNat_symm {a b a' b' : C} {x y x' y' : M} {p : a ⟶ a'} {p' : b ⟶ b'} {f : a ⟶ b}
    {f' : a' ⟶ b'} {q : x ⟶ x'} {q' : y ⟶ y'} {g : x ⟶ y} {g' : x' ⟶ y'}
    (σ : p ≫ f' ≅ f ≫ p') (τ : q ≫ g' ≅ g ≫ q') :
    (A.actNat σ τ).symm = A.actNat σ.symm τ.symm := by
  ext
  simp [actNat, actHomIso]

end HigherFusion.ActionData

namespace HigherFusion.ModuleTwoFunctor

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctor A B}
  (P : F ⟶ F) (μ : P ≫ P ⟶ P) (η : 𝟙 F ⟶ P)

/-- The multiplication at an object. -/
abbrev monadMulApp (m : M) : P.trans.app m ≫ P.trans.app m ⟶ P.trans.app m := μ.1.as.app m

/-- The unit at an object. -/
abbrev monadOneApp (m : M) : 𝟙 (F.obj m) ⟶ P.trans.app m := η.1.as.app m

/-- The square of the monad at a 1-morphism. -/
abbrev monadNat {G : ModuleTwoFunctor A B} (θ : F ⟶ G) {m m' : M} (x : m ⟶ m') :
    θ.trans.app m ≫ G.map x ≅ F.map x ≫ θ.trans.app m' :=
  (θ.trans.naturality x).symm

/-- The square of the monad at the action. -/
abbrev monadAct {G : ModuleTwoFunctor A B} (θ : F ⟶ G) (c : C) (m : M) :
    B.actHom (𝟙 c) (θ.trans.app m) ≫ G.χApp c m ≅ F.χApp c m ≫ θ.trans.app (A.actObj c m) :=
  (θ.comparison c m).symm

/-- **The naturality squares are squares of monads.** -/
theorem isMonadSquare_monadNat {m m' : M} (x : m ⟶ m') :
    IsMonadSquare (monadMulApp P μ m) (monadOneApp P η m) (monadMulApp P μ m')
      (monadOneApp P η m') (monadNat P x) where
  one := by
    have h : SquareComm ((𝟙 F.toPseudofunctor : _ ⟶ _).naturality x) (P.trans.naturality x)
        (monadOneApp P η m) (monadOneApp P η m') := η.1.as.naturality x
    rw [naturality_id_eq_idNat'] at h
    exact LegsComm.of_squareComm h
  mul := by
    have h : SquareComm ((P.trans ≫ P.trans).naturality x) (P.trans.naturality x)
        (monadMulApp P μ m) (monadMulApp P μ m') := μ.1.as.naturality x
    rw [naturality_comp_eq_pasteNat] at h
    have h' := LegsComm.of_squareComm h
    have e : sqVPaste (monadNat P x) (monadNat P x) =
        (pasteNat (P.trans.naturality x) (P.trans.naturality x)).symm :=
      congrArg Iso.symm (sqVPaste_symm (monadNat P x) (monadNat P x))
    rw [e]
    exact h'

/-- **The comparisons are squares of monads.** -/
theorem isMonadSquare_monadAct (c : C) (m : M) :
    IsMonadSquare (B.actMul c (monadMulApp P μ m)) (B.actOne c (monadOneApp P η m))
      (monadMulApp P μ (A.actObj c m)) (monadOneApp P η (A.actObj c m)) (monadAct P c m) where
  one := by
    have h₁ : SquareComm (idNat (F.χApp c m)) (idComparison F c m)
        (B.act.mapId (c, F.obj m)).inv (𝟙 (𝟙 (F.obj (A.actObj c m)))) := by
      simp [SquareComm, idComparison, idNat, ActionData.actIdIso]
    have h₂ : SquareComm (idComparison F c m) (P.comparison c m)
        (B.act.map₂ (f := 𝟙 c ×ₘ 𝟙 (F.obj m)) (g := 𝟙 c ×ₘ P.trans.app m)
          (𝟙 (𝟙 c) ×ₘ monadOneApp P η m)) (monadOneApp P η (A.actObj c m)) := η.2 c m
    have h := h₁.comp h₂
    rw [Category.id_comp] at h
    exact LegsComm.of_squareComm h
  mul := by
    have h₁ : SquareComm (pasteNat (P.comparison c m) (P.comparison c m))
        (P.compComparison P c m) (B.mergeRight c (P.trans.app m) (P.trans.app m)).hom
        (𝟙 (P.trans.app (A.actObj c m) ≫ P.trans.app (A.actObj c m))) := by
      simp [SquareComm, Transformation.compComparison_hom]
    have h₂ : SquareComm (P.compComparison P c m) (P.comparison c m)
        (B.act.map₂ (f := 𝟙 c ×ₘ (P.trans.app m ≫ P.trans.app m)) (g := 𝟙 c ×ₘ P.trans.app m)
          (𝟙 (𝟙 c) ×ₘ monadMulApp P μ m)) (monadMulApp P μ (A.actObj c m)) := μ.2 c m
    have h := h₁.comp h₂
    rw [Category.id_comp] at h
    have e : B.actMul c (monadMulApp P μ m) = (B.mergeRight c _ _).hom ≫
        B.act.map₂ (f := 𝟙 c ×ₘ (P.trans.app m ≫ P.trans.app m)) (g := 𝟙 c ×ₘ P.trans.app m)
          (𝟙 (𝟙 c) ×ₘ monadMulApp P μ m) := by
      simp only [ActionData.actMul, mapMul, ActionData.mergeRight, ActionData.actComp,
        ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
        Category.assoc, ← B.act.map₂_comp]
      congr 2
      exact Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
    have e' : sqVPaste (monadAct P c m) (monadAct P c m) =
        (pasteNat (P.comparison c m) (P.comparison c m)).symm :=
      congrArg Iso.symm (sqVPaste_symm (monadAct P c m) (monadAct P c m))
    rw [e, e']
    exact LegsComm.of_squareComm h

/-- **The naturality squares of `χ` commute with the squares of a transformation.** -/
theorem monadAct_χNat {G : ModuleTwoFunctor A B} (θ : F ⟶ G) {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    SquareComm (pasteNat (B.actNat (idNat f).symm (monadNat θ x)) (monadAct θ c' m'))
      (pasteNat (monadAct θ c m) (monadNat θ (A.actHom f x)))
      (F.χNat f x).hom (G.χNat f x).hom := by
  rw [← B.actNat_symm]
  exact (core_cube_iff _ _ _ _ _ _).1 (θ.comparison_naturality f x)

/-- **The associativity of the module structure commutes with the squares of a transformation.** -/
theorem monadAct_ω {G : ModuleTwoFunctor A B} (θ : F ⟶ G) (a b : C) (m : M) :
    SquareComm (pasteNat (monadAct θ (MC.tensorObj a b) m) (monadNat θ (A.assocApp a b m)))
      (pasteNat (B.assocIdNat a b (θ.trans.app m))
        (pasteNat (B.actNat (idNat (𝟙 a)).symm (monadAct θ b m))
          (monadAct θ a (A.actObj b m))))
      (F.ω a b m).hom (G.ω a b m).hom := by
  rw [idNat_id_eq_refl, ← B.actNat_symm]
  exact (core_assocPrism_iff _ _ _ _ _ (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (θ.comparison b m))
    (B.assocIdNat a b (θ.trans.app m))).1 (θ.assoc_axiom a b m)

/-- **The unit of the module structure commutes with the squares of a transformation.** -/
theorem monadAct_γ {G : ModuleTwoFunctor A B} (θ : F ⟶ G) (m : M) :
    SquareComm (B.unitNat (θ.trans.app m))
      (pasteNat (monadAct θ MC.tensorUnit.unit m) (monadNat θ (A.unitApp m)))
      (F.γ m).hom (G.γ m).hom :=
  (core_unitPrism_iff _ _ _ _ _).1 (θ.unit_axiom m)

end HigherFusion.ModuleTwoFunctor
