/-
Bimodule categories that are free of rank one as module categories on one side, under
composition.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeFactor
import Canon.TensorCat.TC.Composite

/-!
# Composites of bimodule categories with a free factor

Let `M ⊠_B N` be a composite of bimodule categories in which one factor is free of rank one over
`B` on an object. The outer action on a pure tensor of that object is computed by the other
factor, so it is an equivalence as soon as a test functor into `B` makes it one there.

* `FusionFieldTheory.Dualizable.isEquivalence_actionRight_composite`: a free first factor.
* `FusionFieldTheory.Dualizable.isEquivalence_actionLeft_composite`: a free second factor.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.LaxRightLinear

universe w v u

/-- Acting on the image of `d` by a linear functor is acting on `d`, followed by the functor. -/
noncomputable def actionRightImageIso {C D D' : Type*} [Category C] [MonoidalCategory C]
    [Category D] [Category D'] [MonoidalLeftAction C D] [MonoidalLeftAction C D']
    (F : D ⥤ D') [F.LeftLinear C] (d : D) :
    MonoidalLeftAction.actionRight C (F.obj d) ≅ MonoidalLeftAction.actionRight C d ⋙ F :=
  NatIso.ofComponents (fun c => Functor.LeftLinear.μₗIso F c d) fun f =>
    μₗ_naturality_left F f d

/-- Acting from the right on the image of `d` by a linear functor is acting on `d`, followed by
the functor. -/
noncomputable def actionLeftImageIso {C D D' : Type*} [Category C] [MonoidalCategory C]
    [Category D] [Category D'] [MonoidalRightAction C D] [MonoidalRightAction C D']
    (F : D ⥤ D') [F.RightLinear C] (d : D) :
    MonoidalRightAction.actionLeft C (F.obj d) ≅ MonoidalRightAction.actionLeft C d ⋙ F :=
  NatIso.ofComponents (fun c => Functor.RightLinear.μᵣIso F d c) fun f =>
    μᵣ_naturality_right F d f

variable {k : Type w} [Field k]

/-- The balancing of a balanced functor at two fixed objects, natural in the middle variable. -/
noncomputable def balancingNatIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] {M N P : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] [Category.{v} P] [Preadditive P] [Linear k P]
    (T : BalancedFunctor k C M N P) (m : M) (n : N) :
    MonoidalRightAction.actionLeft C m ⋙ T.functor.flip.obj n ≅
      MonoidalLeftAction.actionRight C n ⋙ T.functor.obj m :=
  NatIso.ofComponents (fun c => T.balancing m c n) fun {c c'} g => by
    have h := T.balancing_naturality (𝟙 m) g (𝟙 n)
    simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
    exact h

variable {A B C : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B} {N : FinBimodCat k B C}
  {P : FinBimodCat k A C}

/-- If `M` is free of rank one over `B` on `m` and the left action on `m` is, on a test category,
the right action of `B` through `ψ`, then `m ⊠ n` is a free generator of a composite on the left
as soon as `s ↦ ψ s ⊙ n` is an equivalence. -/
theorem isEquivalence_actionRight_composite (c : FinBimodCat.Composite M N P) (m : M.carrier)
    [(MonoidalRightAction.actionLeft B.carrier m).IsEquivalence] (n : N.carrier) {S : Type u}
    [Category.{v} S] (J : S ⥤ A.carrier) [J.IsEquivalence] (ψ : S ⥤ B.carrier)
    (e : J ⋙ MonoidalLeftAction.actionRight A.carrier m ≅
      ψ ⋙ MonoidalRightAction.actionLeft B.carrier m)
    (h : (ψ ⋙ MonoidalLeftAction.actionRight B.carrier n).IsEquivalence) :
    (MonoidalLeftAction.actionRight A.carrier
      ((c.functor.functor.obj m).obj n)).IsEquivalence := by
  let F := c.functor.functor.obj m
  have : F.IsEquivalence := isEquivalence_obj_of_free c.isRelativeDeligneProduct
    N.isFiniteAbelian.abelian M.rightAction_bilinear N.leftAction_bilinear m
  have i : J ⋙ MonoidalLeftAction.actionRight A.carrier (F.obj n) ≅
      (ψ ⋙ MonoidalLeftAction.actionRight B.carrier n) ⋙ F :=
    Functor.isoWhiskerLeft J (actionRightImageIso (c.functor.functor.flip.obj n) m) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e (c.functor.functor.flip.obj n) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft ψ (balancingNatIso c.functor m n) ≪≫
      (Functor.associator _ _ _).symm
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_left J _

/-- If `N` is free of rank one over `B` on `n` and the right action on `n` is, on a test
category, the left action of `B` through `φ`, then `m ⊠ n` is a free generator of a composite on
the right as soon as `s ↦ m ⊙ φ s` is an equivalence. -/
theorem isEquivalence_actionLeft_composite (c : FinBimodCat.Composite M N P) (m : M.carrier)
    (n : N.carrier) [(MonoidalLeftAction.actionRight B.carrier n).IsEquivalence] {S : Type u}
    [Category.{v} S] (J : S ⥤ C.carrier) [J.IsEquivalence] (φ : S ⥤ B.carrier)
    (e : J ⋙ MonoidalRightAction.actionLeft C.carrier n ≅
      φ ⋙ MonoidalLeftAction.actionRight B.carrier n)
    (h : (φ ⋙ MonoidalRightAction.actionLeft B.carrier m).IsEquivalence) :
    (MonoidalRightAction.actionLeft C.carrier
      ((c.functor.functor.obj m).obj n)).IsEquivalence := by
  let F := c.functor.functor.flip.obj n
  have : F.IsEquivalence := isEquivalence_flip_obj_of_free c.isRelativeDeligneProduct
    M.isFiniteAbelian.abelian M.rightAction_bilinear N.leftAction_bilinear n
  have i : J ⋙ MonoidalRightAction.actionLeft C.carrier (F.obj m) ≅
      (φ ⋙ MonoidalRightAction.actionLeft B.carrier m) ⋙ F :=
    Functor.isoWhiskerLeft J (actionLeftImageIso (c.functor.functor.obj m) n) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e (c.functor.functor.obj m) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft φ (balancingNatIso c.functor m n).symm ≪≫
      (Functor.associator _ _ _).symm
  have : (J ⋙ MonoidalRightAction.actionLeft C.carrier
      ((c.functor.functor.obj m).obj n)).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_left J _

end FusionFieldTheory.Dualizable
