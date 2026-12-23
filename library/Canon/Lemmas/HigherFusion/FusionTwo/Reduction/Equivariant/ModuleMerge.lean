/-
Weak actions by module 2-functors.
-/
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ActionLeft
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Endo

/-!
# Weak actions by module 2-functors

When the pseudofunctors of a weak action are module 2-functors, the transformations of products
module transformations and the associativity cells commute with their comparisons, acting with
each object of the monoidal bicategory is an endomorphism of the weak action.

* `HigherFusion.Reduction.ModuleMerge`: the data.
* `HigherFusion.Reduction.ModuleMerge.endo`: acting with an object, as an endomorphism.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M]

/-- A weak action of a magma on a module 2-category by module 2-functors. -/
structure ModuleMerge (A : ModuleTwoCategory MC M) (K : Type) [Mul K] where
  /-- The module 2-functors. -/
  F : K → ModuleTwoFunctor A A
  /-- The module transformations for products. -/
  m {g h u : K} : g * h = u → ModuleTwoFunctor.Transformation ((F g).comp (F h)) (F u)
  /-- The associativity cells. -/
  α {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n) (X : M) :
    (F l).map ((m p).trans.app X) ≫ (m r).trans.app X ≅
      (m q).trans.app ((F g).obj X) ≫ (m s).trans.app X
  /-- The associativity cells are natural. -/
  α_natural {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n)
    {X Y : M} (f : X ⟶ Y) :
    moveFst (mapTwo (F l).toPseudofunctor (a := (F h).map ((F g).map f))
        (a' := (m p).trans.app X) (b' := (F u).map f) ((m p).trans.naturality f).hom)
          ((m r).trans.app Y) ≫
        (F l).map ((m p).trans.app X) ◁ ((m r).trans.naturality f).hom ≫
        moveFst (α p q r s X).hom ((F n).map f) =
      (F l).map ((F h).map ((F g).map f)) ◁ (α p q r s Y).hom ≫
        moveFst (a := (F l).map ((F h).map ((F g).map f)))
          (a' := (m q).trans.app ((F g).obj X)) (b' := (F v).map ((F g).map f))
          ((m q).trans.naturality ((F g).map f)).hom ((m s).trans.app Y) ≫
        (m q).trans.app ((F g).obj X) ◁ ((m s).trans.naturality f).hom
  /-- The associativity cells commute with the comparisons. -/
  α_module {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n)
    (c : C) (X : M) :
    SquareComm
      (liftPaste (actLeft A c) (liftMap (actLeft A c) (chiLeft c (F l)) ((m p).comparison c X))
        ((m r).comparison c X))
      (liftPaste (actLeft A c)
        (whiskerRightIso (whiskerLeftIso ((F l).χApp c ((F h).obj ((F g).obj X)))
            ((F l).mapComp ((F h).χApp c ((F g).obj X)) ((F h).map ((F g).χApp c X))) ≪≫
              (α_ _ _ _).symm) _ ≪≫
          sqVPaste ((m q).comparison c ((F g).obj X))
            ((m q).trans.naturality ((F g).χApp c X)))
        ((m s).comparison c X))
      ((actLeft A c).map₂ (α p q r s X).hom) (α p q r s (A.actObj c X)).hom

namespace ModuleMerge

variable {A : ModuleTwoCategory MC M} {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The underlying weak action. -/
abbrev mergeData : MergeData K M where
  T g := (W.F g).toPseudofunctor
  m p := (W.m p).trans
  α p q r s X := W.α p q r s X
  α_natural p q r s _ _ f := W.α_natural p q r s f

/-- The square of the comparison of a composite, inverted, as one pasting along ends. -/
theorem compχNat_symm (F G : ModuleTwoFunctor A A) (c : C) {X Y : M} (x : X ⟶ Y) :
    (ModuleTwoFunctor.compχNat F G (𝟙 c) x).symm =
      liftMap (actLeft A c) (chiLeft c G) ((chiLeft c F).naturality x).symm := by
  change (pasteNat (G.χNat (𝟙 c) (F.map x)) (G.toPseudofunctor.mapSquare (F.χNat (𝟙 c) x))).symm =
    sqVPaste (G.χNat (𝟙 c) (F.map x)).symm (G.toPseudofunctor.mapSquare (F.χNat (𝟙 c) x).symm)
  rw [Pseudofunctor.mapSquare_symm]
  exact congrArg Iso.symm
    (sqVPaste_symm (G.χNat (𝟙 c) (F.map x)).symm
      (G.toPseudofunctor.mapSquare (F.χNat (𝟙 c) x)).symm).symm

/-- Acting with an object, as an endomorphism of the weak action. -/
def endo (c : C) : W.mergeData.Endo where
  L := actLeft A c
  χ g := chiLeft c (W.F g)
  χ_isEquivalence g X :=
    let ⟨e, he⟩ := (W.F g).χ_isEquivalence (c, X)
    ⟨e.inv, ⟨e.unit ≪≫ eqToIso (by rw [he]; rfl)⟩, ⟨eqToIso (by rw [he]; rfl) ≪≫ e.counit⟩⟩
  θ p X := (W.m p).comparison c X
  θ_natural {g h u} p {X Y} x := by
    refine lift_of_pasteNat ?_
    erw [← compχNat_symm, actLeft_actNat A c]
    exact SquareComm.inv (A.actNat (idNat (𝟙 c)) ((W.m p).trans.naturality x)).symm
      ((W.m p).trans.naturality (A.actHom (𝟙 c) x)).symm
      (SquareComm.transpose _ _ _ _ _ _ ((W.m p).comparison_naturality (𝟙 c) x))
  θ_assoc p q r s X := W.α_module p q r s c X

end ModuleMerge

end HigherFusion.Reduction
