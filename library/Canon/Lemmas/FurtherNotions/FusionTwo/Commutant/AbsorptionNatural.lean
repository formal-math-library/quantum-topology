/-
Absorbing an endofunctor over the endofunctors is natural in this endofunctor.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AbsorptionAssociative
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassTransformation

/-!
# Absorption is natural in the endofunctor

Let `M` be a linear module 2-category over `C` and `G` a linear module 2-functor from `M` to `C`. An
endofunctor `T` of `M` over the endofunctors of `M` has equivalences `G (T n) ▷ m ⟶ T (G n ▷ m)`.
They are natural in `T`.

* `FurtherNotions.FusionTwo.absorbIso`: the naturality, for the restriction of a transformation.
* `FurtherNotions.FusionTwo.absorbNat`: the naturality, for a tensor product with an identity.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open HigherFusion.LinearModuleEnd (cellApp)
open HigherFusion.ModuleTwoFunctor (preTransformation)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)

/-- The transformation of a 1-morphism and the action of a 1-morphism exchange by one square. -/
theorem throughMap_naturality {m m' n n' : M} (x : m ⟶ m') (f : n ⟶ n') :
    (throughMap hG x).hom.trans.naturality f = ((actTrans A (G.map f)).naturality x).symm :=
  ((congrArg Iso.symm (actTrans_naturality A (G.map f) x)).trans (A.actNat_symm _ _)).symm

section Squares

variable {S T : ModuleTwoFunctor (evalModule k A) (evalModule k A)} (t : S ⟶ T) (n : M)

/-- The naturality of absorption, at an object. -/
abbrev absorbNatApp (m : M) : A.actHom (G.map (t.trans.app n)) (𝟙 m) ≫ T.χApp (through hG m) n ≅
    S.χApp (through hG m) n ≫ t.trans.app (A.actObj (G.obj n) m) :=
  actionSquare t (through hG m) n

/-- It is natural in the object. -/
theorem absorbNatApp_natural {m m' : M} (x : m ⟶ m') :
    SquareComm (pasteNat ((actTrans A (G.map (t.trans.app n))).naturality x)
        ((absorbTrans hG T n).naturality x))
      (pasteNat ((absorbTrans hG S n).naturality x)
        ((preTransformation (actPassFunctor k A (G.obj n)) t).trans.naturality x))
      (absorbNatApp hG t n m).hom (absorbNatApp hG t n m').hom := by
  have h := SquareComm.transpose _ _ _ _ _ _ (actionSquare_exchangeSquare t (throughMap hG x) n)
  rw [throughMap_naturality] at h
  exact SquareComm.inv (actionSquare t (through hG m) n).symm
    (actionSquare t (through hG m') n).symm h

variable (F : LinearModuleEnd k A) (m : M)

/-- The exchange of an endofunctor with `F (G - ▷ m)` is natural in the endofunctor. -/
theorem absorbSplit_natural :
    SquareComm
      (pasteNat (absorbNatApp hG t n (F.1.obj m)) (t.trans.naturality (F.1.χApp (G.obj n) m)).symm)
      (pasteNat (FarTopology.Fusion.passNat F.1 (G.map (t.trans.app n)) m)
        (pasteNat (F.1.toPseudofunctor.mapSquare (absorbNatApp hG t n m))
          (actionSquare t F (A.actObj (G.obj n) m))))
      (absorbSplit hG S n F m).hom (absorbSplit hG T n F m).hom := by
  have h₀ : SquareComm (t.trans.naturality (F.1.χApp (G.obj n) m)).symm
      (t.trans.naturality (F.1.χApp (G.obj n) m ≫ 𝟙 _)).symm _ _ :=
    SquareComm.of_legsComm (t.trans.naturality_naturality (ρ_ (F.1.χApp (G.obj n) m)).inv)
  have h₁ := SquareComm.inv _ _ (actionSquare_exchangeSquare t (throughPass hG F m) n)
  have h₂ : SquareComm ((throughPass hG F m).hom.trans.naturality (t.trans.app n))
      (FarTopology.Fusion.passNat F.1 (G.map (t.trans.app n)) m) _ _ :=
    SquareComm.rightUnitor_hom (C := M) _
  exact (h₀.whiskerLeft (absorbNatApp hG t n (F.1.obj m))).comp (h₁.comp ((h₂.whiskerRight _).comp
    ((actionSquare_split t F (through hG m) n).whiskerLeft _)))

/-- The comparison of absorption with an endofunctor is natural in the absorbed endofunctor. -/
theorem absorbComparison_natural_left :
    SquareComm
      (pasteNat (F.1.toPseudofunctor.mapSquare (absorbNatApp hG t n m))
        (actionSquare (preTransformation (actPassFunctor k A (G.obj n)) t) F m))
      (pasteNat (actionSquare (actPassMap (k := k) (A := A) (G.map (t.trans.app n))) F m)
        (absorbNatApp hG t n (F.1.obj m)))
      (comparisonSquare (P := actPassFunctor k A (G.obj (S.obj n)))
        (Q := (actPassFunctor k A (G.obj n)).comp S) (t := absorbTrans hG S n)
        (absorbComparison hG S n) F m).hom
      (comparisonSquare (P := actPassFunctor k A (G.obj (T.obj n)))
        (Q := (actPassFunctor k A (G.obj n)).comp T) (t := absorbTrans hG T n)
        (absorbComparison hG T n) F m).hom := by
  have h := IsInverseSquare.cube (F.1.isEquivalence_χApp (G.obj (S.obj n)) m)
    (isInverseSquare_absorb hG S n F m) (isInverseSquare_absorb hG T n F m)
    (isInverseSquare_actPassComparison (G.map (t.trans.app n)) F m)
    (isInverseSquare_naturality t.trans (backUnit F (G.obj n) m))
    (absorbSplit_natural hG t n F m)
  rw [actionSquare_pre]
  exact core_afterAssociator (Q := M) h

end Squares

variable {S T : LinearModuleEnd k (evalModule k A)} (t : S ⟶ T) (n : M)

/-- **Absorption is natural in the endofunctor**, for the restriction of a transformation. -/
def absorbIso : actPassMap (G.map (t.hom.trans.app n)) ≫ (absorb hG T n).hom ≅
    (absorb hG S n).hom ≫ preTransformation (actPassFunctor k A (G.obj n)) t.hom :=
  ModuleTwoFunctor.isoMk (Pseudofunctor.StrongTrans.isoMk (fun m ↦ absorbNatApp hG t.hom n m)
    fun x ↦ absorbNatApp_natural hG t.hom n x) ((isModuleModification_iff _).2 fun F m ↦ by
      have h := LegsComm.of_transpose (D := M)
        (actionSquare (absorb hG S n).hom F m) (actionSquare (absorb hG T n).hom F m)
        (SquareComm.inv _ _ (absorbComparison_natural_left hG t.hom n F m))
      have h₁ := actionSquare_comp (actPassMap (k := k) (A := A) (G.map (t.hom.trans.app n)))
        (absorb hG T n).hom F m
      have h₂ := actionSquare_comp (absorb hG S n).hom
        (preTransformation (actPassFunctor k A (G.obj n)) t.hom) F m
      exact ((h₁.comp h).comp (LegsComm.inv (F.1.mapComp _ _) (Iso.refl _) h₂)).of_eq
        (core_mapSquareConj (P := M) (Q := M) F.1.toPseudofunctor (absorbNatApp hG t.hom n m))
        ((Category.comp_id _).trans (Category.id_comp _)))

/-- **Absorption is natural in the endofunctor.** -/
def absorbNat : (comm k A).map (G.map (t.hom.trans.app n)) ≫ absorb hG T n ≅
    absorb hG S n ≫ (OppEnd.monoidal k (evalModule k A)).tensorHom t
      (𝟙 ((comm k A).obj (G.obj n))) :=
  InducedBicategory.isoMk (absorbIso hG t n ≪≫
    whiskerLeftIso _ (tensorRightIso t ((comm k A).obj (G.obj n))).symm)

end FurtherNotions.FusionTwo

end
