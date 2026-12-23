/-
The absorption of an endofunctor commutes with the endofunctors, naturally.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionExchangeSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseExchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ReadsCube
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ThroughPass

/-!
# Absorption commutes with the endofunctors

Let `M` be a module 2-category over `C` and `G` a linear module 2-functor from `M` to `C`. An
endofunctor `T` of `M` over the endofunctors of `M` has 1-morphisms `G (T n) ▷ m ⟶ T (G n ▷ m)`.
They commute with the endofunctors of `M`, naturally.

* `FurtherProofs.EmergentFermions.absorbSplit`: the exchange of `T` with `F (G - ▷ m)`.
* `FurtherProofs.EmergentFermions.absorbComparison`: the comparison with an endofunctor.
* `FurtherProofs.EmergentFermions.isInverseSquare_absorb`: the comparison inverts the exchange.
* `FurtherProofs.EmergentFermions.absorbComparison_natural`: the comparison is natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- An inverse square is recovered from the comparison made of it. -/
theorem core_comparisonOf {a b p q c : Q} {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {f : b ⟶ c}
    {g : c ⟶ q} {y : b ⟶ a} {y' : q ⟶ p} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'}
    {n : u ≫ x' ≅ x ≫ f ≫ g} {Z : (f ≫ g) ≫ y' ≅ y ≫ u} (h : IsInverseSquare η η' n Z) :
    IsInverseSquare η η' n (α_ f g y' ≪≫ whiskerRightIso (ρ_ f).symm (g ≫ y') ≪≫
      (Z.symm ≪≫ α_ f g y' ≪≫ whiskerRightIso (ρ_ f).symm (g ≫ y')).symm) := by
  convert h using 1
  ext
  simp

/-- Squares that commute with cells after an associator commute with the cells. -/
theorem core_afterAssociator {a b c d a' b' c' d' : Q} {u₀ : a ⟶ a'} {u₁ : b ⟶ b'} {u₂ : c ⟶ c'}
    {u₃ : d ⟶ d'} {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c} {g' : b' ⟶ c'} {h : c ⟶ d} {h' : c' ⟶ d'}
    {A : u₀ ≫ f' ≅ f ≫ u₁} {B : u₁ ≫ g' ≅ g ≫ u₂} {K : u₂ ≫ h' ≅ h ≫ u₃} {i : a ⟶ d} {i' : a' ⟶ d'}
    {N : u₀ ≫ i' ≅ i ≫ u₃} {Z : f ≫ g ≫ h ≅ i} {Z' : f' ≫ g' ≫ h' ≅ i'}
    (H : SquareComm (pasteNat (pasteNat A B) K) N (α_ f g h ≪≫ Z).hom (α_ f' g' h' ≪≫ Z').hom) :
    SquareComm (pasteNat A (pasteNat B K)) N Z.hom Z'.hom := by
  have h₁ := (SquareComm.associator_inv A B K).comp H
  simpa using h₁

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)
  (T : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (n : M)

/-- The exchange of `T` with the endofunctor `F (G - ▷ m)` in two ways. -/
def absorbSplit (F : LinearModuleEnd k A) (m : M) :
    T.χApp (through hG (F.1.obj m)) n ≫ T.map (F.1.χApp (G.obj n) m) ≅
      F.1.χApp (G.obj (T.obj n)) m ≫ F.1.map (T.χApp (through hG m) n) ≫
        T.χApp F (A.actObj (G.obj n) m) :=
  whiskerLeftIso _ (T.map₂Iso (ρ_ _).symm) ≪≫ (exchangeSquare T (throughPass hG F m) n).symm ≪≫
    readComp (ρ_ _) (exchangeSplit T F (through hG m) n)

/-- It is natural in the object. -/
theorem absorbSplit_map (F : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    SquareComm (pasteNat ((absorbTrans hG T n).naturality (F.1.map x))
        (T.toPseudofunctor.mapSquare (F.1.χNat (𝟙 (G.obj n)) x)))
      (pasteNat (F.1.χNat (𝟙 (G.obj (T.obj n))) x)
        (exchangeImage T F ((absorbTrans hG T n).naturality x)))
      (absorbSplit hG T n F m).hom (absorbSplit hG T n F m').hom := by
  have h := exchangeSquare_map₂ T (throughPassMap hG F x).hom n
  rw [exchangeSquare_comp, exchangeSquare_comp] at h
  exact squareComm_of_readsOver (T := T.toPseudofunctor)
    (σ := cellIso k A (throughPassMap hG F x) (T.obj n))
    (τ := cellIso k A (throughPassMap hG F x) n) h
    (readsOver_exchangeSquare_left T F (throughMap hG x) n)
    (reads_throughPassMap hG F x (T.obj n)) (reads_throughPassMap hG F x n)

variable {F F' : LinearModuleEnd k A} (θ : F ⟶ F') (m : M)

/-- It is natural in the endofunctor. -/
theorem absorbSplit_nat :
    SquareComm (pasteNat ((absorbTrans hG T n).naturality (θ.hom.trans.app m))
        (T.toPseudofunctor.mapSquare (θ.hom.comparison (G.obj n) m).symm))
      (pasteNat (θ.hom.comparison (G.obj (T.obj n)) m).symm
        (exchangeAt T θ ((absorbTrans hG T n).app m)))
      (absorbSplit hG T n F m).hom (absorbSplit hG T n F' m).hom := by
  have h := exchangeSquare_map₂ T (throughPassNat hG θ m).hom n
  rw [exchangeSquare_comp, exchangeSquare_comp] at h
  exact squareComm_of_readsOver (T := T.toPseudofunctor)
    (σ := cellIso k A (throughPassNat hG θ m) (T.obj n))
    (τ := cellIso k A (throughPassNat hG θ m) n) h
    (readsOver_exchangeSquare_right T θ (through hG m) n)
    (reads_throughPassNat hG θ m (T.obj n)) (reads_throughPassNat hG θ m n)

/-- The exchange commutes with the endofunctors. -/
def absorbComparison (F : LinearModuleEnd k A) (m : M) :
    (actPassFunctor k A (G.obj (T.obj n))).χApp F m ≫
        (absorbTrans hG T n).app ((evalModule k A).actObj F m) ≅
      (evalModule k A).actHom (𝟙 F) ((absorbTrans hG T n).app m) ≫
        ((actPassFunctor k A (G.obj n)).comp T).χApp F m :=
  (inverseSquare (F.1.isEquivalence_χApp (G.obj (T.obj n)) m) (backUnit F (G.obj (T.obj n)) m)
      (T.toPseudofunctor.mapUnitIso (backUnit F (G.obj n) m)) (absorbSplit hG T n F m)).symm ≪≫
    α_ _ _ _ ≪≫ whiskerRightIso (ρ_ _).symm _

/-- The comparison inverts the exchange in two ways. -/
theorem isInverseSquare_absorb (F : LinearModuleEnd k A) (m : M) :
    IsInverseSquare (backUnit F (G.obj (T.obj n)) m)
      (T.toPseudofunctor.mapUnitIso (backUnit F (G.obj n) m)) (absorbSplit hG T n F m)
      (α_ _ _ _ ≪≫ comparisonSquare (P := actPassFunctor k A (G.obj (T.obj n)))
        (Q := (actPassFunctor k A (G.obj n)).comp T) (t := absorbTrans hG T n)
        (absorbComparison hG T n) F m) :=
  core_comparisonOf (Q := M) (isInverseSquare_inverseSquare _ _ _ _)

/-- **The exchange commutes with the endofunctors naturally.** -/
theorem absorbComparison_natural : ComparisonNatural (F := actPassFunctor k A (G.obj (T.obj n)))
    (G := (actPassFunctor k A (G.obj n)).comp T) (t := absorbTrans hG T n)
    (absorbComparison hG T n) := by
  refine (comparisonNatural_iff _).2 ⟨fun F m m' x => ?_, fun {F F'} θ m => ?_⟩
  · rw [exchangeNat_composite]
    have h := IsInverseSquare.cube (F.1.isEquivalence_χApp (G.obj (T.obj n)) m)
      (isInverseSquare_absorb hG T n F m) (isInverseSquare_absorb hG T n F m')
      (isInverseSquare_backSquare F (𝟙 (G.obj (T.obj n))) x)
      ((isInverseSquare_backSquare F (𝟙 (G.obj n)) x).map T.toPseudofunctor)
      (absorbSplit_map hG T n F x)
    exact core_afterAssociator (Q := M) h
  · rw [exchangeSquare_composite]
    have h := IsInverseSquare.cube (F.1.isEquivalence_χApp (G.obj (T.obj n)) m)
      (isInverseSquare_absorb hG T n F m) (isInverseSquare_absorb hG T n F' m)
      (isInverseSquare_exchangeSquare θ (G.obj (T.obj n)) m)
      ((isInverseSquare_exchangeSquare θ (G.obj n) m).map T.toPseudofunctor)
      (absorbSplit_nat hG T n θ m)
    exact core_afterAssociator (Q := M) h

end FurtherProofs.EmergentFermions

end
