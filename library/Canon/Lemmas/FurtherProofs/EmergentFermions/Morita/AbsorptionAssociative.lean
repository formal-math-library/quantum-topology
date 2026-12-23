/-
The absorption of an endofunctor commutes with composites of endofunctors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AbsorptionComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionCommutant
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PairPass

/-!
# Absorption over the endofunctors

Let `M` be a module 2-category over `C` and `G` a linear module 2-functor from `M` to `C`. An
endofunctor `T` of `M` over the endofunctors of `M` has 1-morphisms `G (T n) ▷ m ⟶ T (G n ▷ m)`.
They commute with a composite of two endofunctors as with the factors in succession, and so form an
equivalence over the endofunctors.

* `FurtherProofs.EmergentFermions.absorbComparison_assoc`: composites of endofunctors.
* `FurtherProofs.EmergentFermions.absorb`: the transformation over the endofunctors.
* `FurtherProofs.EmergentFermions.isEquivalence_absorb`: it is an equivalence.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

/-- Squares that commute with rebracketed ends commute with the ends. -/
theorem core_rebracketEnds {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂}
    [Bicategory.{w₂, v₂} Q] (F : R ⥤ᵖ Q) {r₀ r₁ r₂ r₃ r₄ : R} {h : r₀ ⟶ r₁} {x : r₁ ⟶ r₂}
    {y : r₂ ⟶ r₃} {b : r₀ ⟶ r₄} {t : r₄ ⟶ r₃} {q₁ q₂ q₃ o : Q} {g : F.obj r₂ ⟶ q₁} {y₁ : q₁ ⟶ q₂}
    {g' : F.obj r₃ ⟶ q₂} {y₂ : q₂ ⟶ q₃} {d : F.obj r₄ ⟶ o} {s : o ⟶ q₃} {X : F.obj r₁ ⟶ q₁}
    {Y : q₁ ⟶ q₃} {D : F.obj r₀ ⟶ o} (K : h ≫ x ≫ y ≅ b ≫ t) (ν : F.map y ≫ g' ≅ g ≫ y₁)
    (L : F.map t ≫ g' ≫ y₂ ≅ d ≫ s) (z : X ≅ F.map x ≫ g) (j : Y ≅ y₁ ≫ y₂) (i : D ≅ F.map b ≫ d)
    (N : F.map h ≫ X ≫ Y ≅ D ≫ s)
    (H : SquareComm (whiskerRightIso (whiskerLeftIso (F.map h) z ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (F.mapComp h x).symm g).symm Y ≪≫ α_ _ _ _ ≪≫ N)
        (pasteNat (sqVPaste (F.mapSquare (α_ h x y ≪≫ K)) ν.symm) (α_ _ _ _ ≪≫ L)) i.hom j.hom) :
    SquareComm N (pasteNat (F.mapSquare K) L) i.hom
      (whiskerRightIso z Y ≪≫ whiskerLeftIso (F.map x ≫ g) j ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (F.map x) ((α_ _ _ _).symm ≪≫ whiskerRightIso ν.symm y₂ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso (F.mapComp x y).symm (g' ≫ y₂)).hom := by
  have e : K = (α_ h x y).symm ≪≫ (α_ h x y ≪≫ K) := by simp
  have e' : F.mapSquare K = whiskerLeftIso (F.map h) (F.mapComp x y) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (F.mapComp h x).symm (F.map y) ≪≫ F.mapSquare (α_ h x y ≪≫ K) :=
    (congrArg F.mapSquare e).trans (Bicategory.mapSquare_shift F (α_ h x y ≪≫ K))
  rw [e']
  generalize F.mapSquare (α_ h x y ≪≫ K) = S at H ⊢
  have H' : N.hom ≫ i.hom ▷ s = (α_ _ _ _).inv ≫ (F.map h ◁ z.hom ≫ (α_ _ _ _).inv ≫
      (F.mapComp h x).inv ▷ g) ▷ Y ≫ (F.map (h ≫ x) ≫ g) ◁ j.hom ≫
        (pasteNat (sqVPaste S ν.symm) (α_ _ _ _ ≪≫ L)).hom := by
    have e₀ : (whiskerLeftIso (F.map h) z ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (F.mapComp h x).symm g).hom =
      F.map h ◁ z.hom ≫ (α_ _ _ _).inv ≫ (F.mapComp h x).inv ▷ g := rfl
    generalize whiskerLeftIso (F.map h) z ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (F.mapComp h x).symm g = J at H e₀
    unfold SquareComm at H
    rw [H, ← e₀]
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
      hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  have e₁ : F.map h ◁ (z.hom ▷ Y ≫ (F.map x ≫ g) ◁ j.hom ≫ (α_ (F.map x) g (y₁ ≫ y₂)).hom ≫
        F.map x ◁ ((α_ g y₁ y₂).inv ≫ ν.inv ▷ y₂ ≫ (α_ (F.map y) g' y₂).hom) ≫
          (α_ (F.map x) (F.map y) (g' ≫ y₂)).inv ≫ (F.mapComp x y).inv ▷ (g' ≫ y₂)) ⊗≫
      F.map h ◁ (F.mapComp x y).hom ▷ (g' ≫ y₂) ⊗≫ (F.mapComp h x).inv ▷ (F.map y ≫ g' ≫ y₂) =
      F.map h ◁ z.hom ▷ Y ⊗≫ (F.mapComp h x).inv ▷ (g ≫ Y) ⊗≫ F.map (h ≫ x) ◁ (g ◁ j.hom ⊗≫
        ν.inv ▷ y₂ ⊗≫ 𝟙 (F.map y ≫ g' ≫ y₂)) := by
    calc
      _ = F.map h ◁ z.hom ▷ Y ⊗≫ F.map h ◁ F.map x ◁ g ◁ j.hom ⊗≫
          F.map h ◁ F.map x ◁ ν.inv ▷ y₂ ⊗≫
          F.map h ◁ ((F.mapComp x y).inv ≫ (F.mapComp x y).hom) ▷ (g' ≫ y₂) ⊗≫
          (F.mapComp h x).inv ▷ (F.map y ≫ g' ≫ y₂) := by bicategory
      _ = F.map h ◁ z.hom ▷ Y ⊗≫ ((F.map h ≫ F.map x) ◁ (g ◁ j.hom ⊗≫ ν.inv ▷ y₂ ⊗≫
            𝟙 (F.map y ≫ g' ≫ y₂)) ≫ (F.mapComp h x).inv ▷ (F.map y ≫ g' ≫ y₂)) := by
        rw [Iso.inv_hom_id]
        bicategory
      _ = _ := by
        rw [whisker_exchange]
        bicategory
  unfold SquareComm
  rw [H']
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    sqVPaste, pasteNat]
  calc
    _ = 𝟙 _ ⊗≫ (F.map h ◁ (z.hom ▷ Y ≫ (F.map x ≫ g) ◁ j.hom ≫ (α_ (F.map x) g (y₁ ≫ y₂)).hom ≫
          F.map x ◁ ((α_ g y₁ y₂).inv ≫ ν.inv ▷ y₂ ≫ (α_ (F.map y) g' y₂).hom) ≫
            (α_ (F.map x) (F.map y) (g' ≫ y₂)).inv ≫ (F.mapComp x y).inv ▷ (g' ≫ y₂)) ⊗≫
          F.map h ◁ (F.mapComp x y).hom ▷ (g' ≫ y₂) ⊗≫
            (F.mapComp h x).inv ▷ (F.map y ≫ g' ≫ y₂)) ⊗≫ S.hom ▷ (g' ≫ y₂) ⊗≫
              F.map b ◁ L.hom ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [e₁]
      bicategory

/-- The inverse of a composite of two squares commutes with the pasting of their inverses. -/
theorem core_squareComm_compOver {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂}
    [Bicategory.{w₂, v₂} E] (T : D ⥤ᵖ E) {a b c : D} {p q r : E} {p₁ : a ⟶ b} {p₂ : b ⟶ c}
    {u₁ : p ⟶ q} {u₂ : q ⟶ r} {t : p ⟶ T.obj a} {s : q ⟶ T.obj b} {x g : r ⟶ T.obj c}
    {N : t ≫ T.map (p₁ ≫ p₂) ≅ (u₁ ≫ u₂) ≫ x} {J : x ≅ g} {S : t ≫ T.map p₁ ≅ u₁ ≫ s}
    {S' : s ≫ T.map p₂ ≅ u₂ ≫ g} {S'' : u₂ ≫ g ≅ s ≫ T.map p₂} (hS : S'' = S'.symm)
    (h : whiskerLeftIso _ J.symm ≪≫ N.symm = T.compOver S.symm S'') :
    SquareComm (N ≪≫ whiskerLeftIso _ J) (pasteNat S S') (𝟙 _) (T.mapComp p₁ p₂).hom := by
  subst hS
  have e : N ≪≫ whiskerLeftIso _ J = (T.compOver S.symm S'.symm).symm := by
    rw [← h]
    ext
    simp
  rw [e]
  unfold SquareComm
  simp [Pseudofunctor.compOver, sqVPaste, pasteNat]

/-- The inverse of an image of a square, pasted with a second square. -/
theorem core_imageSymm {D : Type u₁} [Bicategory.{w₁, v₁} D] {E : Type u₂} [Bicategory.{w₂, v₂} E]
    (F : D ⥤ᵖ E) {a b c d : D} {x y : E} {e : a ⟶ b} {p : b ⟶ d} {u : a ⟶ c} {e' : c ⟶ d}
    (n : e ≫ p ≅ u ≫ e') {g : F.obj b ⟶ x} {g' : F.obj d ⟶ y} {q : x ⟶ y}
    (ν : F.map p ≫ g' ≅ g ≫ q) :
    pasteNat (F.mapSquare n.symm) ν = (sqVPaste (F.mapSquare n) ν.symm).symm := by
  rw [sqVPaste_symm, F.mapSquare_symm]
  rfl

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- The image of the inverse of a square is the inverse of a pasting. -/
theorem exchangeImage_symm (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A))
    (F : LinearModuleEnd k A) {z z' a a' : M} {e : z ⟶ Y.obj a} {e' : z' ⟶ Y.obj a'}
    {u : z ⟶ z'} {p : a ⟶ a'} (n : e ≫ Y.map p ≅ u ≫ e') :
    exchangeImage Y F n.symm =
      (sqVPaste (F.1.toPseudofunctor.mapSquare n) (exchangeNat Y F p).symm).symm :=
  core_imageSymm (D := M) (E := M) F.1.toPseudofunctor n (exchangeNat Y F p)

/-- The exchange with a composite of two endofunctors is an equivalence. -/
theorem isEquivalence_compχApp (F H : LinearModuleEnd k A) (c : C) (m : M) :
    Bicategory.IsEquivalence (F.1.χApp c (H.1.obj m) ≫ F.1.map (H.1.χApp c m)) :=
  ((OppEnd.monoidal k A).tensorObj F H).1.isEquivalence_χApp c m

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)

section Composites

variable (T : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (n : M)

/-- The image of the comparison with an endofunctor inverts the image of the exchange. -/
theorem isInverseSquare_absorbMap (F H : LinearModuleEnd k A) (m : M) :
    IsInverseSquare (F.1.toPseudofunctor.mapUnitIso (backUnit H (G.obj (T.obj n)) m))
      (T.toPseudofunctor.mapUnitIso (F.1.toPseudofunctor.mapUnitIso (backUnit H (G.obj n) m)))
      (sqVPaste (F.1.toPseudofunctor.mapSquare (absorbSplit hG T n H m))
        (exchangeNat T F (H.1.χApp (G.obj n) m)).symm)
      (sqVPaste (F.1.toPseudofunctor.mapSquare (α_ _ _ _ ≪≫
        comparisonSquare (P := actPassFunctor k A (G.obj (T.obj n)))
        (Q := (actPassFunctor k A (G.obj n)).comp T) (t := absorbTrans hG T n)
        (absorbComparison hG T n) H m)) (exchangeNat T F (backApp H (G.obj n) m)).symm) := by
  have h₁ := (isInverseSquare_absorb hG T n H m).map F.1.toPseudofunctor
  have h₂ := isInverseSquare_naturality (exchange T F) (backUnit H (G.obj n) m)
  rw [Pseudofunctor.mapUnitIso_comp, Pseudofunctor.mapUnitIso_comp] at h₂
  exact h₁.vPaste h₂

/-- **The exchange commutes with composites of endofunctors as with the factors.** -/
theorem absorbComparison_assoc : ComparisonAssoc (F := actPassFunctor k A (G.obj (T.obj n)))
    (G := (actPassFunctor k A (G.obj n)).comp T) (t := absorbTrans hG T n)
    (absorbComparison hG T n) := by
  refine (comparisonAssoc_iff _).2 fun F H m => ?_
  rw [exchangeSplit_composite]
  have h₁ := (isInverseSquare_absorb hG T n ((OppEnd.monoidal k A).tensorObj F H) m).changeLeg
    (splitBoth hG T F H m n)
  have h₂ := (isInverseSquare_absorb hG T n F (H.1.obj m)).paste
    (isInverseSquare_absorbMap hG T n F H m)
  have h₃ := core_changeEnds (Q := M) h₁ h₂ (isEquivalence_compχApp F H (G.obj (T.obj n)) m)
    (Iso.refl _) (T.mapComp (F.1.χApp (G.obj n) (H.1.obj m)) (F.1.map (H.1.χApp (G.obj n) m)))
    (exchangeSplit (actPassFunctor k A (G.obj (T.obj n))) F H m)
    (T.map₂Iso (exchangeSplit (actPassFunctor k A (G.obj n)) F H m) ≪≫ T.mapComp _ _)
    (inverseCells_exchangeSplit F H (G.obj (T.obj n)) m)
    (core_mapUnitPaste (Q := M) T.toPseudofunctor (inverseCells_exchangeSplit F H (G.obj n) m) rfl)
    (core_squareComm_compOver (D := M) (E := M) T.toPseudofunctor
      (exchangeImage_symm T F (absorbSplit hG T n H m))
      (absorbSplit_compOver hG T n F H m))
  exact core_rebracketEnds (R := M) (Q := M) F.1.toPseudofunctor _ _ _ _ _ _ _ h₃

end Composites

/-- **Over the endofunctors, `T (G n ▷ -)` is `G (T n) ▷ -`.** -/
def absorb (T : LinearModuleEnd k (evalModule k A)) (n : M) : (comm k A).obj (G.obj (T.1.obj n)) ⟶
    (OppEnd.monoidal k (evalModule k A)).tensorObj T ((comm k A).obj (G.obj n)) :=
  InducedBicategory.mkHom (transformationOfComparison
    (F := actPassFunctor k A (G.obj (T.1.obj n)))
    (G := (actPassFunctor k A (G.obj n)).comp T.1) (absorbTrans hG T.1 n)
    (absorbComparison hG T.1 n) (absorbComparison_natural hG T.1 n)
    (absorbComparison_assoc hG T.1 n))

/-- Absorption is an equivalence. -/
theorem isEquivalence_absorb (T : LinearModuleEnd k (evalModule k A)) (n : M) :
    Bicategory.IsEquivalence (absorb hG T n) :=
  LinearModuleEnd.isEquivalence_of_app (absorb hG T n) fun m =>
    T.1.isEquivalence_χApp (through hG m) n

end FurtherProofs.EmergentFermions

end
