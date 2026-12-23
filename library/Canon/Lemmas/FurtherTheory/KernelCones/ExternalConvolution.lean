/-
The convolution of an external product with a kernel.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Exactness
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.KernelComposition

/-!
# The convolution of an external product with a kernel

A kernel `K` on `X × Y`, applied to an external product `A ⊠ B` on `W × X`, gives `A ⊠ Φ_K(B)`.

## Main definitions

* `FurtherTheory.EquivariantSheaf.convolutionExternalIso`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

/-- The diagonal of a product followed by the two projections is the identity. -/
theorem diagonal_comp_prodMap (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) :
    (Map.diagonal (X.prod Y)).comp (Map.prodMap (Map.fst X Y) (Map.snd X Y)) = Map.id _ := by
  rw [Map.prodMap, Map.comp_lift, ← Map.comp_assoc, ← Map.comp_assoc, Map.diagonal, Map.lift_fst,
    Map.lift_snd]
  exact Map.lift_fst_snd

/-- An external product is the tensor product of the two pullbacks. -/
def externalTensorIso {X : GradedRingDiagram P} {Y : GradedRingDiagram Q}
    (A : DerivedCategory X.Modules) (B : DerivedCategory Y.Modules) :
    ((derivedTensor (X.prod Y)).obj ((derivedPullback (Map.fst X Y)).obj A)).obj
        ((derivedPullback (Map.snd X Y)).obj B) ≅
      ((derivedExternalProduct X Y).obj A).obj B :=
  (derivedPullback (Map.diagonal (X.prod Y))).mapIso
      (((derivedPullbackExternalIso (Map.fst X Y) (Map.snd X Y)).app A).app B).symm ≪≫
    (derivedPullbackCompIso (Map.diagonal (X.prod Y)) (Map.prodMap (Map.fst X Y) (Map.snd X Y))).app
      _ ≪≫
    (eqToIso (congrArg derivedPullback (diagonal_comp_prodMap X Y))).app _ ≪≫
    (derivedPullbackIdIso (X.prod Y)).app _

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {W : GradedRingDiagram P}
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram R}

/-- **A kernel applied to an external product** acts on the second factor by its transform. -/
def convolutionExternalIso (K : DerivedCategory (X.prod Y).Modules)
    (A : DerivedCategory W.Modules) (B : DerivedCategory X.Modules) :
    ((convolution W X Y).obj K).obj (((derivedExternalProduct W X).obj A).obj B) ≅
      ((derivedExternalProduct W Y).obj A).obj (((fourierMukai X Y).obj K).obj B) :=
  let T := derivedTensor (X.prod (W.prod Y))
  let a' := (derivedPullback (Map.fst W Y)).obj A
  let a := (derivedPullback (Map.snd X (W.prod Y))).obj a'
  let b := (derivedPullback (Map.fst X (W.prod Y))).obj B
  let k := (derivedPullback (Map.proj₂₃ W X Y)).obj K
  let e₁ : (derivedPullback (Map.proj₁₂ W X Y)).obj ((derivedPullback (Map.fst W X)).obj A) ≅ a :=
    (derivedPullbackCompIso _ _).app A ≪≫
      (eqToIso (congrArg derivedPullback (Map.lift_fst _ _))).app A ≪≫
      ((derivedPullbackCompIso _ _).app A).symm
  let e₂ : (derivedPullback (Map.proj₁₂ W X Y)).obj ((derivedPullback (Map.snd W X)).obj B) ≅ b :=
    (derivedPullbackCompIso _ _).app B ≪≫
      (eqToIso (congrArg derivedPullback (Map.lift_snd _ _))).app B
  let e₃ : (derivedPullback (Map.idProd X (Map.snd W Y))).obj
      ((derivedPullback (Map.fst X Y)).obj B) ≅ b :=
    (derivedPullbackCompIso _ _).app B ≪≫
      (eqToIso (congrArg derivedPullback (Map.lift_fst _ _))).app B
  let e₄ : (derivedPullback (Map.snd W Y)).obj (((fourierMukai X Y).obj K).obj B) ≅
      (derivedPushforwardSnd X (W.prod Y)).obj ((T.obj b).obj k) :=
    (derivedPushforwardSndBaseChangeIso X (Map.snd W Y)).app _ ≪≫
      (derivedPushforwardSnd X (W.prod Y)).mapIso
        (((derivedPullbackTensorIso (Map.idProd X (Map.snd W Y))).app _).app _ ≪≫
          (T.mapIso e₃).app _)
  ((convolution W X Y).obj K).mapIso (externalTensorIso A B).symm ≪≫
    (derivedPushforwardSnd X (W.prod Y)).mapIso
      ((T.mapIso ((((derivedPullbackTensorIso (Map.proj₁₂ W X Y)).app _).app _) ≪≫
          (T.mapIso e₁).app _ ≪≫ (T.obj a).mapIso e₂)).app k ≪≫
        (((derivedTensorAssoc _).app a).app b).app k ≪≫
        ((derivedTensorSymmetry _).app _).app _) ≪≫
    ((derivedProjectionFormulaIso X (W.prod Y)).app _).app a' ≪≫
    ((derivedTensor (W.prod Y)).flip.obj a').mapIso e₄.symm ≪≫
    ((derivedTensorSymmetry _).app _).app _ ≪≫ externalTensorIso A _

end FurtherTheory.EquivariantSheaf
