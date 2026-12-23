/-
Passing a composite of two module 2-functors over the endofunctors is natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.MonoidalityNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassComposite

/-!
# Passing composites of module 2-functors naturally

A half-braided endofunctor passes a composite of two module 2-functors over the endofunctors by
passing one after the other. The cells of this comparison read as unitors, and they are natural in
both module 2-functors, as the square of a composite of an image and a restriction of module
transformations is pasted from those of the two.

* `FurtherProofs.EmergentFermions.reads_passSplit`: the cells as unitors.
* `FurtherProofs.EmergentFermions.passSplit_naturality`: their naturality.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (modification_ext postTransformation preTransformation)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c a' b' c' : Q}

/-- The inverse of a square pasted from two squares. -/
theorem core_inversePaste {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} {x : a ⟶ a'} {y : b ⟶ b'}
    {z : c ⟶ c'} {t : a' ⟶ b'} {t' : b' ⟶ c'} (μ : h ≅ f ≫ g) {S : h ≫ z ≅ x ≫ t ≫ t'}
    {S₁ : f ≫ y ≅ x ≫ t} {S₂ : g ≫ z ≅ y ≫ t'}
    (hS : LegsComm S (sqVPaste S₁ S₂) μ.hom (𝟙 _)) :
    S.symm.hom = (pasteNat S₁.symm S₂.symm).hom ≫ μ.inv ▷ z := by
  have e : S = whiskerRightIso μ z ≪≫ sqVPaste S₁ S₂ := Iso.ext (by simpa [LegsComm] using hS.symm)
  simp [e, sqVPaste, pasteNat]

/-- The inverse of two squares side by side. -/
theorem core_pasteNat_symm {f : a ⟶ b} {g : b ⟶ c} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    {t : a' ⟶ b'} {t' : b' ⟶ c'} {S : x ≫ t ≫ t' ≅ (f ≫ g) ≫ z} {S₁ : x ≫ t ≅ f ≫ y}
    {S₂ : y ≫ t' ≅ g ≫ z} (hS : S = pasteNat S₁ S₂) {T : g ≫ z ≅ y ≫ t'} (hT : T = S₂.symm) :
    S.symm.hom = (α_ _ _ _).hom ≫ f ◁ T.hom ≫ (α_ _ _ _).inv ≫ S₁.inv ▷ t' ≫ (α_ _ _ _).hom := by
  simp [hS, hT, pasteNat]

/-- A cell that removes identities and undoes a reading reads as unitors. -/
theorem core_reads_passSplit {f f' : a ⟶ b} {g g' : b ⟶ c} (i : f' ≅ f) (j : g' ≅ g) {j₀ : g ≅ g}
    (hj : j₀ = Iso.refl g) :
    Reads ((λ_ ((f ≫ g) ≫ 𝟙 c) ≪≫ ρ_ (f ≫ g)) ≪≫ (readComp i (λ_ g' ≪≫ j)).symm).hom
      (readComp (Iso.refl (𝟙 a)) (readComp (Iso.refl (f ≫ g)) (Iso.refl (𝟙 c))))
      (readComp (i ≪≫ Iso.refl f) (readComp (Iso.refl (𝟙 b)) (j ≪≫ j₀))) (passTensorCell f g) := by
  subst hj
  simp [Reads, readComp]

end Plain

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (X : HalfBraided (LinearModuleEnd.monoidal k A))

/-- Passing a composite reads as unitors. -/
theorem reads_passSplit (Y Z : LinearModuleEnd k (evalModule k A)) (m : M) :
    Reads (cellApp k (evalModule k A) (passSplit X Y Z).hom m)
      (readComp (OppEnd.readAssoc k (evalModule k A) (sharpObj X) Y Z m)
        (readComp (Iso.refl _) (OppEnd.readAssoc k (evalModule k A) Y Z (sharpObj X) m)))
      (readComp (OppEnd.readRight k (evalModule k A) (passMap X Y) Z m ≪≫ Iso.refl _)
        (readComp (OppEnd.readAssoc k (evalModule k A) Y (sharpObj X) Z m)
          (OppEnd.readLeft k (evalModule k A) Y (passMap X Z) m ≪≫
            Y.1.toPseudofunctor.map₂Iso (Iso.refl _))))
      (passTensorCell (Y.1.χApp X.obj (Z.1.obj m)) (Y.1.map (Z.1.χApp X.obj m))) :=
  core_reads_passSplit (Q := M) (OppEnd.readRight k (evalModule k A) (passMap X Y) Z m)
    (OppEnd.readLeft k (evalModule k A) Y (passMap X Z) m) (Iso.ext (Y.1.map₂_id _))

/-- **Passing a composite of two module 2-functors is natural in both.** -/
theorem passSplit_naturality {Y Y' Z Z' : LinearModuleEnd k (evalModule k A)} (g : Y ⟶ Y')
    (g' : Z ⟶ Z') :
    let S := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator
    S.tensorHom (S.tensorHom (𝟙 (sharpObj X)) g) g' ◁ (passSplit X Y' Z').hom ≫
        (pasteNat (S.tensorNat (passNat X g) (idNat g'))
          (pasteNat (S.assocNat g (𝟙 (sharpObj X)) g')
            (S.tensorNat (idNat g) (passNat X g')))).hom =
      (pasteNat (S.assocNat (𝟙 (sharpObj X)) g g')
          (pasteNat (passNat X (S.tensorHom g g')) (S.assocNat g g' (𝟙 (sharpObj X))))).hom ≫
        (passSplit X Y Z).hom ▷ S.tensorHom g (S.tensorHom g' (𝟙 (sharpObj X))) := by
  intro S
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  let τ := postTransformation g'.hom Y.1
  let υ := preTransformation Z'.1 g.hom
  exact OppEnd.monoidalityNatural_at k (evalModule k A) (h := fun Y => passMap X Y)
    (fun {_ _} φ => passNat X φ) (R := fun Y Z => passSplit X Y Z) g g' m (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (N := (exchange Y.1 X.obj).naturality (g'.hom.trans.app m))
    (reads_naturality_eq rfl (g'.hom.trans.app m))
    (c := (actionSquare g.hom X.obj (Z'.1.obj m)).symm) (reads_passNat X g (Z'.1.obj m))
    (c' := (actionSquare g'.hom X.obj m).symm) (reads_passNat X g' m)
    (C₀ := (actionSquare (S.tensorHom g g').hom X.obj m).symm)
    (reads_passNat X (S.tensorHom g g') m) (reads_passSplit X Y Z m) (reads_passSplit X Y' Z' m)
    (actionSquare τ X.obj m).symm (core_pasteNat_symm (Q := M)
      (actionSquare_post g'.hom Y.1 X.obj m) (Y.1.toPseudofunctor.mapSquare_symm _))
    (actionSquare υ X.obj m).symm (core_pasteNat_symm (Q := M)
      (actionSquare_pre Z'.1 g.hom X.obj m) rfl)
    (core_inversePaste _ (actionSquare_comp τ υ X.obj m))

end FurtherProofs.EmergentFermions

end
