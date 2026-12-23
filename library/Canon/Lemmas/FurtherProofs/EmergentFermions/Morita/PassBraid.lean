/-
Half-braided endofunctors pass the module 2-functors over the endofunctors naturally.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.BraidLaws
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.BiadjointDual
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassTransformation

/-!
# Passing module 2-functors over the endofunctors naturally

A half-braided endofunctor of a module 2-category passes every module 2-functor over the evaluation
action of the endofunctors. This is natural in the module 2-functor: the cell of a module
transformation is its square with the half-braided endofunctor, so that the laws are those of the
squares.

* `FurtherProofs.EmergentFermions.actionSquare_id`: the square of an identity.
* `FurtherProofs.EmergentFermions.passBraid`: the passings as a transformation.
* `FurtherProofs.EmergentFermions.passBraid_isPseudonaturalEquivalence`: its components are
  equivalences.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (modification_ext)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b : Q}

/-- The comparison of an identity as a square. -/
theorem core_actionSquareId (h : a ⟶ b) {i : a ⟶ a} (e : i ≅ 𝟙 a) (e' : i ≫ 𝟙 a ≅ 𝟙 a)
    (he : e'.hom = (ρ_ i).hom ≫ e.hom) :
    whiskerRightIso (ρ_ i).symm h ≪≫ (ρ_ h ≪≫ (λ_ h).symm ≪≫ whiskerRightIso e'.symm h).symm =
      whiskerRightIso e h ≪≫ λ_ h ≪≫ (ρ_ h).symm := by
  ext
  simp [he]

/-- The square of an identity, as the law at an identity. -/
theorem core_squareIdLaw {h : a ⟶ b} {i : a ⟶ a} (e : i ≅ 𝟙 a) {s : i ≫ h ⟶ h ≫ 𝟙 b}
    (hs : s = (whiskerRightIso e h ≪≫ λ_ h ≪≫ (ρ_ h).symm).hom) :
    s ≫ h ◁ 𝟙 (𝟙 b) = e.hom ▷ h ≫ (λ_ h).hom ≫ (ρ_ h).inv := by
  simp [hs]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- The square of an identity is a unitor. -/
theorem actionSquare_id (P : ModuleTwoFunctor (evalModule k A) (evalModule k A))
    (G : LinearModuleEnd k A) (m : M) :
    actionSquare (𝟙 P) G m =
      whiskerRightIso (G.1.mapId (P.obj m)) (P.χApp G m) ≪≫ λ_ _ ≪≫ (ρ_ _).symm :=
  core_actionSquareId (Q := M) (P.χApp G m) (G.1.mapId (P.obj m))
    ((evalModule k A).actIdIso G (P.obj m)) rfl

variable (X : HalfBraided (LinearModuleEnd.monoidal k A))

/-- **A half-braided endofunctor passes the module 2-functors over the endofunctors naturally.** -/
def passBraid : tensorLeftBy (OppEnd.monoidal k (evalModule k A)).toTensorAssociator (sharpObj X) ⟶
    tensorRightBy (OppEnd.monoidal k (evalModule k A)).toTensorAssociator (sharpObj X) where
  app Y := passMap X Y
  naturality φ := passNat X φ
  naturality_naturality {Y Y' φ φ'} δ := by
    refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
    exact core_braid_natural (reads_passNat X φ m) (reads_passNat X φ' m)
      (OppEnd.reads_leftMap₂ k _ δ _ m) (OppEnd.reads_rightMap₂ k _ δ _ m)
      ((isModuleModification_iff δ.hom.1).1 δ.hom.2 X.obj m)
  naturality_id Y := by
    refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
    exact core_braid_id (reads_passNat X (𝟙 Y) m) (algTensorIdCell k _ (sharpObj X) Y m)
      ((algTensorIdCell' k _ (sharpObj X) Y m).trans (Category.comp_id _).symm)
      (core_squareIdLaw _ (congrArg Iso.hom (actionSquare_id Y.1 X.obj m)))
  naturality_comp {Y Y' Y''} φ φ' := by
    refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
    exact core_braid_comp (reads_passNat X φ m) (reads_passNat X φ' m)
      (reads_passNat X (φ ≫ φ') m) (OppEnd.reads_leftComp k _ _ φ φ' m)
      (OppEnd.reads_rightComp k _ φ φ' _ m) (actionSquare_comp φ.hom φ'.hom X.obj m).symm

/-- The passings are equivalences. -/
theorem passBraid_isPseudonaturalEquivalence : (passBraid X).IsPseudonaturalEquivalence :=
  fun Y => by
    obtain ⟨g, ⟨u⟩, ⟨c⟩⟩ := LinearModuleEnd.isEquivalence_of_app (passMap X Y) fun m => by
      obtain ⟨E, hE⟩ := Y.1.χ_isEquivalence (X.obj, m)
      have hE' : E.hom = Y.1.χApp X.obj m := hE
      exact ⟨E.inv, ⟨E.unit ≪≫ eqToIso (congrArg (· ≫ E.inv) hE')⟩,
        ⟨eqToIso (congrArg (E.inv ≫ ·) hE'.symm) ≪≫ E.counit⟩⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit u c, rfl⟩

end FurtherProofs.EmergentFermions

end
