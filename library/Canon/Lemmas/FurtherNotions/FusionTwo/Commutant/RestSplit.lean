/-
The half-braiding of a restored endofunctor is compatible with composites.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.RestActions
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Pass

/-!
# The half-braiding of a restored endofunctor with composites

The half-braiding of a restored endofunctor with a composite is composed of those with the factors,
up to isomorphisms of module transformations.

* `FurtherNotions.FusionTwo.restSplitApp`: the isomorphisms.
* `FurtherNotions.FusionTwo.restSplitApp_natural`, `FurtherNotions.FusionTwo.restSplitApp_module`: they are
  natural in the object and commute with the action.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory (pasteNat)
open CategoryTheory.Pseudofunctor (OverCell)
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

section Plain

variable {Q : Type u₂} [Category.{v₂} Q] {a b c d : Q}

/-- An isomorphism conjugated back and forth. -/
theorem core_conjugateBack (s : a ≅ b) (t : b ≅ c) (u : d ≅ c) :
    s.symm ≪≫ (s ≪≫ t ≪≫ u.symm) ≪≫ u = t := by
  ext
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

section Squares

variable {X : HalfBraided (OppEnd.monoidal k (evalModule k A))}
  {Y : LinearModuleEnd k (evalModule k A)} (r : RestExchange X Y) (G H : LinearModuleEnd k A)
  (m : M)

/-- The square with a composite is pasted from those with the factors. -/
theorem restSquare_split :
    SquareComm (restSquare r ((OppEnd.monoidal k A).tensorObj G H) m)
      (pasteNat (G.1.toPseudofunctor.mapSquare (restSquare r H m)) (restSquare r G (H.1.obj m)))
      (exchangeSplit (Y.1.comp X.obj.1) G H m).hom
      (exchangeSplit (X.obj.1.comp Y.1) G H m).hom := by
  have h := actionSquare_split (P := Y.1.comp X.obj.1) (Q := X.obj.1.comp Y.1)
    (X.braiding.app Y).hom G H m
  have h₁ := legsComm_restSquare r ((OppEnd.monoidal k A).tensorObj G H) m
  have h₂ := (G.1.toPseudofunctor.mapSquare_legsComm (legsComm_restSquare r H m)).pasteNat
    (legsComm_restSquare r G (H.1.obj m))
  exact SquareComm.of_legsComm_iso (G.1.map₂Iso (H.1.map₂Iso (r m))).symm
    (r (G.1.obj (H.1.obj m))).symm (LegsComm.inv (G.1.map₂Iso (H.1.map₂Iso (r m)))
      (r (G.1.obj (H.1.obj m))) h₁) (LegsComm.inv (G.1.map₂Iso (H.1.map₂Iso (r m)))
      (r (G.1.obj (H.1.obj m))) h₂) h

end Squares

variable (X : HalfBraided (OppEnd.monoidal k (evalModule k A))) (G H : LinearModuleEnd k A)

/-- The square of the half-braiding. -/
theorem invertSquare_exchangedSquare (c : C) (m : M) :
    invertSquare (exchangedSquare ((comm k A).obj c).1 (restBraid X G) m) =
      restSquare (restCross X c) G m := by
  have h := invertSquare_restPass (restCross X c) G m
  rw [← (commutesWithAction_restPass X G).exchangeSquare_hom c m] at h
  exact h

/-- The half-braiding with a composite, at an object. -/
def restSplitApp (m : M) :
    (passWhole (restBraid X ((OppEnd.monoidal k A).tensorObj G H))).hom.trans.app m ≅
      (passFactors (restBraid X G) (restBraid X H)).hom.trans.app m :=
  (λ_ _ ≪≫ ρ_ _) ≪≫ exchangeSplit X.obj.1 G H m ≪≫
    (readComp (OppEnd.readLeft k A G (restBraid X H) m)
      (λ_ _ ≪≫ OppEnd.readRight k A (restBraid X G) H m)).symm

/-- Without identities and tensor products it is the splitting. -/
theorem splitPass_restSplitApp (m : M) :
    splitPass _ _ _ (restSplitApp X G H m) = exchangeSplit X.obj.1 G H m :=
  core_conjugateBack (Q := _ ⟶ _) _ _ _

/-- It makes a module modification. -/
theorem restSplitApp_module (c : C) (m : M) :
    LegsComm (exchangeSquare ((comm k A).obj c).1
        (passWhole (restBraid X ((OppEnd.monoidal k A).tensorObj G H))) m)
      (exchangeSquare ((comm k A).obj c).1 (passFactors (restBraid X G) (restBraid X H)) m)
      (restSplitApp X G H (A.actObj c m)).hom ((A.actBy c).map₂ (restSplitApp X G H m).hom) := by
  have h := restSquare_split (restCross X c) G H m
  rw [exchangeSplit_composite, exchangeSplit_composite, ← invertSquare_exchangedSquare,
    ← invertSquare_exchangedSquare, ← invertSquare_exchangedSquare] at h
  exact (overCell_splitPass_iff ((comm k A).obj c).1 _ _ _ (restSplitApp X G H (A.actObj c m))
    (restSplitApp X G H m)).2 (LegsComm.of_eq
    ((core_passAssociative_iff (D := M) (E := M) (Y := ((comm k A).obj c).1.toPseudofunctor)
    (G := G.1.toPseudofunctor) (F := X.obj.1.toPseudofunctor) _ _ _ _ _ _ _ _ _).2 h)
      (congrArg Iso.hom (splitPass_restSplitApp X G H (A.actObj c m)).symm)
      (congrArg (fun t ↦ (A.actBy c).map₂ (Iso.hom t)) (splitPass_restSplitApp X G H m).symm))

/-- It is natural in the object. -/
theorem restSplitApp_natural {m m' : M} (x : m ⟶ m') :
    SquareComm
      ((passWhole (restBraid X ((OppEnd.monoidal k A).tensorObj G H))).hom.trans.naturality x)
      ((passFactors (restBraid X G) (restBraid X H)).hom.trans.naturality x)
      (restSplitApp X G H m).hom (restSplitApp X G H m').hom := by
  have h : SquareComm
      ((passWhole (restBraid X ((OppEnd.monoidal k A).tensorObj G H))).hom.trans.naturality x)
      ((restBraid X ((OppEnd.monoidal k A).tensorObj G H)).hom.trans.naturality x)
      (λ_ _ ≪≫ ρ_ _).hom (λ_ _ ≪≫ ρ_ _).hom :=
    (SquareComm.leftUnitor_hom (C := M) _).comp (SquareComm.rightUnitor_hom (C := M) _)
  have h' := core_squareComp (d := λ_ _ ≪≫ OppEnd.readRight k A (restBraid X G) H m)
    (d' := λ_ _ ≪≫ OppEnd.readRight k A (restBraid X G) H m')
    (squareComm_readLeft k A G (restBraid X H) x)
      ((SquareComm.leftUnitor_hom (C := M) _).comp
        (squareComm_readRight k A (restBraid X G) H x))
  exact h.comp ((exchangeSplit_naturality X.obj.1 G H x).comp (SquareComm.inv _ _ h'))

end FurtherNotions.FusionTwo

end
