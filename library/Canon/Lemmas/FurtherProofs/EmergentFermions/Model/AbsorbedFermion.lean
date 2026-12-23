import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Datum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.AbsorbingCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.LineAction

/-!
# The cells of the fermion

In the delooping over a fermion, the fermion is an endomorphism of every object. Over an object with
a half-braiding it has cells: it passes another object with the sign of the mark of that object.

## Main definitions and results

* `FurtherProofs.EmergentFermions.FermionDelooping.loopCell`: the cells of the fermion.
* `FurtherProofs.EmergentFermions.LineCrossing.absorb_zero`: absorption of the line of zero.
-/

universe w v u

open CategoryTheory MonoidalCategory HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M} (P : LineCrossing F)

namespace LineCrossing

/-- An object of charge one absorbs the line of zero by the unitor. -/
theorem absorb_zero {σ : M} (hσ : F.HasCharge 1 σ) :
    (P.absorb hσ 0).hom = σ ◁ F.unit.inv ≫ (ρ_ σ).hom := by
  have h : (root (-lift 0) : ℂ) = 1 := by simp [lift, root_zero]
  simp [absorb, P.cross_zero, h, ← BraidedCategory.braiding_naturality_right_assoc]

end LineCrossing

namespace FermionDelooping

open StepDelooping

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] {K : Type w} [Group K]
  {c : CentralInvolution K} {x : AssociatorCochain c} {u : K} {b : K → ZMod 2}

/-- The cells of the fermion with given signs. -/
noncomputable def loopCell (hu : x.IsTrivialAt u) (b : K → ZMod 2) :
    CellOver (tensorAssociator P x) (strictCells P hu).app (strictCells P hu).app
      (loop F (⟨u⟩ : FermionDelooping F c)) := fun k =>
  homIso (MonoidalCategory.whiskerRightIso (ρ_ (F.line 1)) (𝟙_ M) ≪≫ ρ_ (F.line 1) ≪≫
    scaleIso (root (2 * (2 * lift (b k.elt)))) (Iso.refl (F.line 1)) ≪≫ (λ_ (F.line 1)).symm ≪≫
      (λ_ (𝟙_ M ⊗ F.line 1)).symm)

end FermionDelooping

end FurtherProofs.EmergentFermions
