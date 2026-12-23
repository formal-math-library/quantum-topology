/-
The trivialisation of a half-braiding at the unit.
-/
import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Receive
import Canon.Lemmas.HigherFusion.FusionTwo.UnitBraidedFusion

/-!
# The trivialisation of a half-braiding at the unit

By its monoidality at the unit `I`, a half-braiding `h` passes `I` twice as it passes `I` once. As
`h_I` is an equivalence, this comparison determines a trivialisation of `h_I`.

* `FurtherProofs.EmergentFermions.unitLoop`: the comparison.
* `FurtherProofs.EmergentFermions.exists_unitTrivialisation`: the trivialisation.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- The comparison of `h` with a composite that ends with `h`, pasted from a splitting `R`. -/
def loopPaste {Q : Type u} [Bicategory.{w, v} Q] {o p q o₁ q₁ q₂ s₁ s₂ : Q} {r₁ c : o ⟶ p}
    {h : p ⟶ q} {a₁ : o ⟶ o₁} {l₁ : o₁ ⟶ p} {h₂ : o₁ ⟶ q₁} {l₂ : q₁ ⟶ q} {a₂ : q₁ ⟶ q₂}
    {l₃ : q₂ ⟶ q} {f : o ⟶ s₁} {a₃ : s₁ ⟶ s₂} {g : s₂ ⟶ q₂} {l₄ : s₂ ⟶ p} {l₅ : s₁ ⟶ p}
    (eM : r₁ ≅ a₁ ≫ l₁) (N : l₁ ≫ h ≅ h₂ ≫ l₂) (eL : l₂ ≅ a₂ ≫ l₃)
    (R : a₁ ≫ h₂ ≫ a₂ ≅ f ≫ a₃ ≫ g) (L : g ≫ l₃ ≅ l₄ ≫ h) (eL' : l₅ ≅ a₃ ≫ l₄)
    (s : c ≅ f ≫ l₅) : r₁ ≫ h ≅ c ≫ h :=
  Iso.refl _ ≪⊗≫ whiskerRightIso eM h ≪⊗≫ whiskerLeftIso a₁ N ≪⊗≫
    whiskerLeftIso (a₁ ≫ h₂) eL ≪⊗≫ whiskerRightIso R l₃ ≪⊗≫
    whiskerLeftIso (f ≫ a₃) L ≪⊗≫ whiskerLeftIso f (whiskerRightIso eL'.symm h) ≪⊗≫
    whiskerRightIso s.symm h ≪⊗≫ Iso.refl _

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} {a : C}

/-- A half-braiding passes the unit once as it passes it twice. -/
def unitLoop {h : BraidFamily MC.toTensorAssociator a} (n : FamilySquares MC.toTensorAssociator h)
    (R : ∀ x y, MonoidalityCell MC.toTensorAssociator h x y) :
    MC.tensorHom (MC.tensorUnit.rApp a) (𝟙 MC.tensorUnit.unit) ≫ h MC.tensorUnit.unit ≅
      MC.tensorHom (h MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a) (𝟙 MC.tensorUnit.unit) ≫
        h MC.tensorUnit.unit :=
  loopPaste (MC.twoUnitors.mu a MC.tensorUnit.unit) (n (MC.tensorUnit.lApp MC.tensorUnit.unit))
    (MC.twoUnitors.lambda MC.tensorUnit.unit a) (R MC.tensorUnit.unit MC.tensorUnit.unit)
    (MC.tensorUnit.lNat (h MC.tensorUnit.unit)) (MC.twoUnitors.lambda a MC.tensorUnit.unit)
    (rightComp (h MC.tensorUnit.unit) (MC.tensorUnit.lApp a) MC.tensorUnit.unit)

/-- **A half-braiding is trivialised at the unit**, coherently with its monoidality. -/
theorem exists_unitTrivialisation (h : TwoHalfBraiding MC a) :
    ∃ i : h.app MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a ≅ MC.tensorUnit.rApp a,
      unitLoop h.squares h.monoidality ≪≫
        whiskerRightIso ((tensorRightBy MC.toTensorAssociator MC.tensorUnit.unit).map₂Iso i)
          (h.app MC.tensorUnit.unit) = Iso.refl _ := by
  let I := MC.tensorUnit.unit
  obtain ⟨E, hE⟩ := h.isEquivalence I
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ : IsEquivalence (h.app I) :=
    show IsEquivalence (h.braid.app I) from hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
  have := isEquivalence_partialObj_mapFunctor MC (MC.tensorObj a I) a
  let F := ((partialObj MC.tensor I).mapFunctor
    (MC.tensorObj a I) a).asEquivalence.fullyFaithfulFunctor
  let e := unitLoop h.squares h.monoidality
  let j := (whiskerRightIsoEquiv η ε _ _).symm e.symm
  have hj : whiskerRightIso j (h.app I) = e.symm :=
    (whiskerRightIsoEquiv η ε _ _).apply_symm_apply _
  have hi : (tensorRightBy MC.toTensorAssociator I).map₂Iso (F.preimageIso j) = j :=
    Iso.ext (F.map_preimage _)
  exact ⟨F.preimageIso j, (congrArg (e ≪≫ ·) ((congrArg (whiskerRightIso · (h.app I)) hi).trans
    hj)).trans e.self_symm_id⟩

end FurtherProofs.EmergentFermions

end
