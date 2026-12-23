/-
Cells that are natural for all 1-morphisms between marked objects.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingSums
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitPasting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Parity

/-!
# Natural cells among all 1-morphisms between marked objects

Let every mark of a restriction have an opposite one. Cells between half-braidings past the marked
objects with all 1-morphisms are natural when they commute with the 1-morphisms of the class and
with the identity between the two marks of the unit.

## Main result

* `FurtherProofs.EmergentFermions.Restriction.cellNatural_full`
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- The identity of an object with two marks. -/
def changeMark {y : M} (s s' : R.Mark y) : (⟨y, s⟩ : R.full.Obj) ⟶ ⟨y, s'⟩ := ⟨𝟙 y, trivial⟩

variable [∀ a b : M, Preadditive (a ⟶ b)] {P : R.Parity} {X X' : HalfBraided R.full.monoidal}
  {s : X.obj ⟶ X'.obj}
  {γ : CellOver R.full.monoidal.toTensorAssociator X.braiding.app X'.braiding.app s}

/-- **Cells that commute with the 1-morphisms of the class and with the identity between the two
marks of the unit are natural.** -/
theorem cellNatural_full {k : Type*} [Field k] [∀ a b : M, Linear k (a ⟶ b)] (hC : MC.IsLinear k)
    {u : R.Mark MC.tensorUnit.unit} (hu : P.Opposite R.unitMark u)
    (hm : CellMonoidal X.braiding.monoidality X'.braiding.monoidality γ)
    (he : ∀ {y z : R.full.Obj} (g : y ⟶ z), R.Mem y.mark z.mark (Hom.hom (R := R.full) g) →
      CellsCommute X.braiding.squares X'.braiding.squares g (γ y) (γ z))
    (h : CellsCommute X.braiding.squares X'.braiding.squares (changeMark R.unitMark u) (γ _)
      (γ _)) : CellNatural X.braiding.squares X'.braiding.squares γ := by
  have h₁ {y : M} {t t' : R.Mark y} (ht : P.Opposite t t') :
      CellsCommute X.braiding.squares X'.braiding.squares (changeMark t t') (γ _) (γ _) := by
    let I := MC.tensorUnit.unit
    let l : (⟨y, t⟩ : R.full.Obj) ⟶ ⟨MC.tensorObj I y, R.tensorMark R.unitMark t⟩ :=
      ⟨MC.tensorUnit.leftUnitor.inv.app y, trivial⟩
    let r : (⟨MC.tensorObj I y, R.tensorMark u t⟩ : R.full.Obj) ⟶ ⟨y, t'⟩ :=
      ⟨MC.tensorUnit.lApp y, trivial⟩
    exact (((he l (R.leftInv_mem t)).comp (h.tensor (cellsCommute_id (γ ⟨y, t⟩)) (hm _ _)
      (hm _ _))).comp (he r (P.mem (P.tensor_left hu t) ht (R.left_mem t)))).of_iso
        (iso (R := R.full) (whiskerRightIso (whiskerLeftIso _ (MC.tensorIdIso I y) ≪≫ ρ_ _) _ ≪≫
          (appEquivalence MC.tensorUnit.leftUnitor y).counit))
  intro y z g
  obtain ⟨t', ht⟩ := P.exists_opposite z.mark
  obtain ⟨f₀, f₁, i₀, p₀, i₁, p₁, h₀, h₁', hs⟩ :=
    P.exists_parts y.mark ht (Hom.hom (R := R.full) g)
  let f : Bool → (y ⟶ z) := Bool.rec ⟨f₀, trivial⟩ ⟨f₁, trivial⟩
  refine CellsCommute.of_sum (R.full.isLinear_monoidal k hC) (g := f)
    (Bool.rec ⟨p₀⟩ ⟨p₁⟩) (Bool.rec ⟨i₀⟩ ⟨i₁⟩) ?_ (Bool.rec ?_ ?_)
  · rw [Fintype.sum_bool, add_comm]
    exact Cell.ext hs
  · exact he ⟨f₀, trivial⟩ h₀
  · let f' : y ⟶ (⟨z.obj, t'⟩ : R.full.Obj) := ⟨f₁, trivial⟩
    exact ((he f' h₁').comp (h₁ (P.symm ht))).of_iso (iso (R := R.full) (ρ_ f₁))

end FurtherProofs.EmergentFermions.Restriction

end
