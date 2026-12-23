import Canon.LanglandsStatement.ExtensionCharacter.RhoIdentification
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CharacterFrame

/-!
# Sections of the line of a character as functions

A section of the line of a character of a split torus is a function on the torus bundle.

## Main results

* `LanglandsStatement.tmul_lineFunction`, `LanglandsStatement.lineFunction_eq`: a section is its
  function times the basis vector.
* `LanglandsStatement.lineFunction_injective`: a section is determined by its function.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands
open scoped TensorProduct

namespace LanglandsStatement

variable {k : Type u} [Field k] {X : Type u} [AddCommGroup X] {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor (SplitTorus.scheme k X) C} {α : X} {U : C.left.Opens}

/-- A section of the line is its function times the basis vector. -/
theorem tmul_lineFunction (s : Γ(F.associatedBundle (FDComod.character k α), U)) :
    (show equivariantSections C.hom F.proj.left F.schemeAct F.schemeAct_proj
        (FDComod.character k α) U from s).1 =
      lineFunction s ⊗ₜ SplitTorus.lineVector (k := k) α := by
  obtain ⟨a, ha⟩ := SplitTorus.exists_eq_tmul_lineVector (k := k) α
    (show equivariantSections C.hom F.proj.left F.schemeAct F.schemeAct_proj
      (FDComod.character k α) U from s).1
  rw [ha]
  refine congrArg (· ⊗ₜ[k] SplitTorus.lineVector (k := k) α) ?_
  exact ((congrArg (TensorProduct.rid k _) ha).trans (one_smul k a)).symm

/-- A section with a given function. -/
theorem lineFunction_eq {s : Γ(F.associatedBundle (FDComod.character k α), U)}
    {a : totalSections C.hom F.proj.left U}
    (h : (show equivariantSections C.hom F.proj.left F.schemeAct F.schemeAct_proj
      (FDComod.character k α) U from s).1 = a ⊗ₜ SplitTorus.lineVector (k := k) α) :
    lineFunction s = a :=
  SplitTorus.tmul_lineVector_injective α ((tmul_lineFunction s).symm.trans h)

/-- A section of the line of a character is determined by its function. -/
theorem lineFunction_injective :
    Function.Injective (lineFunction (M := F) (α := α) (U := U)) := fun s t h =>
  Subtype.ext ((tmul_lineFunction s).trans
    ((congrArg (· ⊗ₜ[k] SplitTorus.lineVector (k := k) α) h).trans (tmul_lineFunction t).symm))

/-- The function of a sum. -/
theorem lineFunction_add (s t : Γ(F.associatedBundle (FDComod.character k α), U)) :
    lineFunction (s + t) = lineFunction s + lineFunction t :=
  map_add (TensorProduct.rid k _) _ _

/-- The function of a zero section. -/
@[simp]
theorem lineFunction_zero :
    lineFunction (0 : Γ(F.associatedBundle (FDComod.character k α), U)) = 0 :=
  map_zero (TensorProduct.rid k _)

/-- The function of a difference. -/
theorem lineFunction_sub (s t : Γ(F.associatedBundle (FDComod.character k α), U)) :
    lineFunction (s - t) = lineFunction s - lineFunction t :=
  eq_sub_of_add_eq ((lineFunction_add _ _).symm.trans (congrArg lineFunction (sub_add_cancel s t)))

/-- The function of a multiple. -/
theorem lineFunction_smul (o : Γ(C.left, U))
    (s : Γ(F.associatedBundle (FDComod.character k α), U)) :
    lineFunction (o • s) = SquareRoot.toTotal C.hom F.proj.left U o * lineFunction s :=
  lineFunction_eq ((congrArg (SquareRoot.toTotal C.hom F.proj.left U o • ·)
    (tmul_lineFunction s)).trans (TensorProduct.smul_tmul' _ _ _))

/-- The function of a restriction. -/
theorem lineFunction_res {V : C.left.Opens} (h : V ≤ U)
    (s : Γ(F.associatedBundle (FDComod.character k α), U)) :
    lineFunction (Scheme.Modules.sectionRes (F.associatedBundle (FDComod.character k α)) h s) =
      totalRes C.hom F.proj.left h (lineFunction s) :=
  lineFunction_eq (congrArg ((totalRes C.hom F.proj.left h).toLinearMap.rTensor _)
    (tmul_lineFunction s))

end LanglandsStatement
