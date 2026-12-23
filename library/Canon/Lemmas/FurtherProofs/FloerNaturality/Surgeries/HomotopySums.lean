/-
Sums of morphisms in the homotopy category of complexes with a variable.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.HomotopyCategory
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Extension
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Sums of homotopy classes

The equivariant chain maps between two complexes with a variable, up to homotopy, form a group.

## Main results

* `FurtherProofs.FloerNaturality.homMk_add`: the morphism of a sum.
-/

open CategoryTheory FloerAnalysis FurtherTheory.FloerNaturality

universe u v

namespace FloerAnalysis

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {U δ : Module.End R M} {U' δ' : Module.End R M'} {φ ψ : M →ₗ[R] M'}

/-- Negatives of equivariant chain maps. -/
protected theorem IsEquivariantChainMap.neg (h : IsEquivariantChainMap U δ U' δ' φ) :
    IsEquivariantChainMap U δ U' δ' (-φ) :=
  ⟨by rw [LinearMap.neg_comp, LinearMap.comp_neg, h.1],
    by rw [LinearMap.neg_comp, LinearMap.comp_neg, h.2]⟩

/-- Negatives of homotopic maps. -/
protected theorem AreEquivariantlyHomotopic.neg (h : AreEquivariantlyHomotopic U δ U' δ' φ ψ) :
    AreEquivariantlyHomotopic U δ U' δ' (-φ) (-ψ) := by
  obtain ⟨hφ, hψ, H, hU, hH⟩ := h
  refine ⟨hφ.neg, hψ.neg, -H, by rw [LinearMap.neg_comp, LinearMap.comp_neg, hU], ?_⟩
  rw [LinearMap.neg_comp, LinearMap.comp_neg, ← neg_add, ← hH]
  abel

end FloerAnalysis

namespace FurtherProofs.FloerNaturality

variable {R : Type u} [CommRing R] {C C' : VariableComplex.{u, v} R}

instance : Zero (C ⟶ C') :=
  ⟨VariableComplex.homMk 0 .zero⟩

instance : Add (C ⟶ C') :=
  ⟨Quotient.map₂ (fun φ ψ => ⟨φ.1 + ψ.1, φ.2.add ψ.2⟩)
    fun _ _ (h : AreEquivariantlyHomotopic _ _ _ _ _ _) _ _
      (h' : AreEquivariantlyHomotopic _ _ _ _ _ _) => h.add h'⟩

instance : Neg (C ⟶ C') :=
  ⟨Quotient.map (fun φ => ⟨-φ.1, φ.2.neg⟩)
    fun _ _ (h : AreEquivariantlyHomotopic _ _ _ _ _ _) => h.neg⟩

instance : AddCommGroup (C ⟶ C') where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc φ ψ χ := by
    induction φ, ψ, χ using Quotient.inductionOn₃
    exact congrArg (Quotient.mk _) (Subtype.ext (add_assoc _ _ _))
  zero_add φ := by
    induction φ using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (zero_add _))
  add_zero φ := by
    induction φ using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (add_zero _))
  neg_add_cancel φ := by
    induction φ using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (neg_add_cancel _))
  add_comm φ ψ := by
    induction φ, ψ using Quotient.inductionOn₂
    exact congrArg (Quotient.mk _) (Subtype.ext (add_comm _ _))

instance : Preadditive (VariableComplex.{u, v} R) where
  add_comp _ _ _ φ ψ χ := by
    induction φ, ψ, χ using Quotient.inductionOn₃
    exact congrArg (Quotient.mk _) (Subtype.ext (LinearMap.comp_add _ _ _))
  comp_add _ _ _ φ ψ χ := by
    induction φ, ψ, χ using Quotient.inductionOn₃
    exact congrArg (Quotient.mk _) (Subtype.ext (LinearMap.add_comp _ _ _))

variable {φ ψ : C.carrier →ₗ[R] C'.carrier}

/-- The morphism of a sum. -/
theorem homMk_add
    (h : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ)
    (h' : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential ψ) :
    VariableComplex.homMk (φ + ψ) (h.add h') =
      VariableComplex.homMk φ h + VariableComplex.homMk ψ h' :=
  rfl

end FurtherProofs.FloerNaturality
