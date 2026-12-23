/-
The connecting map of a short exact sequence of complexes of modules, on representatives.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The connecting map on representatives

For a short exact sequence `0 → X₁ → X₂ → X₃ → 0` of complexes of modules over a ring,
`CategoryTheory.ShortComplex.ShortExact.moduleCat_δ_homologyπ` computes the connecting map on the
class of a cycle `z₃` of `X₃`: lift `z₃` to a chain `x₂` of `X₂`, and let `x₁` be the chain of
`X₁` whose image is the boundary `d x₂`; then `x₁` is a cycle and the connecting map sends the
class of `z₃` to the class of `x₁`, with no sign.
-/

universe u

open CategoryTheory

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex (ModuleCat.{u} R) c)}

/-- The connecting map on representatives: if a chain `x₂` of `X₂` lifts the cycle `z₃` of `X₃`
and the chain `x₁` of `X₁` maps to `d x₂`, then `x₁` is (the chain of) a cycle `z₁`, and the
connecting map sends the class of `z₃` to the class of `z₁`. -/
theorem moduleCat_δ_homologyπ (hS : S.ShortExact) (i j : ι) (hij : c.Rel i j)
    (z₃ : S.X₃.cycles i) (x₂ : S.X₂.X i) (x₁ : S.X₁.X j)
    (h₂ : (S.g.f i).hom x₂ = (S.X₃.iCycles i).hom z₃)
    (h₁ : (S.f.f j).hom x₁ = (S.X₂.d i j).hom x₂) :
    ∃ z₁ : S.X₁.cycles j, (S.X₁.iCycles j).hom z₁ = x₁ ∧
      (hS.δ i j hij).hom ((S.X₃.homologyπ i).hom z₃) = (S.X₁.homologyπ j).hom z₁ := by
  have hx₃ : ((forget₂ (ModuleCat.{u} R) Ab).map (S.X₃.d i j))
      ((S.X₃.iCycles i).hom z₃) = 0 := by
    change (S.X₃.d i j).hom ((S.X₃.iCycles i).hom z₃) = 0
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.iCycles_d]
    rfl
  have key := hS.δ_apply i j hij ((S.X₃.iCycles i).hom z₃) hx₃ x₂ h₂ x₁ h₁ (c.next j) rfl
  have hz : S.X₃.cyclesMk ((S.X₃.iCycles i).hom z₃) j (c.next_eq' hij) hx₃ = z₃ :=
    (ModuleCat.mono_iff_injective (S.X₃.iCycles i)).1 inferInstance
      (HomologicalComplex.i_cyclesMk (C := ModuleCat.{u} R) S.X₃ _ _ _ _)
  refine ⟨S.X₁.cyclesMk x₁ (c.next j) rfl (hS.d_eq_zero_of_f_eq_d_apply i j x₂ x₁ h₁ _),
    HomologicalComplex.i_cyclesMk (C := ModuleCat.{u} R) S.X₁ _ _ _ _, ?_⟩
  exact (congrArg (fun z => (hS.δ i j hij).hom ((S.X₃.homologyπ i).hom z)) hz).symm.trans key

end CategoryTheory.ShortComplex.ShortExact
