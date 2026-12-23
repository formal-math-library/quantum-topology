import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Bridge
import Canon.FurtherTheorems.PointedHopf.ExtModule

/-!
# Finite modules over the cohomology algebra

When `Ext^•(k, V)` is finite over classes of even degree, it is a finite module over the cohomology
algebra.

## Main statements

* `FurtherTheorems.PointedHopf.ExtModule.finite_of_isFiniteOver`: the finiteness.
-/

noncomputable section

universe u v

open CategoryTheory Abelian GarsideBaxter.FiniteGeneration
open scoped ModuleCat

namespace FurtherTheorems.PointedHopf.ExtModule

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type v} {χ : ι → EvenClass k H}
  {V : ModuleCat.{u} H}

variable (χ V) in
/-- The identity from the module over the polynomial ring to the one over the cohomology
algebra. -/
def ofClasses : GarsideBaxter.FiniteGeneration.ExtModule χ V →+
    ExtModule (Bialgebra.trivialModule k H) V :=
  AddMonoidHom.id _

/-- Scalars of the field act through the cohomology algebra. -/
theorem ofClasses_smul (r : k) (z : GarsideBaxter.FiniteGeneration.ExtModule χ V) :
    ofClasses χ V (r • z) = MulOpposite.op
      (ExtAlgebra.of 0 (r • Ext.mk₀ (𝟙 (Bialgebra.trivialModule k H)))) • ofClasses χ V z := by
  induction z using GarsideBaxter.FiniteGeneration.ExtModule.induction_on with
  | h0 => rw [smul_zero, map_zero, smul_zero]
  | hadd x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | hof n x =>
    rw [← map_smul]
    refine Eq.trans ?_ (comp_of_of (r • Ext.mk₀ (𝟙 (Bialgebra.trivialModule k H))) x).symm
    rw [of_comp_congr _ _ rfl (zero_add n), Ext.smul_comp, Ext.mk₀_id_comp]
    rfl

/-- The variables act as their classes. -/
theorem ofClasses_X_smul (i : ι) (z : GarsideBaxter.FiniteGeneration.ExtModule χ V) :
    ofClasses χ V ((MvPolynomial.X i : MvPolynomial ι k) • z) =
      MulOpposite.op (χ i).element • ofClasses χ V z := by
  induction z using GarsideBaxter.FiniteGeneration.ExtModule.induction_on with
  | h0 => rw [smul_zero, map_zero, smul_zero]
  | hadd x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | hof n x =>
    rw [GarsideBaxter.FiniteGeneration.ExtModule.X_smul_of]
    exact (comp_of_of (χ i).cls x).symm

/-- A module that is finite over classes of even degree is finite over the cohomology algebra. -/
theorem finite_of_isFiniteOver (h : IsFiniteOver χ V) :
    Module.Finite (Bialgebra.CohomologyAlgebra k H)ᵐᵒᵖ
      (ExtModule (Bialgebra.trivialModule k H) V) := by
  obtain ⟨G, hG⟩ := Module.finite_def.1 h
  have key : ∀ z ∈ Submodule.span (MvPolynomial ι k) (G : Set _), ofClasses χ V z ∈
      Submodule.span (Bialgebra.CohomologyAlgebra k H)ᵐᵒᵖ (ofClasses χ V '' G) := fun z hz => by
    induction hz using GarsideBaxter.FiniteGeneration.ExtModule.span_induction with
    | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r z _ hz => rw [ofClasses_smul]; exact Submodule.smul_mem _ _ hz
    | variable_smul i z _ hz => rw [ofClasses_X_smul]; exact Submodule.smul_mem _ _ hz
  exact Module.finite_def.2 (Submodule.fg_def.2 ⟨_, G.finite_toSet.image (ofClasses χ V),
    eq_top_iff.2 fun x _ => key x (hG.symm ▸ Submodule.mem_top)⟩)

end FurtherTheorems.PointedHopf.ExtModule

end
