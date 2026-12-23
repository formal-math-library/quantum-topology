/-
Finitely many tensors span the coinvariants of a family of curves.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.FamilyFunctions
import Canon.Lemmas.FurtherProofs.LevelVacua.Components.Finite

/-!
# Spanning tensors for families of curves

For the integrable modules of one level finitely many tensors span modulo any family which reaches
the monomials up to poles of bounded order, with coefficients in its functions of the parameter.

## Main results

* `LevelVacua.exists_span_module`.
-/

noncomputable section

open scoped TensorProduct
open CFT LieAlgebra LieAlgebra.AffineLaurent FarTopology.ConformalBlocks

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

attribute [local instance] parameterCommRing

variable (D : LevelData) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Finitely many tensors span** modulo a family which reaches the monomials up to poles of
bounded order, with coefficients in its functions of the parameter. -/
theorem exists_span_module {Par : Type*} {R : Subalgebra ℂ (Par → ℂ)} (lab : ι → D.Label)
    {E : Set (seriesFamilies R ι)} {n₀ : ℤ}
    (hE : ∀ i, ∀ k < 0, ∃ c ∈ E, ∀ t j, ∀ n < n₀, (monomialAt i k j - c.1 t j).coeff n = 0) :
    ∃ u : Finset (⨂[ℂ] i, D.module (lab i)),
      relationCurves E (ρ := fun i => D.rep (lab i)) (fun i => D.isSmoothModule_rep (lab i)) ⊔
        Submodule.span R (constCurve R '' (u : Set (⨂[ℂ] i, D.module (lab i)))) = ⊤ := by
  choose V hfg hvV hstab using fun i => D.exists_fg_stable (lab i)
  exact exists_span_modulo_relationCurves (fun i => D.isSmoothModule_rep (lab i)) hfg hstab
    (fun i S hVS hS => eq_top_of_loop_apply_mem D (lab i) S (hVS (hvV i)) hS)
    D.span_nilpotents (fun i x hx k u => D.exists_pow_apply_eq_zero (lab i) hx _ u) hE

end LevelVacua

end
