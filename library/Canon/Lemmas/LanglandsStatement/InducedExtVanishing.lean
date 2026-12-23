import Canon.Lemmas.CategoryTheory.Abelian.ExtAdjunction
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.TwistExt
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.TwistVanishing
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.Fourier.InductionMono
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian

/-!
# No higher extensions of the structure sheaf by induced negative line bundles

On a smooth separated scheme over a field of characteristic zero with projective chart data, the
D-module induced from `𝒪(-m)` has no extensions of positive degree into `𝒪` for large `m`: they
are the cohomology of `𝒪(m)`.

## Main results

* `LanglandsStatement.exists_forall_subsingleton_ext_induce_negTwist`.
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Abelian DerivedGeometry ClassicalLanglands Opposite

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] (D : ProjectiveChartData X.hom)
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- For all large `m` the module induced from `𝒪(-m)` is Ext-acyclic for the structure sheaf. -/
theorem exists_forall_subsingleton_ext_induce_negTwist :
    ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ j, Subsingleton
      (Ext.{w} ((induceAction X).obj (D.negTwist m)) (structureModule X) (j + 1)) := by
  obtain ⟨m₀, h⟩ := D.exists_forall_openCohomology_twist_eq_zero
  refine ⟨m₀, fun m hm j => ?_⟩
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := preservesMonomorphisms_induceAction X
  refine subsingleton_ext_leftAdjoint (induceActionAdjunction X)
    (fun hS => hS.map_of_exact _) _ j _ ?_
  have hsub : Subsingleton (Ext.{u} (D.negTwist m)
      (Scheme.Modules.functionsModule X.left) (j + 1)) := by
    refine TransitionCocycle.subsingleton_ext_module (D.twistCocycle m) (D.negTwistCocycle m)
      (fun i l => ?_) D.iSup_chart j _ (h m hm j)
    simp only [ProjectiveChartData.negTwistCocycle, ProjectiveChartData.twistCocycle,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  refine subsingleton_of_forall_eq 0 fun α => ?_
  let e : (forgetAction X).obj (structureModule X) ≅ Scheme.Modules.functionsModule X.left :=
    forgetActionStructureModuleIso X
  rw [← α.comp_mk₀_id, ← e.hom_inv_id, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, hsub.elim (α.comp (Ext.mk₀ e.hom) (add_zero _)) 0,
    Ext.zero_comp]

end LanglandsStatement

end
