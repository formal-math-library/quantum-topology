import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.FinalOverFibre
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ExtensionOverZero

/-!
# The empty family of objects of the acting infinity-category

In a symmetric monoidal infinity-category the objects over the pointed set `{*}` are final over
the pointed sets.

## Main results

* `InfinityCat.IsCommutativeModule.isFinalOver_algebra_zero`: finality over the pointed sets.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- The objects of the algebra over the pointed set `{*}` are final over the pointed sets. -/
theorem IsCommutativeModule.isFinalOver_algebra_zero {V M : SSet.{u}} {q : V ⟶ NFin.{u}}
    {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (hM : IsCommutativeModule q s r) (v : V _⦋0⦌)
    (hv : q.app _ v = NFin.pt 0) : IsFinalOver q v :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  hM.isSymmetricMonoidal.isCoCartesianFibration.isFinalOver_of_isStronglyFinal_fibre
    (z := (⟨v, (vertex_mem_fibre_iff q _ v).2 hv⟩ : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌))
    fun n σ _ => by
      have := hM.isSymmetricMonoidal.rlp_fibre_zero terminalIsTerminal ∂Δ[n + 1].ι
        (.infer_property _)
      have sq : CommSq σ ∂Δ[n + 1].ι (terminalIsTerminal.from _) (terminal.from _) :=
        ⟨terminal.hom_ext _ _⟩
      exact ⟨sq.lift, sq.fac_left⟩

end InfinityCat
