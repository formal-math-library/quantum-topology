import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Step

/-!
# Finite cohomology passes to Hopf subalgebras

For an injective homomorphism `j : K → H` of finite-dimensional Hopf algebras `H` is projective
over `K`, so `Ext_K(k, V)` is `Ext_H(k, Hom_K(H, V))`, compatibly with the restriction of classes.

## Main statements

* `GarsideBaxter.FiniteGeneration.isFiniteOver_comap_of_forall`: finiteness over restricted
  classes.
* `GarsideBaxter.FiniteGeneration.HasFiniteCohomology.of_injective`: finite cohomology.
-/

noncomputable section

universe u v

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] (j : K →ₐc[k] H)

/-- **Finiteness over the restricted classes.** -/
theorem isFiniteOver_comap_of_forall (hj : Function.Injective j) {ι : Type v}
    (χ : ι → EvenClass k H) (hχ : ∀ V : ModuleCat.{u} H, FiniteDimensional k V → IsFiniteOver χ V)
    (V : ModuleCat.{u} K) [FiniteDimensional k V] :
    IsFiniteOver (fun i => (χ i).comap j) V := by
  have := projective_restrictScalars_of_injective j hj (ModuleCat.of H H)
  exact isFiniteOver_comap_of_acyclic j χ
    (hχ _ (finiteDimensional_coextendScalars j V))
    fun n x => Ext.eq_zero_of_projective x

/-- **Finite cohomology passes to the smaller algebra of an injective homomorphism.** -/
theorem HasFiniteCohomology.of_injective (hj : Function.Injective j)
    (h : HasFiniteCohomology k H) : HasFiniteCohomology k K := by
  obtain ⟨n, χ, hχ⟩ := h
  exact ⟨n, fun i => (χ i).comap j, fun V hV => isFiniteOver_comap_of_forall j hj χ hχ V⟩

end GarsideBaxter.FiniteGeneration
