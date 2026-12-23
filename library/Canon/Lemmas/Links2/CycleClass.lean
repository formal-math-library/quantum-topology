import Canon.Lemmas.Links2.AugmentedComplex
import Canon.Lemmas.SingularHomology.CycleClass

/-!
# Classes of cycles of an augmented complex

The class of a cycle `x` of a chain complex of modules is `AlgebraicTopology.cycleClass R K n x`.
This file relates it to Mathlib's map from the cycles to the homology, and to the comparison of the
homology of an augmented complex with that of the complex.
-/

universe u v

open CategoryTheory AlgebraicTopology

namespace Published2.AugmentedComplex

variable (R : Type v) [CommRing R] {K : ChainComplex (ModuleCat.{max u v} R) ℕ}

/-- The class of an element of the module of cycles is the class of the underlying chain. -/
theorem homologyπ_apply (n : ℕ) (c : K.cycles n) :
    (K.homologyπ n).hom c = cycleClass R K n ((K.iCycles n).hom c) := by
  have hc : IsCycle R K n ((K.iCycles n).hom c) := by
    have h := K.iCycles_d n ((ComplexShape.down ℕ).next n)
    exact congrArg (fun f => f.hom c) h
  rw [cycleClass_of_isCycle R n _ hc]
  exact congrArg _ ((ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
    (iCycles_moduleCatCyclesIso_inv R n _ hc).symm)

variable {M : ModuleCat.{max u v} R} {ε : K.X 0 ⟶ M} (wε : K.d 1 0 ≫ ε = 0)

/-- The comparison of the homology of an augmented complex with that of the complex sends the class
of a cycle `x` to the class of `x`. -/
theorem homologyTo_cycleClass (n : ℕ)
    (x : (ChainComplex.augment K ε wε).X (n + 1))
    (hx : IsCycle R (ChainComplex.augment K ε wε) (n + 1) x) :
    (homologyTo wε n).hom (cycleClass R (ChainComplex.augment K ε wε) (n + 1) x) =
      cycleClass R K n x := by
  let c : (ChainComplex.augment K ε wε).cycles (n + 1) :=
    ((ChainComplex.augment K ε wε).sc (n + 1)).moduleCatCyclesIso.inv.hom ⟨x, hx⟩
  have h₁ := congrArg (fun f => f.hom c) (homologyπ_homologyTo wε n)
  have h₂ := congrArg (fun f => f.hom c) (cyclesTo_iCycles wε n)
  rw [cycleClass_of_isCycle R (n + 1) x hx]
  exact h₁.trans ((homologyπ_apply R n _).trans
    (congrArg _ (h₂.trans (iCycles_moduleCatCyclesIso_inv R (n + 1) x hx))))

end Published2.AugmentedComplex
