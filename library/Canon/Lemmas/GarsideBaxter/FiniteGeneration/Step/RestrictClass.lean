/-
The restriction of a class out of the trivial module.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Step.Comap
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# The restriction of a class out of the trivial module

A map of bialgebras restricts a class of `Ext(k, W)` to a class of `Ext(k, R W)`.

* `GarsideBaxter.FiniteGeneration.restrictClass`: the restricted class.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

variable {k K H : Type u} [Field k] [Ring K] [HopfAlgebra k K] [Ring H] [HopfAlgebra k H]

/-- A class from the trivial module, restricted along a map of bialgebras. -/
def restrictClass (j : K →ₐc[k] H) {W : ModuleCat.{u} H} {n : ℕ}
    (x : Ext.{u} (Bialgebra.trivialModule k H) W n) :
    Ext.{u} (Bialgebra.trivialModule k K)
      ((ModuleCat.restrictScalars (ringHomOf j)).obj W) n :=
  (Ext.mk₀ (comapTrivialIso j).inv).comp
    (x.mapExactFunctor (ModuleCat.restrictScalars (ringHomOf j))) (zero_add n)

/-- The restriction of a composite. -/
theorem restrictClass_comp (j : K →ₐc[k] H) {W V : ModuleCat.{u} H} {n e m : ℕ}
    (x : Ext.{u} (Bialgebra.trivialModule k H) W n) (φ : Ext.{u} W V e) (h : n + e = m) :
    restrictClass j (x.comp φ h) = (restrictClass j x).comp
      (φ.mapExactFunctor (ModuleCat.restrictScalars (ringHomOf j))) h := by
  rw [restrictClass, restrictClass, Ext.mapExactFunctor_comp,
    Ext.comp_assoc _ _ _ (zero_add n) h (by omega)]

end GarsideBaxter.FiniteGeneration

end
