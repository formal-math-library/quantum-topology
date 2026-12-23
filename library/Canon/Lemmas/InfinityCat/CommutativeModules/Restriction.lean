import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionCartesian

/-!
# Restriction of modules exists

Along every edge of commutative algebras of a symmetric monoidal infinity-category modules have a
restriction: a map that keeps underlying objects is one (Lurie, *Higher algebra*,
Corollary 3.4.3.4).

## Main results

* `InfinityCat.KeepsUnderlying.isModuleRestriction`
* `InfinityCat.commutativeModules.exists_isModuleRestriction`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q]
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- **A map of modules that keeps underlying objects is restriction**, because edges with
invertible image in `C` are Cartesian over the algebras. -/
theorem KeepsUnderlying.isModuleRestriction {f : Edge A B}
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    (hR : KeepsUnderlying q f R) : IsModuleRestriction q f R := by
  obtain ⟨h, ha, hp, h₀, h₁, hi⟩ := hR
  refine ⟨Subcomplex.lift h (range_le_fibre _ _ _ hp), ?_, ?_, ?_, fun M ↦
    (isCartesianEdge_iff_isCoCartesianEdge_op _).1
      (commutativeModules.isCartesianEdge_of_isInvertibleEdge_forget q _
        (isInvertibleEdge_of_edge_eq rfl (hi M)))⟩
  · rw [Subcomplex.lift_ι_assoc, ha]
  · rw [Subcomplex.lift_ι, h₀]
  · rw [Subcomplex.lift_ι, h₁]

namespace commutativeModules

/-- Along an edge of algebras some map of modules keeps underlying objects. -/
theorem exists_keepsUnderlying (f : Edge A B) : ∃ R, KeepsUnderlying q f R :=
  have : InnerFibration q := hq.isCoCartesianFibration.1
  MarkedPointed.exists_keepsUnderlying_of_extensions f
    (fun _ hG hGq b _ ↦ MarkedPointed.isColimitOver_outsideCone hG hGq b)
    MarkedPointed.exists_mem_restrictionFamilies

/-- **Restriction along an edge of algebras exists.** -/
theorem exists_isModuleRestriction (f : Edge A B) : ∃ R, IsModuleRestriction q f R :=
  (exists_keepsUnderlying f).imp fun _ ↦ KeepsUnderlying.isModuleRestriction

end commutativeModules

end InfinityCat
