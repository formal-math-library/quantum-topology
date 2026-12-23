import Canon.LanglandsStatement.ExponentialCrystal
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedClasses

/-!
# The reduced class of a cycle, written out

The class of a cycle at a dg point of a de Rham prestack is its class in `π₀`, reduced and carried
to the algebra of the point.

## Main results

* `LanglandsStatement.reducedClass_heq_mk`
* `LanglandsStatement.surjective_reducedClass`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry CommDGAlgCat Opposite Simplicial SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An element transported along an equality of algebras is itself. -/
theorem heq_eqToHom_apply {P Q : CommAlgCat.{u} k} (h : P = Q) (z : P) :
    HEq ((eqToHom h).hom z) z := by
  subst h
  rfl

end DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k]

/-- The reduced class of a cycle is its class in `π₀`, reduced. -/
theorem reducedClass_heq_mk {X : ClassicalPrestack k}
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (a : zeroCycles (simplexAlgebra y.1.2 0).1) :
    HEq (reducedClass y a) (Ideal.Quotient.mk (nilradical _) (piZeroClass y.1.2 0 a)) := by
  suffices h : ∀ c, c = reducedClass y →
      HEq (c a) (Ideal.Quotient.mk (nilradical _) (piZeroClass y.1.2 0 a)) from h _ rfl
  intro c hc
  delta reducedClass at hc
  subst hc
  exact heq_eqToHom_apply _ _

/-- Every element of the algebra of the point is the reduced class of a cycle. -/
theorem surjective_reducedClass {X : ClassicalPrestack k}
    (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌) :
    Function.Surjective (reducedClass y) := by
  intro c
  have hx : (CommAlgCat.nilradicalReduction k).obj
      ((animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0) =
      X.p.obj ((y.1.1.1.1 : ComposableArrows X.obj 0).obj 0) := by
    rw [show (toAnimated k).app _ y.1.2 = y.1.1.1.2 from y.2.symm]
    exact (congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0) y.1.1.2).symm
  obtain ⟨z, hz⟩ : ∃ z : (CommAlgCat.nilradicalReduction k).obj
      ((animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0), HEq z c :=
    ⟨cast (congrArg (fun A : CommAlgCat.{u} k => (A : Type u)) hx.symm) c, cast_heq _ _⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, rfl⟩ := surjective_piZeroClass y.1.2 0 z
  exact ⟨a, eq_of_heq ((reducedClass_heq_mk y a).trans hz)⟩

end LanglandsStatement

end
