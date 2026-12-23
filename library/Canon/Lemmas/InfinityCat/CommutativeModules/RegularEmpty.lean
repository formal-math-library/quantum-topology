import Canon.Lemmas.InfinityCat.CommutativeModules.RegularUnit

/-!
# The algebra in its modules out of the empty set

The algebra `A` in the modules over `A` sends a map of pointed finite sets out of the empty one to
a coCartesian edge, the algebra at the targets being a transport.

See more: Lurie, *Higher algebra*, Theorem 4.5.2.1.

## Main results

* `InfinityCat.commutativeModulesOver.isTransport_regularAlgebra`
* `InfinityCat.commutativeModulesOver.isCoCartesianEdge_regularAlgebra_of_isEmpty`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.commutativeModulesOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- Out of the empty set the algebra in its modules is a transport. -/
theorem isTransport_regularAlgebra [InnerFibration q] (g : ComposableArrows FinPtd.{u} 1)
    (hg : IsEmpty (Fin (g.obj 0).card)) :
    LabelledSemiInert.IsTransport q
      (commutativeModules.edgeFamily q ((regularAlgebra q A).app (op ⦋1⦌) g).1) := by
  refine (commutativeModules.isTransport_toNerve_iff (σ := g)
    (((regularAlgebra q A).app (op ⦋1⦌) g).1) rfl).1 ?_
  rw [show CommutativeModuleSimplex.toNerve ((regularAlgebra q A).app (op ⦋1⦌) g).1 rfl =
      SemiInertOver.target g ≫ algebraSection q A from
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ rfl]
  exact LabelledSemiInert.isTransport_algebraSection A hg

/-- **Out of the empty set the algebra is coCartesian** in the modules over it. -/
theorem isCoCartesianEdge_regularAlgebra_of_isEmpty [InnerFibration q]
    (h : commutativeModules.HasTransports q) (g : ComposableArrows FinPtd.{u} 1)
    (hg : IsEmpty (Fin (g.obj 0).card)) :
    IsCoCartesianEdge (proj q A) ((regularAlgebra q A).app (op ⦋1⦌) g) :=
  IsCoCartesianEdge.of_isPullback (isPullback_proj q A)
    (commutativeModules.isCoCartesianEdge_of_isTransport h _ (isTransport_regularAlgebra A g hg))

end InfinityCat.commutativeModulesOver
