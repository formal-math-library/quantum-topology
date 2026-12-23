/-
What the assembly uses of the notions of field theories.
-/
import Canon.AlgebraicGeometry.Hamiltonian.FieldTheory

/-!
# Field theories, unfolded

## Main results

* `GarsideBaxter.MooreTachikawa.isCapValue_iff`: what the value of the disc says.
* `HamiltonianAlgebra.IsReducedFieldTheory.of_imp`: duality may be forgotten.
* `HamiltonianAlgebra.IsReducedFieldTheory.isCotangentAlong_tube`: what duality says.
* `GarsideBaxter.MooreTachikawa.nonempty_homeomorph_disc`: the standard disc is a closed disc.
-/

noncomputable section

open CategoryTheory BordismB

/-- The only end of a bordism from the empty manifold to the circle. -/
def BordismB.discBoundary :
    Unit ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ⊕
      ConnectedComponents circle.carrier :=
  haveI := isEmpty_components_empty 1
  circleComponent.trans (Equiv.emptySum _ _).symm

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup}
  {Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) →
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G}
  {U : HamiltonianAlgebra fun _ : Unit ↦ G} {dual : Prop}

/-- A theory that respects duality is one for which this is not asked. -/
theorem _root_.HamiltonianAlgebra.IsReducedFieldTheory.of_imp {dual' : Prop}
    (hZ : HamiltonianAlgebra.IsReducedFieldTheory Z dual) (h : dual' → dual) :
    HamiltonianAlgebra.IsReducedFieldTheory Z dual' :=
  ⟨⟨hZ.1.1, hZ.1.2.1, hZ.1.2.2.1, hZ.1.2.2.2.1, fun hd ↦ hZ.1.2.2.2.2 (h hd)⟩, hZ.2⟩

/-- A theory that respects duality sends the tube with both circles incoming to `T*G`. -/
theorem _root_.HamiltonianAlgebra.IsReducedFieldTheory.isCotangentAlong_tube
    (hZ : HamiltonianAlgebra.IsReducedFieldTheory Z True) :
    (Z (Hom.mk pants ≫ Hom.mk BordismB.cap)).IsCotangentAlong tubeEnds :=
  HamiltonianAlgebra.isCotangentValue_iff.1 (hZ.1.2.2.2.2 trivial)

/-- The value of the disc out of the circle, as an isomorphism. -/
theorem isCapValue_iff : HamiltonianAlgebra.IsCapValue Z U ↔
    U.Isomorphic ((Z (Hom.mk BordismB.cap)).reindex capEnd) := by
  unfold HamiltonianAlgebra.IsCapValue HamiltonianAlgebra.IsIsomorphicAlong
  exact Iff.rfl

/-- The standard disc is a closed disc. -/
theorem nonempty_homeomorph_disc :
    Nonempty (BordismB.disc.carrier ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨ι, hι⟩ := Classical.choose_spec exists_isStandardDisc
  exact ⟨Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.ofInjective ι hι.1.1).trans (Equiv.setCongr hι.2.1))
    (hι.1.2.1.continuous.subtype_mk fun x ↦ hι.2.1 ▸ Set.mem_range_self x)⟩

end GarsideBaxter.MooreTachikawa
