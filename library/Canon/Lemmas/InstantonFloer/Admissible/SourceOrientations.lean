/-
The orientations of a connection by the operator with the end `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.InstantonFloer.Admissible.CylinderOperator
import Canon.Lemmas.InstantonFloer.Admissible.DetOrientations
import Canon.Lemmas.InstantonFloer.Admissible.DolbeaultEnd
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.DolbeaultTerm
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.SliceOperators

/-!
# The source's orientations of a connection

The source orients a connection `α` by an operator over the cylinder that is `∂̄_α + ∂̄_α*` at `-∞`
and the linearised operator of `α` at `+∞`.  The operator `InstantonFloer.Admissible.endOperator`
has another complex linear end.  Its orientations are the same, on a closed 3-manifold without
singular points and on one with a link as singular set.

## Main results

* `InstantonFloer.Admissible.existsUnique_equiv_dolbeaultEndOperator`: the bijection between the
  orientations.
-/

open scoped ContDiff
open Set InstantonWeb InstantonWeb.Dolbeault FurtherProofs.Orbifold.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

/-- **The orientations of a connection are those of the source.**  The orientations of the
determinant line of `endOperator ξ π L α` correspond to those of the source's operator, which is
`∂̄_α + ∂̄_α*` before the time `-1`, by a homotopy of operators that are complex linear near `-∞`.
The singular set `S` is a link, to which the field `ξ` is tangent, or empty.

The indices of the two operators can differ by an even number.  So the homotopy ends with two
operators far from each other in time, `endOperator ξ π L α` late and a complex linear one early.
A framing `b` of the first and a complex framing `c` of the second, one after the other, frame the
end of the homotopy.  The orientation given by `b` corresponds to that of a framing `b'` of the
source's operator exactly when the homotopy carries `b'` to this framing with the sign `1`.  Such
framings exist, and the bijection is the same for all of them. -/
theorem existsUnique_equiv_dolbeaultEndOperator {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [Nonempty M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {S : Set M} {A : BifoldAtlas 3 I M S} (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {g : BifoldMetric A} (ξ : UnitField g) {w : Set M}
    (π : Perturbation A univ w) {P : BifoldBundle A} (L : SpinLift P (univ \ (S ∪ w)))
    {α : FrameOneForm A} (hα : P.IsConnection α) :
    (∃ b, IsFraming P (endOperator ξ π L α) b) ∧
    (∃ b', IsFraming P (dolbeaultEndOperator ξ π L α) b') ∧
    (∃ c, IsComplexFraming P (dolbeaultSwitch ξ π L α) (fun u t => ξ.pairI (u t)) c) ∧
    ∃! e : DetOrientation P (endOperator ξ π L α) ≃
        DetOrientation P (dolbeaultEndOperator ξ π L α),
      ∀ o b b' c, o.IsGivenBy b → IsFraming P (dolbeaultEndOperator ξ π L α) b' →
        IsComplexFraming P (dolbeaultSwitch ξ π L α) (fun u t => ξ.pairI (u t)) c →
        ((e o).IsGivenBy b' ↔ IsTransportSign P
          (fun T r => dolbeaultHomotopy ξ π L α (fun t => Real.smoothTransition (-t))
            fun t => Real.smoothTransition (1 - t - r * (T + 1)))
          (fun _ => b') (fun T => (c.transport (shift (-T)) (shift T)).append b) 1) := by
  obtain ⟨hT, R, R', hR, hR', hC, hJ⟩ := exists_dolbeaultTerm ξ ho hA hα
  have h1 := isPathOperator_of_slices ho hA hα (E := fun u t =>
    restrictPair (cylinderOperator g ξ.toFun (fun _ => α) u t)) hC
      fun u hu t => restrictPair_cylinderOperator ξ hu _ t
  have h2 : IsSliceOperator g ho hA hα _ := ⟨hT, R, R', hR, hR', h1⟩
  have h3 := fun u hu => apply_pairI ho hA hα ξ hR h1 hJ (u := u) hu
  obtain ⟨b, hb⟩ := exists_isFraming_endOperator ho hA ξ hα (π := π) (L := L)
  have h4 := existsUnique_equiv_detOrientation_endOperator ξ π L h2 h3
    (F := dolbeaultHomotopy ξ π L α) fun _ _ _ _ => rfl
  obtain ⟨b', hb'⟩ := (h4.choose (Quot.mk _ ⟨b, hb⟩)).exists_isGivenBy
  exact ⟨⟨b, hb⟩, ⟨b', hb'.1⟩, exists_isComplexFraming_switch ξ π L h2 h3 fun _ _ _ _ => rfl, h4⟩

end InstantonFloer.Admissible
