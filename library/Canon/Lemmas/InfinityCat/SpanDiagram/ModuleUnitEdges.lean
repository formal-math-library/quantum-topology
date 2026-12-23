import Canon.Lemmas.InfinityCat.CommutativeModules.RegularEmpty
import Canon.Lemmas.InfinityCat.SpanDiagram.EdgeFactorisation
import Canon.Lemmas.InfinityCat.SpanDiagram.Insertion

/-!
# Modules send units out of the empty tuple to coCartesian edges

A forward edge from the empty tuple into units is an edge of units, so the map to modules over
the units sends it to the edge of the regular algebra out of the empty set, which is coCartesian.

See more: Lurie, *Higher algebra*, Theorem 4.5.2.1.

## Main results

* `InfinityCat.spanDiagramsOver.forward_mk₁_units`
* `InfinityCat.spanDiagramsOver.isCoCartesianEdge_toModules_forward_units`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.spanDiagramsOver

open PointedTuple

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)
  {F : PointedTuple C ⥤ SSet.{u}}
  (hfor : ∀ (n : ℕ) (G : Fin (n + 1) ⥤ PointedTuple C),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ G))
  (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
    SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))

/-- A map from the empty tuple into units is a map of units, and so is its correspondence. -/
theorem forward_mk₁_units {Y : PointedTuple C} [IsEmpty (Fin Y.index.card)] {m : FinPtd.{u + 1}}
    (g : Y ⟶ (PointedTuple.units hone).obj m) :
    forward hfor (n := ⦋1⦌) (ComposableArrows.mk₁ g) =
      (units hone hunits).app (op ⦋1⦌) (ComposableArrows.mk₁ (toFinPtd.map g)) := by
  have hY : Y = (PointedTuple.units hone).obj Y.index := by
    obtain ⟨s, o⟩ := Y
    exact congrArg (PointedTuple.mk s) (funext fun i => isEmptyElim i)
  have hG : ComposableArrows.mk₁ g =
      ComposableArrows.mk₁ (toFinPtd.map g) ⋙ PointedTuple.units hone :=
    ComposableArrows.ext₁ hY rfl <| Hom.ext'
      (funext fun i : Fin Y.index.card => isEmptyElim i) fun i : Fin Y.index.card => isEmptyElim i
  rw [hG]
  exact Subtype.ext (Prod.ext (Subtype.ext rfl) rfl)

variable {T : SSet.{u + 1}} {q : T ⟶ NFin.{u + 1}} (Φ : spanDiagramsOver F toFinPtd ⟶ T)
  (hΦ : Φ ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))
  (hadm : ∀ n (z : (Pairs F).obj n), SpanShape.IsAdmissible F (pushDiagram hone z))
  (hinert : ∀ (x : (spanDiagramsOver F toFinPtd) _⦋0⦌) (p : (Pairs F) _⦋1⦌),
    p.1.1 = (spanDiagramsOver F toFinPtd).σ 0 x →
      NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge q (Φ.app _ ((push hone hadm).app _ p)))
  (hsec : IsOperadMap (𝟙 NFin.{u + 1}) q (units hone hunits ≫ Φ))

/-- **Units out of the empty tuple go to coCartesian edges of modules.** -/
theorem isCoCartesianEdge_toModules_forward_units [InnerFibration q]
    (hq : commutativeModules.HasTransports q) {Y : PointedTuple C} [IsEmpty (Fin Y.index.card)]
    {m : FinPtd.{u + 1}} (g : Y ⟶ (PointedTuple.units hone).obj m) :
    IsCoCartesianEdge (commutativeModulesOver.proj q (algebraOfOperadMap hsec))
      ((toModules hone hunits hadm Φ hΦ hinert hsec).app _
        (forward hfor (n := ⦋1⦌) (ComposableArrows.mk₁ g))) := by
  refine (congrArg (fun z => IsCoCartesianEdge _
    ((toModules hone hunits hadm Φ hΦ hinert hsec).app _ z))
      (forward_mk₁_units hone hfor hunits g)).mpr ?_
  exact (congrArg (fun φ : NFin.{u + 1} ⟶ _ => IsCoCartesianEdge
      (commutativeModulesOver.proj q (algebraOfOperadMap hsec))
      (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (toFinPtd.map g))))
    (units_toModules hone hunits hadm Φ hΦ hinert hsec)).mpr
      (commutativeModulesOver.isCoCartesianEdge_regularAlgebra_of_isEmpty _ hq _
        ‹IsEmpty (Fin Y.index.card)›)

end InfinityCat.spanDiagramsOver

end
