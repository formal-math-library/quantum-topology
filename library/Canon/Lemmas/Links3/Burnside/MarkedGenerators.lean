/-
The reduced Khovanov functors of a link diagram with a marked arc.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Lemmas.Burnside.CubeEdgeClosed
import Canon.Lemmas.Khovanov.BurnsideExists
import Canon.Lemmas.Khovanov.MarkedPointModTwo
import Canon.Published3.Burnside.Subfunctor

/-!
# The reduced Khovanov functors

Let `F` be a Khovanov functor of a link diagram with a marked arc.  The generators that label the
circle through the marked arc by `x₊` form a subfunctor of `F`, and those that label it by `x₋` the
quotient.

## Main results

* `Published3.BurnsideFunctor.isDownwardClosed_marked`,
  `Published3.BurnsideFunctor.exists_isDownwardClosed_marked`: the generators with `x₊` at the
  marked arc are downward closed.
-/

namespace Published3.BurnsideFunctor

open CategoryTheory Diagram KhovanovB

variable {D : PD} {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}

/-- **The reduced Khovanov functors.**  Let the sets of `F` be sets of Khovanov generators, and let
its correspondences along the edges of the cube be those of the Khovanov differential.  Then the
generators that label the circle through the arc `p` by `x₊` are downward closed. -/
theorem isDownwardClosed_marked
    (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l})
    (h : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩)
        (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
        Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
          if differentialCoeff D ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩ = 0 then 0
          else 1) (p : D.Edge) :
    IsDownwardClosed (elementsIn F fun v =>
      {x | (e v.vertex x).1 (D.circleOf v.vertex p) = false}) :=
  isDownwardClosed_elementsIn_iff.2 fun _ _ f a ha =>
    Burnside.Cube.target_mem_of_edges (P := fun _ => Set.univ)
      (Q := fun v => {x | (e v.vertex x).1 (D.circleOf v.vertex p) = false})
      (fun _ => Set.subset_univ _) (fun _ _ _ _ _ => trivial)
      (fun _ _ hc g t ht _ => Bool.eq_false_of_not_eq_true fun hx =>
        incidence_ne_zero_of_edges h hc rfl g t (incidence_marked_eq_zero D.isPlanar p _ _ hx ht))
      f a ha trivial

/-- A Khovanov functor of a diagram with a marked arc `p` has bijections with the Khovanov
generators under which the generators with the label `x₊` at `p` are downward closed. -/
theorem exists_isDownwardClosed_marked {o : D.Orientation} {J : Set ℤ}
    (hF : IsBurnsideFunctor D o J F) (p : D.Edge) :
    ∃ e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
        {l : D.Circle s → Bool //
          (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J},
      IsDownwardClosed (elementsIn F fun v =>
        {x | (e v.vertex x).1 (D.circleOf v.vertex p) = false}) := by
  obtain ⟨e, h, -⟩ := hF
  exact ⟨e, isDownwardClosed_marked e h p⟩

end Published3.BurnsideFunctor
