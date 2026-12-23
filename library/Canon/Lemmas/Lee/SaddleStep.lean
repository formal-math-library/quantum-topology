/-
The saddle on the canonical classes of Lee homology, in terms of the colours of the arcs.
-/
import Canon.Lemmas.Lee.Saddle
import Canon.Lemmas.Lee.Colour
import Canon.Lemmas.Khovanov.ResolveLiesOn

/-!
# Saddles as steps between numbered diagrams

Let `c` be a crossing of a diagram `D` whose cube of resolutions merges or splits along every
edge.  The saddle map `KhovanovB.leeSaddle D c` goes from the Lee complex of the `0`-smoothing
`D.resolve c false` to that of the `1`-smoothing `D.resolve c true`.  This file describes the map
that it induces on Lee homology in terms of the colours of the arcs:

* `Diagram.PD.saddleCorr D c`: an arc of the `0`-smoothing and an arc of the `1`-smoothing
  correspond when some arc of `D` lies on both;
* `KhovanovB.leeCoordEquiv_leeSaddle_ne_zero_iff`: the entry of the saddle map at two canonical
  classes is nonzero exactly when the two alternating enhanced states give the same colour to
  corresponding arcs;
* `KhovanovB.leeHomologyMap_leeSaddle_mem_leeFiltration`: the saddle map lowers the filtration
  of Lee homology by one.
-/

namespace Diagram.PD

/-- An arc of the `0`-smoothing and an arc of the `1`-smoothing of the crossing `c` correspond
when some arc of `D` lies on both. -/
def saddleCorr (D : PD) (c : D.Crossing) (e₀ : (D.resolve c false).Edge)
    (e₁ : (D.resolve c true).Edge) : Prop :=
  ∃ z : D.Edge, D.LiesOn c false z e₀ ∧ D.LiesOn c true z e₁

end Diagram.PD

namespace KhovanovB

open Diagram

variable {D : PD} {c : D.Crossing}

/-- If the two arcs of the smoothing at `c` carry the same label in the colouring `y` of the
`1`-smoothing, there is a colouring `x` of the `0`-smoothing with the same state whose lift
gives every arc of `D` the label that the lift of `y` gives it. -/
theorem exists_saddle_source (hD : IsMergeSplit D) (y : EnhancedState (D.resolve c true))
    (hy : y.lift.label (D.dartCircle y.lift.state (c, 0)) =
      y.lift.label (D.dartCircle y.lift.state (c, 2))) :
    ∃ x : EnhancedState (D.resolve c false), y.state = x.state ∧ ∀ z : D.Edge,
      x.lift.label (D.circleOf x.lift.state z) = y.lift.label (D.circleOf y.lift.state z) := by
  have hs : Function.update y.lift.state c false c = false := Function.update_self ..
  have he : Function.update (Function.update y.lift.state c false) c true = y.lift.state := by
    rw [Function.update_idem]
    exact Function.update_eq_iff.2 ⟨y.lift_state_self.symm, fun _ _ => rfl⟩
  have hMS := hD (Function.update y.lift.state c false) c hs
  rw [he] at hMS
  have hf := D.circleOf_surjective (Function.update y.lift.state c false)
  let X : EnhancedState D := ⟨Function.update y.lift.state c false, fun C' =>
    y.lift.label (D.circleOf y.lift.state (Function.surjInv hf C'))⟩
  have hX : (X.restrict c false).lift = X := X.lift_restrict hs
  refine ⟨X.restrict c false, ?_, fun z => ?_⟩
  · refine (lift_state_eq_update_iff (X.restrict c false) y).1 ?_
    rw [hX]
    exact he.symm
  · rw [hX]
    exact LeeCube.col_surjInv_of_mergeOrSplit hMS.symm hf (κ := y.lift.label) hy z

/-- If the lifts of two enhanced states of smoothings of `c` give every arc of `D` the same
label and one of them is alternating, so is the other. -/
theorem isAlternating_of_lift_label_eq {e e' : Bool} {x : EnhancedState (D.resolve c e)}
    {y : EnhancedState (D.resolve c e')}
    (h : ∀ z : D.Edge, y.lift.label (D.circleOf y.lift.state z) =
      x.lift.label (D.circleOf x.lift.state z)) (hx : x.IsAlternating) : y.IsAlternating := by
  have key : ∀ d : (D.resolve c e').Dart, y.label ((D.resolve c e').dartCircle y.state d) =
      x.label ((D.resolve c e).dartCircle x.state d) := fun d =>
    (y.lift_label_dartCircle d).symm.trans
      ((h (D.edgeOf (D.resolveDart c e' d))).trans (x.lift_label_dartCircle d))
  intro k heq
  exact hx k ((key (k, 0)).symm.trans (heq.trans (key (k, 2))))

/-- Two alternating enhanced states of the two smoothings of `c` give the same colour to
corresponding arcs exactly when their lifts give every arc of `D` the same label. -/
theorem colourRel_saddleCorr_iff (x : {x : EnhancedState (D.resolve c false) // x.IsAlternating})
    (y : {y : EnhancedState (D.resolve c true) // y.IsAlternating}) :
    ColourRel (D.saddleCorr c) x y ↔ ∀ z : D.Edge,
      y.1.lift.label (D.circleOf y.1.lift.state z) =
        x.1.lift.label (D.circleOf x.1.lift.state z) := by
  constructor
  · intro h z
    obtain ⟨e₀, h₀⟩ := D.exists_liesOn_resolve c false z
    obtain ⟨e₁, h₁⟩ := D.exists_liesOn_resolve c true z
    rw [y.1.lift_label_of_liesOn h₁, x.1.lift_label_of_liesOn h₀]
    exact (h e₀ e₁ ⟨z, h₀, h₁⟩).symm
  · rintro h e₀ e₁ ⟨z, h₀, h₁⟩
    have h2 := h z
    rw [y.1.lift_label_of_liesOn h₁, x.1.lift_label_of_liesOn h₀] at h2
    exact h2.symm

/-- Two alternating enhanced states of the two smoothings of `c` whose lifts give every arc of
`D` the same label have the same state. -/
theorem state_eq_of_lift_label_eq
    (x : {x : EnhancedState (D.resolve c false) // x.IsAlternating})
    (y : {y : EnhancedState (D.resolve c true) // y.IsAlternating})
    (h : ∀ z : D.Edge, y.1.lift.label (D.circleOf y.1.lift.state z) =
      x.1.lift.label (D.circleOf x.1.lift.state z)) : y.1.state = x.1.state := by
  have key : ∀ d : (D.resolve c true).Dart,
      y.1.colour ((D.resolve c true).edgeOf d) = x.1.colour ((D.resolve c false).edgeOf d) :=
    fun d => (y.1.lift_label_dartCircle d).symm.trans
      ((h (D.edgeOf (D.resolveDart c true d))).trans (x.1.lift_label_dartCircle d))
  funext k
  rw [y.2.state_apply k, x.2.state_apply k, key (k, 1), key (k, 0)]
  rfl

/-- **The saddle on canonical classes.**  The map of Lee homology induced by the saddle map has
a nonzero entry at the canonical classes of `x` and `y` exactly when `x` and `y` give the same
colour to corresponding arcs of the two smoothings. -/
theorem leeCoordEquiv_leeSaddle_ne_zero_iff (hD : IsMergeSplit D)
    (h₀ : (D.resolve c false).IsPlanar) (h₁ : (D.resolve c true).IsPlanar)
    (x : {x : EnhancedState (D.resolve c false) // x.IsAlternating})
    (y : {y : EnhancedState (D.resolve c true) // y.IsAlternating}) :
    leeCoordEquiv h₁ (leeHomologyMap (leeSaddle D c) (leeSaddle_comp_leeDifferential hD)
      (leeCanonical h₀ x)) y ≠ 0 ↔ ColourRel (D.saddleCorr c) x y := by
  rw [leeCoordEquiv_homologyMap_leeCanonical h₀ h₁,
    leeCoord_leeSaddle_leeCanonicalCycle_ne_zero_iff hD, colourRel_saddleCorr_iff]
  exact ⟨fun h => h.2, fun h => ⟨state_eq_of_lift_label_eq x y h, h⟩⟩

/-- **The saddle lowers the filtration of Lee homology by one.**  For orientations of the two
smoothings of `c` that agree on the darts, the map induced by the saddle map carries the `n`-th
term of the filtration of Lee homology into the term `n - 1`. -/
theorem leeHomologyMap_leeSaddle_mem_leeFiltration (hD : IsMergeSplit D)
    (o₀ : (D.resolve c false).Orientation) (o₁ : (D.resolve c true).Orientation)
    (ho : o₁.out = o₀.out) {n : ℤ} {v : LeeHomology (D.resolve c false)}
    (hv : v ∈ leeFiltration (D.resolve c false) o₀ n) :
    leeHomologyMap (leeSaddle D c) (leeSaddle_comp_leeDifferential hD) v ∈
      leeFiltration (D.resolve c true) o₁ (n + -1) :=
  FilteredComplex.homologyMap_mem_inducedFiltration (leeSaddle_comp_leeDifferential hD)
    (fun _ hf => leeSaddle_mem_qFiltration hD o₀ o₁ ho hf) hv

end KhovanovB
