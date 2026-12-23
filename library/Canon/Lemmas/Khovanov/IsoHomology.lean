import Canon.Khovanov.Homology
import Canon.Diagram.Reidemeister
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.IsoInvariance

/-!
# Khovanov homology does not depend on the labelling of the diagram

A diagram code names the crossings of a diagram and, at each crossing, the four ends of arcs.
Two codes of the same diagram differ by a relabelling (`Diagram.PD.Iso`).  This file shows that
the Khovanov homology of a planar code, of its bracket and with the shifts of an orientation, is
the same for all codes of the diagram, in every bidegree.

## Main results

* `KhovanovB.EnhancedState.isoEquiv`: the bijection of enhanced states under a relabelling, with
  its labels.
* `KhovanovB.bracketHomologyEquivOfIso`: the equivalence of the homologies of the brackets.
* `KhovanovB.nonempty_bracketHomologyEquiv_of_iso`: the same for `Diagram.PD.Iso`.
* `KhovanovB.nonempty_homologyEquiv_of_isoCarrying`: the same with the shifts of two orientations
  that correspond under the relabelling (`Diagram.PD.IsoCarrying`).
-/

namespace KhovanovB

open Diagram

universe u

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- The bijection between the enhanced states of a diagram code and those of a relabelling of
it: the state and the labels of the circles are carried along the relabelling. -/
noncomputable def EnhancedState.isoEquiv (h : D.IsIsoVia D' e r) :
    EnhancedState D ≃ EnhancedState D' :=
  (EnhancedState.equivSigma D).trans
    ((PlanarCube.isoEquiv h).trans (EnhancedState.equivSigma D').symm)

/-- The bijection of enhanced states under a relabelling respects the labels: the circle through
the image of an arc is labelled as the circle through the arc. -/
theorem EnhancedState.isoEquiv_label (h : D.IsIsoVia D' e r) (x : EnhancedState D) (p : D.Edge) :
    (EnhancedState.isoEquiv h x).label
        (D'.circleOf (EnhancedState.isoEquiv h x).state (h.edgeMap p)) =
      x.label (D.circleOf x.state p) :=
  PlanarCube.isoEquiv_snd h (EnhancedState.equivSigma D x) p

/-- **Khovanov homology of the bracket does not depend on the labelling of the diagram.**  For a
planar code `D` and a relabelling `D'` of it, the homologies of the brackets of `D'` and `D` in
each height and degree are linearly equivalent. -/
noncomputable def bracketHomologyEquivOfIso (R : Type u) [CommRing R] (h : D.IsIsoVia D' e r)
    (hD : D.IsPlanar) {i j i' j' : ℤ} (hi : i' = i) (hj : j' = j) :
    bracketHomology R D' i' j' ≃ₗ[R] bracketHomology R D i j :=
  PlanarCube.isoPieceHomologyEquiv h hD (EnhancedState.equivSigma D)
    (EnhancedState.equivSigma D') (EnhancedState.isoEquiv h)
    (fun x => by simp [EnhancedState.isoEquiv])
    (differential R D) (differential R D')
    (fun f y => Finset.sum_congr rfl fun x _ => by
      rw [← incidence_eq_planarCube hD]
      rfl)
    (fun f y => Finset.sum_congr rfl fun x _ => by
      rw [← incidence_eq_planarCube (h.isPlanar_iff.1 hD)]
      rfl)
    i j (i - 1) j (bracketPiece R D (i - 1) j) (bracketPiece R D i j)
    (bracketPiece R D' (i' - 1) j') (bracketPiece R D' i' j')
    (fun f => Iff.rfl.trans (forall_congr' fun x => by
      rw [← height_eq_cube, ← qDegree_eq_cube]))
    (fun f => Iff.rfl.trans (forall_congr' fun x => by
      rw [← height_eq_cube, ← qDegree_eq_cube]))
    (fun f => by
      subst hi hj
      exact Iff.rfl.trans (forall_congr' fun x => by
        rw [← height_eq_cube, ← qDegree_eq_cube]))
    (fun f => by
      subst hi hj
      exact Iff.rfl.trans (forall_congr' fun x => by
        rw [← height_eq_cube, ← qDegree_eq_cube]))

/-- The homologies of the brackets of two planar codes of the same diagram are linearly
equivalent, in each height and degree. -/
theorem nonempty_bracketHomologyEquiv_of_iso (R : Type u) [CommRing R] (h : D.Iso D')
    (hD : D.IsPlanar) (i j : ℤ) :
    Nonempty (bracketHomology R D' i j ≃ₗ[R] bracketHomology R D i j) := by
  obtain ⟨e, r, h'⟩ := (PD.iso_iff D D').1 h
  exact ⟨bracketHomologyEquivOfIso R h' hD rfl rfl⟩

/-- For two planar codes of the same diagram whose orientations correspond under the relabelling
on all darts, the Khovanov homologies are linearly equivalent in every bidegree.  The directions
of the components without crossings play no role. -/
theorem nonempty_homologyEquiv_of_isoCarrying (R : Type u) [CommRing R] {o : D.Orientation}
    {o' : D'.Orientation} (h : PD.IsoCarrying D D' o.out o'.out) (hD : D.IsPlanar) (i j : ℤ) :
    Nonempty (homology R D' o' i j ≃ₗ[R] homology R D o i j) := by
  obtain ⟨hl, e, r, he, ho, hdir⟩ := h
  have h' : D.IsIsoVia D' e r := ⟨hl, he, ho⟩
  have hout : ∀ d', o'.out d' = (h'.mapOrientation o).out d' := by
    intro d'
    obtain ⟨⟨c, k⟩, rfl⟩ := h'.dartEquiv.surjective d'
    rw [h'.mapOrientation_out, PD.IsIsoVia.dartEquiv_apply]
    exact hdir c k
  have hsign : ∀ c', D'.sign o' c' = D'.sign (h'.mapOrientation o) c' := by
    intro c'
    unfold PD.sign
    rw [hout, hout]
  have hcard : ∀ ε : ℤ, (Finset.univ.filter fun c' => D'.sign o' c' = ε).card =
      (Finset.univ.filter fun c => D.sign o c = ε).card := by
    intro ε
    rw [← h'.card_filter_sign o ε]
    congr 1
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsign]
  exact ⟨bracketHomologyEquivOfIso R h' hD (by rw [hcard]) (by rw [hcard, hcard])⟩

end KhovanovB
