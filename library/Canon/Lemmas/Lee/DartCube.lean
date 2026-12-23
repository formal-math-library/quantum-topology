/-
Lee's complex of a planar diagram without loops, on the cube of resolutions pointed by darts.
-/
import Canon.Lemmas.Lee.Canonical
import Canon.Lemmas.Khovanov.LeeCubePoints
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Diagram.Pieces

/-!
# Lee's complex on the cube of resolutions pointed by darts

The Lee complex of a planar diagram is the complex of the abstract cube of resolutions whose
points are the arcs of the diagram (`Canon/Lemmas/Lee/Canonical.lean`).  For a diagram without
components without crossings the darts serve as points as well: every circle of every state
passes through a dart.  The file records this cube and the dictionary between the chains of Lee's
complex and the chains of the abstract cube:

* `KhovanovB.leeMatrix_dartCircle`, `KhovanovB.mergeOrSplit_dartCircle`,
  `Diagram.PD.dartCircle_surjective`: the cube pointed by darts;
* `KhovanovB.cubeEquiv`, `KhovanovB.crossingShift`, `KhovanovB.mem_qFiltration_iff_cubeEquiv`,
  `KhovanovB.cubeEquiv_leeDifferential`, `KhovanovB.leeCoord_eq_coord_cubeEquiv`,
  `Khovanov.cubeEquiv_leeCanonicalCycle`: the `q`-filtration, Lee's differential, the canonical
  coordinates and the idempotents on the chains of the cube.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- In a diagram without components without crossings every arc ends at a dart. -/
theorem edgeOf_surjective (hl : D.loops = 0) : Function.Surjective D.edgeOf := by
  intro e
  refine D.edge_cases (motive := fun e => ∃ d, D.edgeOf d = e) (fun d => ⟨d, rfl⟩) (fun i => ?_) e
  have hi := i.2
  omega

/-- In a diagram without components without crossings every circle of a state passes through a
dart. -/
theorem dartCircle_surjective (hl : D.loops = 0) (s : D.State) :
    Function.Surjective (D.dartCircle s) := by
  intro C
  obtain ⟨e, rfl⟩ := D.circleOf_surjective s C
  obtain ⟨d, rfl⟩ := edgeOf_surjective hl e
  exact ⟨d, rfl⟩

end PD

end Diagram

namespace KhovanovB

open Diagram

variable {D : PD}

/-- On a planar diagram every edge of the cube of resolutions merges two circles or splits one,
for the circles through the darts. -/
theorem mergeOrSplit_dartCircle (h : D.IsPlanar) (s s' : D.State) (c : D.Crossing)
    (hs : s c = false) (hs' : s' = Function.update s c true) :
    CubeCommutes.MergeOrSplit (D.dartCircle s) (D.dartCircle s') ((c, 0) : D.Dart) (c, 2) :=
  CubeCommutes.MergeOrSplit.comp D.edgeOf (mergeOrSplit_of_isPlanar h s s' c hs hs')

/-- Lee's incidence matrix of the cube of resolutions pointed by the darts of a diagram without
components without crossings is the matrix of the cube pointed by the arcs. -/
theorem leeMatrix_dartCircle (hl : D.loops = 0) :
    LeeCube.leeMatrix D.dartCircle (fun c => ((c, 0) : D.Dart)) (fun c => ((c, 2) : D.Dart)) =
      LeeCube.leeMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) :=
  LeeCube.leeMatrix_comp D.circleOf D.edgeOf (PD.edgeOf_surjective hl) _ _

/-- The shift of the `q`-grading of an oriented diagram: the number of positive crossings minus
twice the number of negative crossings. -/
def crossingShift (D : PD) (o : D.Orientation) : ℤ :=
  ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ) -
    2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)

/-- The chains of Lee's complex of a diagram as the chains of its cube of resolutions: functions
on the pairs of a state and a labelling of its circles. -/
def cubeEquiv (D : PD) :
    (EnhancedState D → ℚ) ≃ₗ[ℚ] ((Σ s : D.State, D.Circle s → Bool) → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (EnhancedState.equivSigma D).symm

/-- The chain of the cube of a chain of enhanced states, at a generator of the cube. -/
theorem cubeEquiv_apply (z : EnhancedState D → ℚ) (w : Σ s : D.State, D.Circle s → Bool) :
    cubeEquiv D z w = z ((EnhancedState.equivSigma D).symm w) :=
  rfl

/-- The chain of enhanced states of a chain of the cube, at an enhanced state. -/
theorem cubeEquiv_symm_apply (g : (Σ s : D.State, D.Circle s → Bool) → ℚ) (e : EnhancedState D) :
    (cubeEquiv D).symm g e = g (EnhancedState.equivSigma D e) :=
  rfl

/-- A chain of Lee's complex lies in the `N`-th term of the `q`-filtration exactly when, as a
chain of the cube of resolutions, it is supported on the enhanced states of shifted degree at
least `N`. -/
theorem mem_qFiltration_iff_cubeEquiv (o : D.Orientation) (N : ℤ) (z : EnhancedState D → ℚ) :
    z ∈ qFiltration D o N ↔
      ∀ w, cubeEquiv D z w ≠ 0 → N ≤ CubeDegree.qDegree w + crossingShift D o := by
  rw [mem_qFiltration_iff]
  constructor
  · intro hg w hw
    have := hg ((EnhancedState.equivSigma D).symm w) hw
    rw [qDegree_eq_cube] at this
    unfold crossingShift
    simpa [add_sub_assoc] using this
  · intro hg x hx
    have := hg (EnhancedState.equivSigma D x) hx
    rw [qDegree_eq_cube]
    unfold crossingShift at this
    linarith

/-- Lee's differential of a planar diagram without components without crossings, on the chains
of the cube of resolutions pointed by darts. -/
theorem cubeEquiv_leeDifferential (h : D.IsPlanar) (hl : D.loops = 0) (z : EnhancedState D → ℚ) :
    cubeEquiv D (leeDifferential D z) = Matrix.vecMul (cubeEquiv D z)
      (LeeCube.leeMatrix D.dartCircle (fun c => ((c, 0) : D.Dart))
        (fun c => ((c, 2) : D.Dart))) := by
  rw [leeMatrix_dartCircle hl, leeDifferential_eq_vecMul h]
  rfl

/-- The canonical coordinates of a chain of Lee's complex are its values at the colourings, as
a chain of the cube of resolutions. -/
theorem leeCoord_eq_coord_cubeEquiv (x : EnhancedState D) (z : EnhancedState D → ℚ) :
    leeCoord x z = LeeCube.coord (EnhancedState.equivSigma D x) (cubeEquiv D z) :=
  rfl

/-- The idempotent of a colouring, as a chain of the cube of resolutions. -/
theorem cubeEquiv_leeCanonicalCycle (x : EnhancedState D) :
    cubeEquiv D (leeCanonicalCycle x) = LeeCube.canonicalCycle (EnhancedState.equivSigma D x) :=
  rfl

end KhovanovB
