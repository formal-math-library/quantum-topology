/-
The deformed complexes of two labelled codes joined by a tracked chain.
-/
import Canon.Lemmas.Diagram.NumberedChain
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.SignAssignment
import Canon.Lemmas.Khovanov.DeformedDegree
import Canon.Lemmas.Khovanov.DeformedInvariance
import Canon.Lemmas.Khovanov.DeformedSigns
import Canon.Lemmas.Khovanov.DeformedTriangleMove

/-!
# The deformed complex along tracked chains

Along a chain of relabellings and Reidemeister moves that carry directions and labels, the
deformed complex of a labelled code is kept up to filtered homotopy equivalence, for any signs at
the crossings of the two ends that change along the arcs exactly when these are over at both ends
or under at both ends.

## Main results

* `KhovanovB.filteredHomotopyEquiv_of_isTrackedStep`,
  `KhovanovB.filteredHomotopyEquiv_of_trackedChain`: steps and chains.
* `KhovanovB.filteredHomotopyEquiv_of_numbered_markings`: two codes of one link with numbered
  components, on the enhanced states, filtered by the normalised quantum grading.
-/

namespace KhovanovB

open FilteredComplex Diagram Diagram.PD CubeCommutes

variable {ι R : Type*} [CommRing R] {X Y : LabelledCode ι}

/-- **The deformed complex along a tracked move.**  A code and the code obtained from it by a
tracked Reidemeister move have equivalent deformed complexes. -/
theorem filteredHomotopyEquiv_of_isTrackedMove (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : IsTrackedMove τ X Y) (w : ι → R)
    {s : X.code.Crossing → ℤˣ} {s' : Y.code.Crossing → ℤˣ}
    (hs : ∀ d : X.code.Dart, s d.1 * s (X.code.edge d).1 =
      if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1)
    (hs' : ∀ d : Y.code.Dart, s' d.1 * s' (Y.code.edge d).1 =
      if Y.code.isOver d = Y.code.isOver (Y.code.edge d) then -1 else 1) :
    FilteredHomotopyEquiv (labelledDifferential X w s) (labelledFiltration R X)
      (labelledDifferential Y w s') (labelledFiltration R Y) := by
  obtain ⟨t, ht, key⟩ : ∃ t : X.code.Crossing → ℤˣ,
      (∀ d : X.code.Dart, t d.1 * t (X.code.edge d).1 =
        if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1) ∧
      FilteredHomotopyEquiv (labelledDifferential Y w s') (labelledFiltration R Y)
        (labelledDifferential X w t) (labelledFiltration R X) := by
    rcases τ with τ | τ | τ
    · exact exists_signs_of_isTrackedMove_curl hX hY h w s' hs'
    · exact exists_signs_of_isTrackedMove_bigon hX hY h w s' hs'
    · exact exists_signs_of_isTrackedMove_triangle hX hY h w s' hs'
  exact (filteredHomotopyEquiv_labelled_signs hX w hs ht).trans key.symm

/-- **The deformed complex along a tracked step.** -/
theorem filteredHomotopyEquiv_of_isTrackedStep (h : IsTrackedStep X Y) (w : ι → R)
    {s : X.code.Crossing → ℤˣ} {s' : Y.code.Crossing → ℤˣ}
    (hs : ∀ d : X.code.Dart, s d.1 * s (X.code.edge d).1 =
      if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1)
    (hs' : ∀ d : Y.code.Dart, s' d.1 * s' (Y.code.edge d).1 =
      if Y.code.isOver d = Y.code.isOver (Y.code.edge d) then -1 else 1) :
    FilteredHomotopyEquiv (labelledDifferential X w s) (labelledFiltration R X)
      (labelledDifferential Y w s') (labelledFiltration R Y) := by
  obtain ⟨hX, hY, -, hiso | ⟨τ, hm | hm⟩⟩ := h
  · obtain ⟨t, ht, key⟩ := exists_signs_of_isoTracking hX hY hiso w s' hs'
    exact (filteredHomotopyEquiv_labelled_signs hX w hs ht).trans key.symm
  · exact filteredHomotopyEquiv_of_isTrackedMove hX hY hm w hs hs'
  · exact (filteredHomotopyEquiv_of_isTrackedMove hY hX hm w hs' hs).symm

/-- **The deformed complex along a tracked chain.**  Two planar labelled codes joined by a
tracked chain have equivalent deformed complexes, whatever signs are chosen on each. -/
theorem filteredHomotopyEquiv_of_trackedChain (h : TrackedChain X Y) (hX : X.code.IsPlanar)
    (w : ι → R) {s : X.code.Crossing → ℤˣ} {s' : Y.code.Crossing → ℤˣ}
    (hs : ∀ d : X.code.Dart, s d.1 * s (X.code.edge d).1 =
      if X.code.isOver d = X.code.isOver (X.code.edge d) then -1 else 1)
    (hs' : ∀ d : Y.code.Dart, s' d.1 * s' (Y.code.edge d).1 =
      if Y.code.isOver d = Y.code.isOver (Y.code.edge d) then -1 else 1) :
    FilteredHomotopyEquiv (labelledDifferential X w s) (labelledFiltration R X)
      (labelledDifferential Y w s') (labelledFiltration R Y) := by
  induction h with
  | refl => exact filteredHomotopyEquiv_labelled_signs hX w hs hs'
  | @tail Z Z' _ hstep ih =>
    obtain ⟨u, hu⟩ := hstep.1.exists_signs
    exact (ih hu).trans (filteredHomotopyEquiv_of_isTrackedStep hstep w hu hs')

variable {n : ℕ} {P P₂ : PD} {o : P.Orientation} {o₂ : P₂.Orientation}
  {e : P.Component ≃ Fin n} {e₂ : P₂.Component ≃ Fin n}

open scoped Manifold in
/-- **The deformed complex is an invariant of the link with weighted components.**  Two codes of
one link of the 3-sphere with the components numbered as those of the link have filtered homotopy
equivalent deformed complexes for the same weights of the numbers and any two choices of signs,
the filtration being by the quantum grading less the number of components. -/
theorem filteredHomotopyEquiv_of_numbered_markings
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : PlaneDiagram n) (comp : P.Dart → Fin n) (par : P.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P.IsMarking o D comp par ∧
        ∀ d, e (P.componentOf d) = comp d)
    (h₂ : ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D : PlaneDiagram n) (comp : P₂.Dart → Fin n) (par : P₂.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P₂.IsMarking o₂ D comp par ∧
        ∀ d, e₂ (P₂.componentOf d) = comp d)
    (w : Fin n → R) {s : P.Crossing → ℤˣ} {s₂ : P₂.Crossing → ℤˣ}
    (hs : ∀ d : P.Dart, s d.1 * s (P.edge d).1 =
      if P.isOver d = P.isOver (P.edge d) then -1 else 1)
    (hs₂ : ∀ d : P₂.Dart, s₂ d.1 * s₂ (P₂.edge d).1 =
      if P₂.isOver d = P₂.isOver (P₂.edge d) then -1 else 1) :
    FilteredHomotopyEquiv
      ((deformedMatrix P.circleOf (fun c => P.edgeOf (c, 0)) (fun c => P.edgeOf (c, 2))
        fun c => ((s c : ℤ) : R) * (w (e (P.overComponent c)) - w (e (P.underComponent c)))
        ).submatrix (EnhancedState.equivSigma P) (EnhancedState.equivSigma P)).vecMulLinear
      (fun p => ⨆ (j : ℤ) (_ : j - (Fintype.card P.Component : ℤ) ≤ -2 * p),
        quantumGrading R P o j)
      ((deformedMatrix P₂.circleOf (fun c => P₂.edgeOf (c, 0)) (fun c => P₂.edgeOf (c, 2))
        fun c => ((s₂ c : ℤ) : R) * (w (e₂ (P₂.overComponent c)) - w (e₂ (P₂.underComponent c)))
        ).submatrix (EnhancedState.equivSigma P₂) (EnhancedState.equivSigma P₂)).vecMulLinear
      (fun p => ⨆ (j : ℤ) (_ : j - (Fintype.card P₂.Component : ℤ) ≤ -2 * p),
        quantumGrading R P₂ o₂ j) := by
  have hP : P.IsPlanar := by
    obtain ⟨L, D, comp, par, -, -, hm, -⟩ := h
    exact hm.isPlanar
  have hc : (Fintype.card P.Component : ℤ) = n := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hc₂ : (Fintype.card P₂.Component : ℤ) = n := by
    rw [Fintype.card_congr e₂, Fintype.card_fin]
  rw [hc, hc₂]
  exact ((filteredHomotopyEquiv_enhancedStates ⟨P, o, e, e.injective⟩ w s n).symm.trans
    ((filteredHomotopyEquiv_of_trackedChain (trackedChain_of_numbered_markings h h₂) hP w hs
      hs₂).comap _)).trans
    (filteredHomotopyEquiv_enhancedStates ⟨P₂, o₂, e₂, e₂.injective⟩ w s₂ n)

end KhovanovB
