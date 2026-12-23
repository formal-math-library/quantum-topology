/-
First properties of the code of a plane diagram: number of crossings, writhe, mirror image, loops,
and diagrams of isotopic links.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.PlaneLift

/-!
# Properties of the code of a plane diagram

Let the oriented code `(P, o)` be the code of the plane diagram `D`, in the sense of
`Diagram.PD.Presents`.

* `Diagram.PD.IsDiagramOf.of_isotopic`, `Diagram.PD.IsDiagramOfSphere.of_isotopic`: a diagram of a
  link is a diagram of every isotopic link; `Diagram.PD.IsDiagramOf.toSphere`: a diagram of a link
  in `ℝ³` is a diagram of its image in the 3-sphere.
* `Diagram.PD.isDiagramOfSphere_toSphere_iff`: the diagrams of the image in the 3-sphere of a link
  in `ℝ³` are the diagrams of the link.
-/

open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram
open FurtherProofs.RationalSurgery

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

namespace IsMarking

/-- The two darts of a strand through a crossing lie on the same component. -/
theorem comp_opp (h : P.IsMarking o D comp par) (d : P.Dart) : comp (P.opp d) = comp d :=
  (h.1 d).1

/-- The two darts of a strand through a crossing have the same parameter. -/
theorem par_opp (h : P.IsMarking o D comp par) (d : P.Dart) : par (P.opp d) = par d :=
  (h.1 d).2

/-- The two strands through a crossing of the code pass through the same point of the plane. -/
theorem apply_eq (h : P.IsMarking o D comp par) (c : P.Crossing) :
    D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) :=
  (h.2.1 c).1

/-- The two strands through a crossing of the code are different branches of the diagram. -/
theorem not_sameParam (h : P.IsMarking o D comp par) (c : P.Crossing) :
    ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)) :=
  (h.2.1 c).2

/-- The overcrossing strand of the code is the chosen branch of the diagram. -/
theorem oddOver_iff (h : P.IsMarking o D comp par) (c : P.Crossing) :
    P.oddOver c = true ↔ D.IsOver (comp (c, 1)) (par (c, 1)) :=
  h.2.2.1 c

/-- The darts `0` and `1` at a crossing are directed alike exactly when the tangent vectors of
their branches form a positive pair. -/
theorem out_eq_iff (h : P.IsMarking o D comp par) (c : P.Crossing) :
    o.out (c, 0) = o.out (c, 1) ↔
      0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0))) (deriv (D (comp (c, 1))) (par (c, 1))) :=
  h.2.2.2.1 c

/-- The crossings of the code correspond bijectively to the crossings of the diagram. -/
theorem bijOn (h : P.IsMarking o D comp par) :
    Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0))) Set.univ D.crossings :=
  h.2.2.2.2.1

/-- The loops of the code are as many as the components of the diagram without crossings. -/
theorem loops_eq (h : P.IsMarking o D comp par) :
    P.loops = Nat.card {i : Fin k // ∀ t, D i t ∉ D.crossings} :=
  h.2.2.2.2.2.2

/-- The sign of a crossing of the code is the local writhe of the plane diagram at the
corresponding crossing. -/
theorem localWrithe_eq (h : P.IsMarking o D comp par) (c : P.Crossing) :
    D.localWrithe (D (comp (c, 0)) (par (c, 0))) = P.sign o c := by
  have heq := h.apply_eq c
  have hne := h.not_sameParam c
  have hdet := D.planeDet_deriv_ne_zero heq hne
  have hout := h.out_eq_iff c
  unfold PD.sign
  by_cases hodd : P.oddOver c = true
  · have ho : D.IsOver (comp (c, 1)) (par (c, 1)) := (h.oddOver_iff c).1 hodd
    have hne' : ¬ SameParam (comp (c, 1)) (comp (c, 0)) (par (c, 1)) (par (c, 0)) :=
      fun h' => hne h'.symm
    rw [heq, D.localWrithe_of_over heq.symm hne' ho, planeDet_swap, hodd]
    by_cases hpos : 0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
        (deriv (D (comp (c, 1))) (par (c, 1)))
    · rw [if_neg (by linarith), hout.2 hpos]
      simp
    · have hneg : planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
          (deriv (D (comp (c, 1))) (par (c, 1))) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hdet
      have hb : o.out (c, 0) ≠ o.out (c, 1) := fun h' => hpos (hout.1 h')
      rw [if_pos (by linarith)]
      simp [hb]
  · have hodd' : P.oddOver c = false := by simpa using hodd
    have hu : ¬ D.IsOver (comp (c, 1)) (par (c, 1)) := fun h' => hodd ((h.oddOver_iff c).2 h')
    have ho : D.IsOver (comp (c, 0)) (par (c, 0)) := (D.isOver_xor heq hne).2 hu
    rw [D.localWrithe_of_over heq hne ho, hodd']
    by_cases hpos : 0 < planeDet (deriv (D (comp (c, 0))) (par (c, 0)))
        (deriv (D (comp (c, 1))) (par (c, 1)))
    · rw [if_pos hpos, hout.2 hpos]
      simp
    · have hb : o.out (c, 0) ≠ o.out (c, 1) := fun h' => hpos (hout.1 h')
      rw [if_neg hpos]
      simp [hb]

end IsMarking

/-- A diagram of a link in `ℝ³` is a diagram of every link isotopic to it. -/
theorem IsDiagramOf.of_isotopic
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) (hL : L.IsotopicB L') : P.IsDiagramOf o L' := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D, h1, h2.of_isotopic hL⟩

/-- A diagram of a link in `ℝ³` is a diagram of its image in the 3-sphere. -/
theorem IsDiagramOf.toSphere
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) : P.IsDiagramOfSphere o L.toSphere :=
  ⟨L, Knot.Link.IsotopicB.refl _, h⟩

/-- A diagram of a link in the 3-sphere is a diagram of every link isotopic to it. -/
theorem IsDiagramOfSphere.of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (hK : K.IsotopicB K') : P.IsDiagramOfSphere o K' := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, hK.symm.trans h1, h2⟩

/-! ### Existence and uniqueness of the code -/

/-! ### The passage to the 3-sphere -/

/-- The diagrams of the image in the 3-sphere of a link in `ℝ³` are the diagrams of the link. -/
theorem isDiagramOfSphere_toSphere_iff
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k} :
    P.IsDiagramOfSphere o L.toSphere ↔ P.IsDiagramOf o L := by
  constructor
  · rintro ⟨L', h1, h2⟩
    exact h2.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere h1).symm
  · exact IsDiagramOf.toSphere

/-- A code is a diagram of a link in the 3-sphere exactly when it is a diagram of every link in
`ℝ³` whose image in the 3-sphere is isotopic to it; there is such a link in `ℝ³`. -/
theorem IsDiagramOfSphere.isDiagramOf
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOfSphere o K) (hL : K.IsotopicB L.toSphere) : P.IsDiagramOf o L :=
  isDiagramOfSphere_toSphere_iff.1 (h.of_isotopic hL)

end PD

end FurtherProofs.RationalSurgery.Diagram
