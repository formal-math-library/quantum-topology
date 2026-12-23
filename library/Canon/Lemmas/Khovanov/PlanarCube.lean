/-
The cube of resolutions of a planar link diagram is a complex.
-/
import Canon.Lemmas.Khovanov.CubeCommutes
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Diagram.MergeSplit

/-!
# The cube of resolutions of a planar diagram

The abstract cube of `Canon.Lemmas.Khovanov.CubeCommutes` is specialised to a diagram code
`D : Diagram.PD`: the points are the arcs of `D`, the circles of a state `s` are `D.Circle s`, and
the two strands at a crossing `c` are marked by the arcs that end at the darts `(c, 0)` and
`(c, 2)`, which lie on the two arcs of either smoothing of `c`.  For a planar code every edge of
the cube is a merge or a split, so the incidence numbers square to zero, and the enhanced states
whose circle through a marked arc is labelled `x` span a subcomplex.

Enhanced states are pairs of a state and a labelling of its circles by `false` (the unit `1`) and
`true` (the generator `x`).
-/

namespace KhovanovB

namespace PlanarCube

open CubeCommutes

variable (D : Diagram.PD)

/-- The incidence numbers of the cube of resolutions of a diagram code, on states with a labelling
of their circles by `false` (for `1`) and `true` (for `x`): the coefficient of `y` in the
differential of `x`. -/
def incidence (x y : Σ s : D.State, D.Circle s → Bool) : ℤ :=
  cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
    mulCoeff comulCoeff x y

/-- For a planar code the incidence numbers of the cube of resolutions square to zero. -/
theorem incidence_comp_self {D : Diagram.PD} (h : D.IsPlanar)
    [Fintype (Σ s : D.State, D.Circle s → Bool)] (x z : Σ s : D.State, D.Circle s → Bool) :
    ∑ y : Σ s : D.State, D.Circle s → Bool, incidence D x y * incidence D y z = 0 :=
  cubeIncidence_comp_self D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
    D.circleOf_surjective (fun s c hs => h.circleOf_merge_or_split s c hs) x z

/-- For a planar code there is no incidence from an enhanced state whose circle through the arc
`pt` is labelled `x` to one whose circle through `pt` is labelled `1`. -/
theorem incidence_eq_zero_of_marked {D : Diagram.PD} (h : D.IsPlanar) (pt : D.Edge)
    (y z : Σ s : D.State, D.Circle s → Bool) (hy : y.2 (D.circleOf y.1 pt) = true)
    (hz : z.2 (D.circleOf z.1 pt) = false) : incidence D y z = 0 :=
  cubeIncidence_eq_zero_of_marked D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) (fun s c hs => h.circleOf_merge_or_split s c hs) pt y z hy hz

/-- For a planar code a non-zero incidence number from `x` to `y` forces `y` to have one more
`1`-smoothing than `x` and the same degree: the number of circles labelled `1`, minus the number
of circles labelled `x`, plus the number of `1`-smoothings. -/
theorem incidence_ne_zero {D : Diagram.PD} (h : D.IsPlanar)
    {x y : Σ s : D.State, D.Circle s → Bool} (hxy : incidence D x y ≠ 0) :
    CubeDegree.height y = CubeDegree.height x + 1 ∧
      CubeDegree.qDegree y = CubeDegree.qDegree x :=
  CubeDegree.qDegree_of_cubeIncidence_mulCoeff_ne_zero D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      (fun s c hs => h.circleOf_merge_or_split s c hs)) hxy

/-- For a planar code, changing the smoothing of one crossing from `0` to `1` merges the two
circles through the crossing, which lowers the number of circles by one, or splits the circle
through the crossing, which raises it by one. -/
theorem card_circle_update {D : Diagram.PD} (h : D.IsPlanar) (s : D.State) (c : D.Crossing)
    (hs : s c = false) :
    (D.circleOf s (D.edgeOf (c, 0)) ≠ D.circleOf s (D.edgeOf (c, 2)) ∧
        Fintype.card (D.Circle (Function.update s c true)) + 1 = Fintype.card (D.Circle s)) ∨
      (D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2)) ∧
        Fintype.card (D.Circle (Function.update s c true)) = Fintype.card (D.Circle s) + 1) := by
  have hms := mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) (fun s c hs => h.circleOf_merge_or_split s c hs) s _ c hs rfl
  by_cases he : D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2))
  · refine Or.inr ⟨he, ?_⟩
    have key := CubeDegree.Refines.sum_label (hms.split he) (D.circleOf_surjective _)
      (D.circleOf_surjective s) (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun _ _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at key
    omega
  · refine Or.inl ⟨he, ?_⟩
    have key := CubeDegree.Refines.sum_label (hms.merge he) (D.circleOf_surjective s)
      (D.circleOf_surjective _) (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) (fun _ _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at key
    omega

end PlanarCube

end KhovanovB
