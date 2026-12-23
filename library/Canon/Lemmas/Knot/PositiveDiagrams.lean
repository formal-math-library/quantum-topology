/-
Positive diagrams of links in the 3-sphere: examples, linking numbers and reversal.
-/
import Canon.Diagram.Positive
import Canon.Diagram.Presents
import Canon.Knot.LinkingNumber
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereDiagramReverse
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesPositive
import Canon.Lemmas.LinkPoly.QDegree

/-!
# Positive diagrams of links in the 3-sphere

Facts about diagrams all of whose crossings are positive (`Diagram.PD.IsPositive`) that are
diagrams of a given link of the 3-sphere (`Diagram.PD.IsDiagramOfSphere`).

## Main results

* `Diagram.PD.exists_isDiagramOfSphere_unlink_isPositive`,
  `Diagram.PD.exists_isDiagramOfSphere_unknot_isPositive`,
  `Diagram.PD.exists_isDiagramOfSphere_rightTrefoil_isPositive`: the trivial links, the unknot
  and the right-handed trefoil have positive diagrams.
* `Diagram.PD.exists_isDiagramOfSphere_unlink_not_isPositive`: a trivial link also has a diagram
  which is not positive.
* `Diagram.PD.IsDiagramOf.totalLinkingNumber_nonneg`: a link with a positive diagram has total
  linking number at least zero; `Diagram.PD.IsDiagramOfSphere.not_isPositive_hopfLink`: no
  diagram of the Hopf link with linking number `-1` is positive.
* `Diagram.PD.IsPositive.of_out_eq_not`: reversing all directions of a diagram keeps the signs of
  the crossings.
* `Diagram.PD.IsDiagramOfSphere.isPositive_iff_of_knot`: whether a diagram of a knot is positive
  does not depend on its direction.
* `Diagram.PD.IsDiagramOfSphere.exists_jones_eq_toLaurent`: the Jones polynomial of a positive
  diagram of a knot has no negative powers of `t`;
  `Diagram.PD.IsDiagramOfSphere.not_isPositive_leftTrefoil`: no diagram of the left-handed trefoil
  is positive, its Jones polynomial being `-t ^ (-4) + t ^ (-3) + t ^ (-1)`.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-! ### Examples -/

/-- For every `n` there is an oriented code without crossings and with `n` loops. -/
theorem exists_numCrossings_eq_zero (n : ℕ) :
    ∃ (P : PD) (_ : P.Orientation), P.numCrossings = 0 ∧ P.loops = n :=
  ⟨⟨0, fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0,
      PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, n⟩,
    ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩, rfl, rfl⟩

/-- A link of `ℝ³` with a plane diagram without crossings has a positive diagram. -/
theorem exists_isDiagramOfSphere_isPositive_of_crossingNumber_eq_zero
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {D : PlaneDiagram k} (hD : D.IsDiagramOf L) (hc : D.crossingNumber = 0) :
    ∃ (P : PD) (o : P.Orientation), P.IsDiagramOfSphere o L.toSphere ∧ P.IsPositive o := by
  obtain ⟨P, o, hP, hl⟩ := exists_numCrossings_eq_zero k
  refine ⟨P, o, IsDiagramOf.toSphere ⟨D, PD.presents_of_numCrossings_eq_zero P o D hP hl
    (D.crossingNumber_eq_zero_iff.1 hc), hD⟩, fun c => (Fin.cast hP c).elim0⟩

/-- The trivial link with `n` components has a positive diagram: the diagram without
crossings. -/
theorem exists_isDiagramOfSphere_unlink_isPositive (n : ℕ) :
    ∃ (P : PD) (o : P.Orientation),
      P.IsDiagramOfSphere o (Knot.unlink n).toSphere ∧ P.IsPositive o := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unlink_crossingNumber_eq_zero n
  exact exists_isDiagramOfSphere_isPositive_of_crossingNumber_eq_zero hD hc

/-- The unknot has a positive diagram: the diagram without crossings. -/
theorem exists_isDiagramOfSphere_unknot_isPositive :
    ∃ (P : PD) (o : P.Orientation),
      P.IsDiagramOfSphere o Knot.unknot.toSphere ∧ P.IsPositive o := by
  obtain ⟨D, hD, hc⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  exact exists_isDiagramOfSphere_isPositive_of_crossingNumber_eq_zero hD hc

/-- The standard code of the left-handed trefoil, directed so that the curve runs out of every
crossing along the darts `2` and `3`, is a diagram of the left-handed trefoil knot. -/
theorem isDiagramOf_trefoilCode_leftTrefoil :
    (Example.trefoilCode true).IsDiagramOf (Example.trefoilCodeOrientation true)
      Knot.leftTrefoil := by
  have h : (Example.trefoilCode true).Presents (Example.trefoilCodeOrientation true)
      Example.trefoilPlane :=
    ⟨fun _ => 0, fun d => Example.trefoilParam (Example.trefoilSlot d),
      fun d => ⟨rfl, congrArg Example.trefoilParam (Example.trefoilSlot_opp d)⟩,
      fun c => Example.trefoilPlane_trefoilParam_eq 0 0 (Example.trefoilSlot_zero_one c).1,
      fun c => ⟨fun _ => Example.z_trefoilParam_of_even (Example.trefoilSlot_zero_one c).2,
        fun _ => rfl⟩,
      fun c => ⟨fun _ => lt_of_lt_of_eq (by norm_num)
        (Example.planeDet_deriv_trefoilPlane 0 0 (Example.trefoilSlot_zero_one c).2
          (Example.trefoilSlot_zero_one c).1).symm,
        fun _ => rfl⟩,
      Example.bijOn_trefoilPlane 0,
      fun d hd => ⟨Real.pi / 3, by positivity,
        Example.sameParam_trefoilParam (Example.trefoilSlot_edge d hd),
        Example.trefoilPlane_not_mem_crossings 0 _⟩,
      Example.card_trefoilPlane_free.symm⟩
  exact h.isDiagramOf Example.trefoilPlane_isProjectionOf

/-- The right-handed trefoil has a positive diagram: the mirror image of the standard diagram of
the left-handed trefoil, with its three positive crossings. -/
theorem exists_isDiagramOfSphere_rightTrefoil_isPositive :
    ∃ (P : PD) (o : P.Orientation),
      P.IsDiagramOfSphere o Knot.rightTrefoil.toSphere ∧ P.IsPositive o := by
  refine ⟨_, _, isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere, ?_⟩
  intro c
  revert c
  decide

/-- The trivial link with `n + 1` components has a diagram which is not positive: the diagram
with one negative crossing, a figure eight in the first component. -/
theorem exists_isDiagramOfSphere_unlink_not_isPositive (n : ℕ) :
    ∃ (P : PD) (o : P.Orientation),
      P.IsDiagramOfSphere o (Knot.unlink (n + 1)).toSphere ∧ ¬ P.IsPositive o := by
  refine ⟨(kinkCode n).crossingChange 0, (kinkOrientation n).crossingChange 0,
    IsDiagramOf.toSphere ⟨(kinkedUnlinkDiagram n).mirror,
      ⟨_, _, isMarking_crossingChange_kinkCode n⟩, mirror_kinkedUnlinkDiagram_isDiagramOf n⟩,
    fun h => ?_⟩
  have h1 := h (0 : Fin 1)
  have h2 : ((kinkCode n).crossingChange 0).sign ((kinkOrientation n).crossingChange 0)
      (0 : Fin 1) = -1 := by
    have key : (if ((kinkOut ((0 : Fin 1), (0 : ZMod 4)) == kinkOut ((0 : Fin 1), (1 : ZMod 4)))
        != false) then (1 : ℤ) else -1) = -1 := by decide
    unfold PD.sign
    rw [oddOver_crossingChange_kinkCode]
    exact key
  rw [h2] at h1
  exact absurd h1 (by decide)

/-! ### Linking numbers -/

/-- A link of `ℝ³` with a positive diagram has total linking number at least zero: twice the
total linking number is the number of crossings between different components. -/
theorem IsDiagramOf.totalLinkingNumber_nonneg
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : P.IsDiagramOf o L)
    (hp : P.IsPositive o) : 0 ≤ L.totalLinkingNumber := by
  classical
  have h1 := h.sum_sign_mixed_eq
  have h2 : 0 ≤ ∑ v : P.Crossing,
      if StateCircles.circleSetoid P.edge P.opp (v, 0) (v, 1) then 0 else P.sign o v := by
    refine Finset.sum_nonneg fun v _ => ?_
    split_ifs
    · exact le_rfl
    · rw [hp v]
      exact zero_le_one
  rw [h1] at h2
  omega

/-- No diagram of the Hopf link `Knot.hopfLink`, whose components have linking number `-1`, is
positive. -/
theorem IsDiagramOfSphere.not_isPositive_hopfLink
    (h : P.IsDiagramOfSphere o Knot.hopfLink.toSphere) : ¬ P.IsPositive o := by
  intro hp
  have h1 := (isDiagramOfSphere_toSphere_iff.1 h).totalLinkingNumber_nonneg hp
  have h2 : Knot.hopfLink.totalLinkingNumber = -1 := by
    unfold Knot.Link.totalLinkingNumber
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Knot.Link.linkingNumber_hopfLink (i := 0) (j := 1) (by decide)]
  rw [h2] at h1
  exact absurd h1 (by decide)

/-! ### Reversal -/

/-- A positive diagram stays positive when the direction bit of every dart is negated. -/
theorem IsPositive.of_out_eq_not (hp : P.IsPositive o) {o' : P.Orientation}
    (ho : ∀ d, o'.out d = !o.out d) : P.IsPositive o' := fun c =>
  (P.sign_eq_of_out_eq_not ho c).trans (hp c)

/-- Whether a diagram of a knot is positive does not depend on the direction given to it. -/
theorem IsDiagramOfSphere.isPositive_iff_of_knot
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o K) (o' : P.Orientation) : P.IsPositive o' ↔ P.IsPositive o := by
  have h1 : P.numComponentsB = 1 := h.numComponents_eq
  constructor
  · intro hp c
    rw [P.sign_eq_of_numComponents_eq_one h1 o o' c]
    exact hp c
  · intro hp c
    rw [P.sign_eq_of_numComponents_eq_one h1 o' o c]
    exact hp c

/-! ### The Jones polynomial of a positive knot -/

open LaurentPolynomial LinkPoly in
/-- The states of the standard code of the left-handed trefoil, each given by its number of
`B`-smoothed crossings and its number of circles. -/
theorem trefoilCode_profile :
    (Finset.univ.val.map fun s : (Example.trefoilCode true).State =>
      ((Finset.univ.filter fun c => s c = true).card, (Example.trefoilCode true).numCircles s)) =
      {(0, 3), (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (2, 1), (3, 2)} := by
  decide

open LaurentPolynomial LinkPoly in
/-- The Jones polynomial of the standard diagram of the left-handed trefoil is
`-t ^ (-4) + t ^ (-3) + t ^ (-1)`, the variable of the Laurent polynomial being `t ^ (1 / 2)`. -/
theorem jones_trefoilCode :
    jones (Example.trefoilCode true) (Example.trefoilCodeOrientation true) =
      -T (-8) + T (-6) + T (-2) := by
  have hp : (Finset.univ.filter fun c =>
      (Example.trefoilCode true).sign (Example.trefoilCodeOrientation true) c = 1).card = 0 := by
    decide
  have hm : (Finset.univ.filter fun c =>
      (Example.trefoilCode true).sign (Example.trefoilCodeOrientation true) c = -1).card = 3 := by
    decide
  have hn : (-1 : ℤ[T;T⁻¹]) ^ (Example.trefoilCode true).numCrossings = (-1) ^ 3 := rfl
  have hsum : (∑ s : (Example.trefoilCode true).State,
      (T 1 : ℤ[T;T⁻¹]) ^ (Finset.univ.filter fun c => s c = true).card *
        (-T 1 - T (-1)) ^ ((Example.trefoilCode true).numCircles s - 1)) =
      ((Finset.univ.val.map fun s : (Example.trefoilCode true).State =>
        ((Finset.univ.filter fun c => s c = true).card,
          (Example.trefoilCode true).numCircles s)).map fun q : ℕ × ℕ =>
        (T 1 : ℤ[T;T⁻¹]) ^ q.1 * (-T 1 - T (-1)) ^ (q.2 - 1)).sum := by
    rw [Multiset.map_map]
    rfl
  have hu : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T 1 := rfl
  have hu' : ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [hu, ← T_add]
    rfl
  rw [jones, jonesAt, hp, hm, hn, hu, hu', hsum, trefoilCode_profile]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton,
    Multiset.sum_singleton]
  norm_num only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg,
    ← T_add, mul_one, neg_neg, T_zero]
  abel

/-- Oriented diagrams of isotopic links of the 3-sphere have the same Jones polynomial. -/
theorem IsDiagramOfSphere.jones_eq {P' : PD} {o' : P'.Orientation}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) (h' : P'.IsDiagramOfSphere o' K') (hK : K.IsotopicB K') :
    LinkPoly.jones P o = LinkPoly.jones P' o' := by
  obtain ⟨L, hL, hP⟩ := h
  obtain ⟨L', hL', hP'⟩ := h'
  exact LinkPoly.jones_eq_of_isDiagramOf_of_isotopic
    (Knot.Link.isotopic_toSphere_iff.1 ((hL.symm.trans hK).trans hL')) hP hP'

/-- The Jones polynomial of a positive diagram of a knot of the 3-sphere is a polynomial in
`t ^ (1 / 2)`: it has no negative powers. -/
theorem IsDiagramOfSphere.exists_jones_eq_toLaurent
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o K) (hpos : P.IsPositive o) :
    ∃ q : Polynomial ℤ, LinkPoly.jones P o = Polynomial.toLaurent q :=
  LinkPoly.exists_jones_eq_toLaurent o h.numComponents_eq hpos

/-- No diagram of the left-handed trefoil knot is positive: the Jones polynomial
`-t ^ (-4) + t ^ (-3) + t ^ (-1)` of the knot has negative powers of `t`. -/
theorem IsDiagramOfSphere.not_isPositive_leftTrefoil
    (h : P.IsDiagramOfSphere o Knot.leftTrefoil.toSphere) : ¬ P.IsPositive o := by
  intro hpos
  obtain ⟨q, hq⟩ := h.exists_jones_eq_toLaurent hpos
  have hv := h.jones_eq isDiagramOf_trefoilCode_leftTrefoil.toSphere (Knot.Link.IsotopicB.refl _)
  rw [jones_trefoilCode, hq] at hv
  have hc := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (-2)) hv
  simp only [LinkPoly.coeff_toLaurent_of_neg q (by norm_num : (-2 : ℤ) < 0)] at hc
  simp [LaurentPolynomial.T_apply] at hc

/-- The standard diagram of the left-handed trefoil, a diagram of the left-handed trefoil knot of
the 3-sphere, has three negative crossings. -/
theorem exists_isDiagramOfSphere_leftTrefoil_sign_eq_neg_one :
    ∃ (P : PD) (o : P.Orientation),
      P.IsDiagramOfSphere o Knot.leftTrefoil.toSphere ∧ ∀ c, P.sign o c = -1 := by
  refine ⟨_, _, isDiagramOf_trefoilCode_leftTrefoil.toSphere, ?_⟩
  decide

end PD

end Diagram
