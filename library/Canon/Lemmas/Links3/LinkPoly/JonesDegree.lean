import Canon.Lemmas.LinkPoly.ColoredJonesAdequate
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.Diagram.ExamplePlanar

/-!
# The degrees of the coloured Jones polynomials of an adequate diagram

For a knot diagram in the plane that is adequate on one side, one of the two extreme degrees of the
coloured Jones polynomials is a quadratic polynomial in the colour.  These are the formulas of
`LinkPoly.qDegree_coloredJonesRatio_of_isAdequate`, in terms of the highest weight `n` and of the
writhe, and their values for the right-handed trefoil.
-/

namespace Published3

open Diagram LinkPoly

/-- If the knot diagram `D` is `A`-adequate, with `c₋` negative crossings, writhe `w` and `v`
circles in its all-`A` state, then twice the minimum degree for the representation of dimension
`n + 1` is `-c₋ n ^ 2 + (w - v + 1) n`. -/
theorem two_mul_minQDegree_coloredJonesRatio (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (hA : D.IsAAdequate) (n : ℕ) :
    2 * minQDegree (coloredJonesRatio D o (n + 1)) =
      -((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) * n ^ 2 +
        ((D.writhe o : ℚ) - (D.numCircles fun _ => false : ℕ) + 1) * n := by
  have h := ((qDegree_coloredJonesRatio_of_isAdequate D o hD _ _ _ _ rfl rfl rfl rfl).2.2 h1).2.2.1
    hA (n + 1) (Nat.le_add_left 1 n)
  have hc : (D.numCrossings : ℚ) =
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) +
        ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) := by
    exact_mod_cast (card_sign_add_card_sign D o).symm
  rw [writhe_eq_sub]
  rw [hc] at h
  push_cast at h ⊢
  linear_combination h

/-- If the knot diagram `D` is `B`-adequate, with `c₊` positive crossings, writhe `w` and `v`
circles in its all-`B` state, then twice the maximum degree for the representation of dimension
`n + 1` is `c₊ n ^ 2 + (w + v - 1) n`. -/
theorem two_mul_maxQDegree_coloredJonesRatio (D : PD) (o : D.Orientation) (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (hB : D.IsBAdequate) (n : ℕ) :
    2 * maxQDegree (coloredJonesRatio D o (n + 1)) =
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) * n ^ 2 +
        ((D.writhe o : ℚ) + (D.numCircles fun _ => true : ℕ) - 1) * n := by
  have h := ((qDegree_coloredJonesRatio_of_isAdequate D o hD _ _ _ _ rfl rfl rfl rfl).2.2
    h1).2.2.2.2.2.1 hB (n + 1) (Nat.le_add_left 1 n)
  have hc : (D.numCrossings : ℚ) =
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card : ℚ) +
        ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℚ) := by
    exact_mod_cast (card_sign_add_card_sign D o).symm
  rw [writhe_eq_sub]
  rw [hc] at h
  push_cast at h ⊢
  linear_combination h

/-- The standard diagram of the right-handed trefoil is a knot diagram in the plane, adequate on
both sides, with three positive crossings, two circles in the all-`A` state and three in the all-`B`
state. The extreme degrees of its polynomial for the representation of dimension `n + 1` are
`3 / 2 n ^ 2 + 5 / 2 n` and `n`. -/
theorem exists_qDegree_coloredJonesRatio_trefoil :
    ∃ (D : PD) (o : D.Orientation), (D.IsPlanar ∧ D.numComponentsB = 1) ∧
      (D.IsAAdequate ∧ D.IsBAdequate) ∧
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = 3 ∧
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = 0) ∧
      (D.writhe o = 3 ∧ (D.numCircles fun _ => false) = 2 ∧ (D.numCircles fun _ => true) = 3) ∧
      ∀ n : ℕ, maxQDegree (coloredJonesRatio D o (n + 1)) = 3 / 2 * n ^ 2 + 5 / 2 * n ∧
        minQDegree (coloredJonesRatio D o (n + 1)) = n := by
  obtain ⟨D, o, h, h', hs, hw, hA, hB⟩ : ∃ (D : PD) (o : D.Orientation),
      (D.IsPlanar ∧ D.numComponentsB = 1) ∧ (D.IsAAdequate ∧ D.IsBAdequate) ∧
      ((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card = 3 ∧
        (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = 0) ∧
      D.writhe o = 3 ∧ (D.numCircles fun _ => false) = 2 ∧ (D.numCircles fun _ => true) = 3 :=
    ⟨⟨3, Example.trefoilEdge, Example.trefoilEdge_edge, Example.trefoilEdge_ne,
        PD.overOfOdd fun _ => false, PD.overOfOdd_rot _, 0⟩,
      ⟨fun d => decide (d.2 = 2 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  refine ⟨D, o, h, h', hs, ⟨hw, hA, hB⟩, fun n => ?_⟩
  have h1 := two_mul_maxQDegree_coloredJonesRatio D o h.1 h.2 h'.2 n
  have h2 := two_mul_minQDegree_coloredJonesRatio D o h.1 h.2 h'.1 n
  rw [hs.1, hw, hB] at h1
  rw [hs.2, hw, hA] at h2
  push_cast at h1 h2
  constructor
  · linear_combination h1 / 2
  · linear_combination h2 / 2

end Published3
