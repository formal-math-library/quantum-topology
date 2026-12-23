/-
The coloured Jones polynomials of a diagram of a link depend only on the link.
-/
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Parity
import Canon.Lemmas.ColoredJones.ClosureParity
import Canon.Lemmas.ColoredJones.Mirror
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.LinkPoly.ChebyshevFraming
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.FurtherNotions.ColouredJones.ClosureBracket
import Canon.Lemmas.FurtherNotions.ColouredJones.Reversal
import Canon.Lemmas.WRT.KnotSurgery
import Canon.Lemmas.WRT.LinkSumUnique

/-!
# The coloured Jones polynomials of the diagrams of a link

The coloured Jones polynomial `LinkPoly.coloredJones` is computed from the brackets of the cables of
an oriented diagram.  For a link with any number of components it depends only on the link: the
bracket with `S_n` on every component changes under a change of the framing by a power of the twist
factor, and the writhe term cancels this power.  The value on the closure diagram of a braid word is
the quantum trace of the braid, hence the polynomial of every diagram of a link is the quantum
integer `[n]` times the polynomial `ColoredJones.ofLink` that the R-matrix of quantum `sl₂` attaches
to the link.

## Main results

* `FurtherNotions.ColouredJones.coloredJones_eq_of_isotopic`: diagrams of isotopic links have the same
  coloured Jones polynomials.
* `FurtherNotions.ColouredJones.coloredJones_eq_qInt_mul_ofLink`: the polynomial of a diagram of a link
  is `[n]` times the polynomial from the R-matrix.
* `FurtherNotions.ColouredJones.coloredJonesRatio_eq_ofLink`: its quotient by the polynomial of the
  round circle is the polynomial from the R-matrix.
-/

open Diagram LaurentPolynomial LinkPoly Polynomial WRT
open scoped Manifold

noncomputable section

namespace FurtherNotions.ColouredJones

variable {k : ℕ} {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
  {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- The writhe of an oriented code is the sum of the writhes of the components and of the linking
numbers of the ordered pairs of different components. -/
theorem writhe_eq_sum_add_sum (e : P.Component ≃ Fin k) :
    P.writhe o = ∑ i, P.linking o (e.symm i) (e.symm i) +
      ∑ i, ∑ j, if i = j then 0 else P.linking o (e.symm i) (e.symm j) := by
  rw [← Braid.sum_sum_linking_eq_writhe, ← Finset.sum_add_distrib]
  refine (Fintype.sum_equiv e.symm _ _ fun i => ?_).symm
  rw [← Equiv.sum_comp e.symm fun b => P.linking o (e.symm i) b,
    ← Finset.add_sum_erase Finset.univ (fun j => P.linking o (e.symm i) (e.symm j))
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ
      (fun j => if i = j then 0 else P.linking o (e.symm i) (e.symm j)) (Finset.mem_univ i),
    if_pos rfl, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj).symm

/-- The colour `0` gives `0`, except on diagrams without components. -/
theorem coloredJones_zero_colour (P : PD) (o : P.Orientation) :
    coloredJones P o 0 = if Fintype.card P.Component = 0 then 1 else 0 := by
  split_ifs with h
  · have := Fintype.card_eq_zero_iff.1 h
    have h0 : P.numCrossings = 0 := by
      by_contra h0
      exact this.false (P.componentOf (⟨0, Nat.pos_of_ne_zero h0⟩, 0))
    have hl : P.loops = 0 := by
      by_contra hl
      exact this.false (P.loopComponent ⟨0, Nat.pos_of_ne_zero hl⟩)
    rw [coloredJones_of_numCrossings_eq_zero P o h0, hl, pow_zero]
  · obtain ⟨i⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero h)
    have he : (Fintype.piFinset fun _ : P.Component =>
        (Chebyshev.S ℤ[T;T⁻¹] (((0 : ℕ) : ℤ) - 1)).support) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun m hm => by simpa using Fintype.mem_piFinset.1 hm i
    rw [coloredJones, coloredJonesAt, polynomialBracketAt, he, Finset.sum_empty, mul_zero]

/-- **The coloured Jones polynomials are invariants of links.**  Two diagrams of isotopic oriented
links of the 3-sphere have the same coloured Jones polynomial, for every colour. -/
theorem coloredJones_eq_of_isotopic (hK : K.IsotopicB K') (hP : P.IsDiagramOfSphere o K)
    (hP' : P'.IsDiagramOfSphere o' K') (n : ℕ) : coloredJones P o n = coloredJones P' o' n := by
  obtain ⟨L₁, hL₁, D, ⟨comp, par, hM⟩, L, hL, hD⟩ := hP
  obtain ⟨L₁', hL₁', D', ⟨comp', par', hM'⟩, L', hL', hD'⟩ := hP'
  obtain ⟨e, he⟩ := hM.exists_componentEquiv
  obtain ⟨e', he'⟩ := hM'.exists_componentEquiv
  have hiso : L.IsotopicB L' := (hL.symm.trans
    (Knot.Link.isotopic_of_isotopic_toSphere ((hL₁.symm.trans hK).trans hL₁'))).trans hL'
  have hcard : Fintype.card P.Component = Fintype.card P'.Component :=
    Fintype.card_congr (e.trans e'.symm)
  rcases n with - | n
  · rw [coloredJones_zero_colour, coloredJones_zero_colour, hcard]
  · have hlk : ∑ i, ∑ j, (if i = j then 0 else P.linking o (e.symm i) (e.symm j)) =
        ∑ i, ∑ j, if i = j then 0 else P'.linking o' (e'.symm i) (e'.symm j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · rw [hM.linking_eq hD e he (e.symm.injective.ne h),
          hM'.linking_eq hD' e' he' (e'.symm.injective.ne h), hiso.linkingNumber_eq]
        simp only [Equiv.apply_symm_apply]
    have key := prod_mul_multiBracketAt_T_chebyshevS_eq (L := ⟨K, fun _ => 0⟩) rfl hM he hD hM' he'
      hD' hiso fun _ => n
    unfold coloredJones
    simp only [zero_sub, LinkPoly.prod_zpow_eq_zpow_sum, Finset.sum_neg_distrib] at key
    rw [coloredJonesAt_succ, coloredJonesAt_succ, hcard, writhe_eq_sum_add_sum e,
      writhe_eq_sum_add_sum e', hlk, neg_add, neg_add, zpow_add, zpow_add, Units.val_mul,
      Units.val_mul]
    linear_combination (((twistFactor (isUnit_T (R := ℤ) 1).unit n ^ (-∑ i, ∑ j, if i = j then 0
      else P'.linking o' (e'.symm i) (e'.symm j)) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        (-1) ^ (n * Fintype.card P'.Component)) * key

/-- Every braid has a word with a letter in every gap between two strands. -/
theorem exists_mk_eq_midCount_ne_zero {m : ℕ} (w : List (Fin (m + 1 - 1) × Bool)) :
    ∃ v : List (Fin (m + 1 - 1) × Bool), Braid.BraidGroup.mk (m + 1) (FreeGroup.mk v) =
      Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w) ∧
      ∀ g : Fin (m + 2), g ≠ 0 → g ≠ Fin.last (m + 1) → Lescop.midCount v g ≠ 0 := by
  refine ⟨(List.finRange (m + 1 - 1)).flatMap (fun i => [(i, true), (i, false)]) ++ w,
    congrArg _ ?_, fun g h0 hl => ?_⟩
  · induction List.finRange (m + 1 - 1) with
    | nil => rfl
    | cons i l ih =>
      exact (Quot.sound (FreeGroup.Red.Step.cons_not (x := i) (b := true))).trans ih
  · have hg : g.val - 1 < m + 1 - 1 := by
      have h1 : g.val ≠ 0 := fun h => h0 (Fin.ext h)
      have h2 : g.val ≠ m + 1 := fun h => hl (Fin.ext h)
      omega
    rw [Lescop.midCount, Lescop.midsBefore, List.take_length, ← Nat.pos_iff_ne_zero,
      List.countP_pos_iff]
    refine ⟨(⟨g.val - 1, hg⟩, true), List.mem_append_left _ (List.mem_flatMap.2
      ⟨_, List.mem_finRange _, List.mem_cons_self⟩), decide_eq_true (Fin.ext ?_)⟩
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h => h0 (Fin.ext h))

/-- **The coloured Jones polynomials from the R-matrix.**  The coloured Jones polynomial of a
diagram of a link with at least one component is the quantum integer `[n]` times the polynomial that
the R-matrix of the irreducible representation of dimension `n` of quantum `sl₂` attaches to the
link. -/
theorem coloredJones_eq_qInt_mul_ofLink
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    (hP : P.IsDiagramOfSphere o K) (n : ℕ) :
    coloredJones P o n = QuantumGroup.qInt ColoredJones.v n * ColoredJones.ofLink K n := by
  obtain ⟨L₀, hL₀⟩ := K.exists_isotopic_toSphere
  obtain ⟨m, w, hw⟩ := ColoredJones.exists_isClosure_mk L₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 (ColoredJones.one_le_of_isClosure hw))
  obtain ⟨u, L₁, hu, hL₁, hiso⟩ := id hw
  obtain ⟨v, hv, hgap⟩ := exists_mk_eq_midCount_ne_zero u
  obtain ⟨L₂, hL₂, hiso₂⟩ := hL₁.exists_isotopic_of_mk_eq hv.symm
  have hD : (Braid.closureDiagram v).IsDiagramOfSphere (Braid.closureOrientation v)
      L₂.toSphere := hL₂.isDiagramOf.toSphere
  have hv' : Braid.BraidGroup.mk (m + 1) (FreeGroup.mk v) =
      Braid.BraidGroup.mk (m + 1) (FreeGroup.mk w) := hv.trans hu
  rw [coloredJones_eq_of_isotopic (hL₀.trans (hiso₂.symm.trans hiso).toSphere.symm) hP hD]
  rcases n with - | N
  · rw [coloredJones_zero_colour, if_neg, Nat.cast_zero, QuantumGroup.qInt_zero, zero_mul]
    rw [hD.card_component]
    exact k.succ_ne_zero
  · have ht : (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 :=
      IsUnit.unit_spec _
    rw [ColoredJones.ofLink_eq_invert_normalized hw hL₀.symm, ← ColoredJones.invert_qInt,
      ← map_mul, ← ColoredJones.unnormalized_of_ne_zero _ m.succ_ne_zero,
      ← ColoredJones.unnormalized_congr _ _ hv', coloredJones, coloredJonesAt_succ,
      multiBracketAt_closure ht hgap,
      Braid.writhe_closureOrientation, ← ColoredJones.wordExponent_eq_exponentSum]
    obtain ⟨c, hc⟩ : ∃ c : ℤ, -ColoredJones.wordExponent v +
        (Fintype.card (Braid.closureDiagram v).Component + (m + 1)) = c + c := by
      obtain ⟨a, ha⟩ := Braid.even_numCycles_toPerm_add v
      obtain ⟨b, hb⟩ := ColoredJones.even_length_sub_wordExponent v
      rw [PD.card_component, Braid.numComponents_closureDiagram]
      exact ⟨a + b - v.length, by push_cast [← @Nat.cast_inj ℤ] at ha; linarith⟩
    have hsign : ((-1 : ℤ[T;T⁻¹]ˣ) ^ N) ^ (-ColoredJones.wordExponent v) *
        ((-1) ^ (N * Fintype.card (Braid.closureDiagram v).Component) *
          (-1) ^ (N * (m + 1))) = 1 := by
      rw [pow_mul, pow_mul, ← pow_add, ← zpow_natCast _ (_ + _), ← zpow_add, Nat.cast_add,
        Nat.cast_succ, hc, zpow_add, ← mul_zpow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_zpow]
    have h := congrArg Units.val hsign
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h
    have hexp : (((isUnit_T (R := ℤ) 1).unit ^ (N * (N + 2))) ^ (-ColoredJones.wordExponent v) :
        ℤ[T;T⁻¹]ˣ) =
          (isUnit_T (R := ℤ) 1).unit ^
            (-((((N + 1 : ℕ) : ℤ) ^ 2 - 1) * ColoredJones.wordExponent v)) := by
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    rw [ColoredJones.unnormalized, map_mul, invert_T, twistFactor, mul_zpow, hexp, Units.val_mul,
      val_zpow_eq_T ht, mul_one]
    linear_combination (LaurentPolynomial.T (-((((N + 1 : ℕ) : ℤ) ^ 2 - 1) *
      ColoredJones.wordExponent v)) * invert (ColoredJones.framed (N + 1) (m + 1) v)) * h

/-- The coloured Jones polynomial of the round circle is the quantum integer of the colour. -/
theorem coloredJones_roundCircle_eq_qInt (o : roundCircle.Orientation) (n : ℕ) :
    coloredJones roundCircle o n = QuantumGroup.qInt ColoredJones.v n := by
  rw [coloredJones_roundCircle, QuantumGroup.qInt_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [ColoredJones.val_v_zpow]; congr 1; ring

/-- **The reduced coloured Jones polynomials from the R-matrix.**  For a colour `n ≥ 1` the quotient
of the coloured Jones polynomial of a diagram of a link with at least one component by that of the
round circle is the polynomial, with the value `1` on the unknot, that the R-matrix of the
irreducible representation of dimension `n` of quantum `sl₂` attaches to the link. -/
theorem coloredJonesRatio_eq_ofLink
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    (hP : P.IsDiagramOfSphere o K) {n : ℕ} (hn : 1 ≤ n) :
    coloredJonesRatio P o n = toRatFunc (ColoredJones.ofLink K n) := by
  rw [coloredJonesRatio, coloredJones_eq_qInt_mul_ofLink hP, coloredJones_roundCircle_eq_qInt,
    map_mul, mul_div_cancel_left₀]
  rw [← coloredJones_roundCircle_eq_qInt roundCircleOrientation, coloredJones_roundCircle]
  exact (qDegree_toRatFunc_sum_range_T n hn).1

end FurtherNotions.ColouredJones
