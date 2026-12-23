import Canon.Bridge.Proofs.ColoredJones.DiagramIndependence
import Canon.Bridge.Proofs.KnotPolynomial.BraidJones
import Canon.Bridge.Proofs.Braid.Closure
import Canon.Lemmas.ColoredJones.MurakamiPolynomial
import Canon.Other.Proofs.Lemmas.Braid.Closure.AscendingFramed
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ClosureValues
import Canon.Topology.Knot.ColoredJones.Murakami

/-!
# Values of the coloured Jones polynomial of a link

The coloured Jones polynomial of an oriented link is computed in two ways: from the brackets of
the cables of a diagram, and, for a braid with the given closure, from the R-matrix of the
irreducible representation of the quantum group.  The two have the same values.

## Main results

* `Published3.Links.coloredJones_eq_of_represents`: two diagrams of one oriented link have the
  same coloured Jones polynomials.
* `Published3.Links.coloredJones_closureDiagram`: the polynomial of the diagram of a closed braid
  is the state sum of the braid word with the variable inverted, up to a sign.
* `Published3.Links.coloredJonesPolynomial_eq_div`: the polynomial of the R-matrix is this state
  sum divided by the value of the unknot.
* `Published3.Links.reducedColoredJonesValue_eq_coloredJonesPolynomialAt`: the values at `exp θ`
  of the two polynomials of one link agree.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold

namespace Published3.Links

open Canon Canon.LinkDiagram Canon.SpatialFramedLink

/-- A product of powers of one unit is the power of the sum of the exponents. -/
theorem prod_zpow_eq {G ι : Type*} [CommGroup G] (s : Finset ι) (u : G) (f : ι → ℤ) :
    ∏ i ∈ s, u ^ f i = u ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

/-- The sign and the power of the variable by which a colour changes under a change of framing. -/
theorem twist_zpow (n d : ℤ) :
    (((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n - 1)) *
        (isUnit_T (R := ℤ) 1).unit ^ ((n - 1) * (n - 1) + 2 * (n - 1))) ^ d : ℤ[T;T⁻¹]ˣ) :
      ℤ[T;T⁻¹]) = C ((((n - 1) * d).negOnePow : ℤˣ) : ℤ) * T ((n ^ 2 - 1) * d) := by
  have hz : ∀ z : ℤ, (((-1 : ℤ[T;T⁻¹]ˣ) ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C (z.negOnePow : ℤ) := by
    intro z
    rcases Int.even_or_odd z with hz | hz
    · simp [hz.neg_one_zpow, Int.negOnePow_even z hz]
    · simp [hz.neg_one_zpow, Int.negOnePow_odd z hz]
  rw [mul_zpow, Units.val_mul, ← zpow_mul, ← zpow_mul, hz, LinkPoly.val_unit_T_zpow]
  congr 2
  ring

/-- **The coloured Jones polynomial is an invariant of oriented links**: two diagrams of one link
of `ℝ³` have the same coloured Jones polynomials, the same colour lying on all components. -/
theorem coloredJones_eq_of_represents {D D' : LinkDiagram} {L : Link} (h : D.Represents L)
    (h' : D'.Represents L) (n : ℤ) : D'.coloredJones n = D.coloredJones n := by
  classical
  obtain ⟨M, hM, hproj⟩ := h
  obtain ⟨M', hM', hproj'⟩ := h'
  obtain ⟨W⟩ := hproj.nonempty_drawing
  obtain ⟨W'⟩ := hproj'.nonempty_drawing
  obtain ⟨e, ψ, r, hr⟩ := hM.symm.trans hM'
  obtain ⟨g, hg, hn⟩ := exists_framingNumber_eq_apply M
    fun i => (M'.blackboard W'.generic.immersed).framingNumber (e i)
  have hvia : (⟨M, g, hg⟩ : SpatialFramedLink).IsIsotopicVia
      (M'.blackboard W'.generic.immersed) e :=
    isIsotopicVia_of_framingNumber_eq (F := ⟨M, g, hg⟩)
      (G := M'.blackboard W'.generic.immersed) e ψ r hr fun i => (hn i).symm
  have hrep : D'.RepresentsFramed (⟨M, g, hg⟩ : SpatialFramedLink) :=
    ⟨M', W'.toVisits.isProjectionOf, SpatialFramedLink.IsIsotopic.symm ⟨e, hvia⟩⟩
  have hrep₀ : D.RepresentsFramed (M.blackboard W.generic.immersed) :=
    ⟨M, W.toVisits.isProjectionOf, SpatialFramedLink.isIsotopic_refl _⟩
  obtain ⟨σ, hσ⟩ := W.exists_coloredBracket_eq hrep
  have hd : ∑ x, ((⟨M, g, hg⟩ : SpatialFramedLink).framingNumber (W.componentEquiv x) -
      D.selfWrithe x) = D'.writhe - D.writhe := by
    rw [hrep.writhe_eq, hrep₀.writhe_eq, Finset.sum_sub_distrib]
    have h1 : ∑ x, (⟨M, g, hg⟩ : SpatialFramedLink).framingNumber (W.componentEquiv x) =
        ∑ i, (⟨M, g, hg⟩ : SpatialFramedLink).framingNumber i :=
      Equiv.sum_comp W.componentEquiv _
    have h2 : ∑ x, D.selfWrithe x =
        ∑ i, (M.blackboard W.generic.immersed).framingNumber i :=
      Fintype.sum_equiv W.componentEquiv _ _ fun x => W.selfWrithe_eq_framingNumber x
    rw [h1, h2]
    show _ = _ + 2 * M.totalLinkingNumber - (_ + 2 * M.totalLinkingNumber)
    ring
  have key := hσ fun _ => n - 1
  rw [← Units.coe_prod, prod_zpow_eq, hd, twist_zpow] at key
  rw [coloredJones, coloredJones]
  refine (congrArg (_ * ·) key).trans ?_
  have hs : ((((n - 1) * (1 + D'.writhe)).negOnePow : ℤˣ) : ℤ) *
      ((((n - 1) * (D'.writhe - D.writhe)).negOnePow : ℤˣ) : ℤ) =
      ((((n - 1) * (1 + D.writhe)).negOnePow : ℤˣ) : ℤ) := by
    rw [← Units.val_mul, ← Int.negOnePow_add]
    congr 1
    rw [Int.negOnePow_eq_iff]
    exact ⟨(n - 1) * (D'.writhe - D.writhe), by ring⟩
  rw [← hs, map_mul, show -((n ^ 2 - 1) * D.writhe) = -((n ^ 2 - 1) * D'.writhe) +
    (n ^ 2 - 1) * (D'.writhe - D.writhe) by ring, T_add]
  ring

/-- The coloured Jones polynomial of the closure of a braid word, a link of any number of
components, is that of the word with `T` inverted, up to a sign. -/
theorem coloredJones_closureDiagram {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : ℕ) :
    (BraidWord.closureDiagram w).coloredJones n =
      C (((((n : ℤ) - 1) * (1 + ColoredJones.wordExponent w + m)).negOnePow : ℤˣ) : ℤ) *
        invert (ColoredJones.unnormalized n m w) := by
  rcases le_or_gt 2 m with h2 | h1
  · set v := BraidWord.cancellingPairs m ++ w with hv
    have hof : BraidGroup.ofWord v = BraidGroup.ofWord w :=
      (BraidWord.ofWord_cancellingPairs_append w).1
    have hmk : Braid.BraidGroup.mk m (FreeGroup.mk v) = Braid.BraidGroup.mk m (FreeGroup.mk w) :=
      (Braid.ofWord_eq_presentedGroup_mk v).symm.trans
        (hof.trans (Braid.ofWord_eq_presentedGroup_mk w))
    have hrep : (BraidWord.closureDiagram v).Represents (BraidWord.closedLink w) :=
      ⟨_, BraidWord.isIsotopic_closedLink_of_ofWord_eq hof.symm,
        BraidWord.isProjectionOf_closedLink v⟩
    have hrep' : (BraidWord.closureDiagram w).Represents (BraidWord.closedLink w) :=
      (BraidWord.isProjectionOf_closedLink w).represents
    rw [coloredJones_eq_of_represents hrep hrep', ColoredJones.coloredJones_closureDiagram_link v
      (by omega) (BraidWord.isTouched_cancellingPairs_append h2 w)
      (BraidWord.isAscending_cancellingPairs_append w), ColoredJones.unnormalized_congr n m hmk,
      ColoredJones.wordExponent_congr hmk]
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => by
      have := x.1.isLt
      omega
    exact ColoredJones.coloredJones_of_coloredBracket _
      (ColoredJones.coloredBracket_closureDiagram_nil n)

/-- The number of strands of a braid word has the parity of the number of components of its
closure and of the exponent sum. -/
theorem negOnePow_strands {m : ℕ} (w : List (Fin (m - 1) × Bool)) (n : ℤ) :
    (n * ((BraidWord.closureDiagram w).numComponents - 1)).negOnePow =
      (n * (1 + ColoredJones.wordExponent w + m)).negOnePow := by
  have h : (-1 : ℚ) ^ m = (-1) ^ ((BraidWord.closureDiagram w).numComponents +
      (BraidWord.closureDiagram w).numCrossings) := by
    rcases m with _ | k
    · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => Fin.elim0 x.1
      have h0 : (BraidWord.closureDiagram ([] : BraidWord 0)).numComponents = 0 := by
        by_contra hne
        exact absurd (BraidWord.pos_of_numComponents_closureDiagram_ne_zero
          ([] : BraidWord 0) hne) (lt_irrefl 0)
      exact (congrArg (fun j : ℕ => (-1 : ℚ) ^ (j + 0)) h0).symm
    · exact neg_one_pow_strands w
  rw [pow_add, ← LinkDiagram.neg_one_zpow_writhe,
    ColoredJones.writhe_closureDiagram_eq_wordExponent] at h
  have hz : ∀ z : ℤ, (((-1 : ℚ) ^ z = 1) ↔ Even z) := fun z =>
    ⟨fun h1 => by
      by_contra hne
      rw [(Int.not_even_iff_odd.1 hne).neg_one_zpow] at h1
      norm_num at h1, fun h1 => h1.neg_one_zpow⟩
  have he : Even (((BraidWord.closureDiagram w).numComponents : ℤ) +
      ColoredJones.wordExponent w + m) := by
    rw [← hz, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast, ← h,
      ← mul_pow]
    norm_num
  rw [Int.negOnePow_eq_iff]
  obtain ⟨k, hk⟩ := he
  exact ⟨n * ((BraidWord.closureDiagram w).numComponents - 1 - k), by linear_combination -n * hk⟩

/-- The value of the negative of a rational function. -/
theorem ratFunc_eval_neg (a : ℂ) (x : RatFunc ℚ) :
    RatFunc.eval (Rat.castHom ℂ) a (-x) = -RatFunc.eval (Rat.castHom ℂ) a x := by
  have hdvd : ∀ y : RatFunc ℚ, (-y).denom ∣ y.denom := fun y =>
    (RatFunc.denom_dvd y.denom_ne_zero).2 ⟨-y.num, by
      rw [map_neg, neg_div, RatFunc.num_div_denom]⟩
  have hd : (-x).denom = x.denom :=
    Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom _) (RatFunc.monic_denom _)
      (associated_of_dvd_dvd (hdvd x) (by simpa using hdvd (-x)))
  have hn : (-x).num = -x.num := by
    have h := RatFunc.num_denom_neg x
    rw [hd] at h
    exact mul_right_cancel₀ x.denom_ne_zero h
  rw [RatFunc.eval, RatFunc.eval, hd, hn, Polynomial.eval₂_neg, neg_div]

/-- The value of a Laurent polynomial at the inverse of the indeterminate. -/
theorem eval₂_inv_X (p : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ)⁻¹
      p = intLaurentToRatFunc (invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | C_mul_T n a =>
    rw [map_mul, map_mul, invert_C, invert_T, intLaurentToRatFunc, map_mul, eval₂_C, eval₂_T,
      eval₂_C, eval₂_T, inv_zpow, zpow_neg]

/-- The element `{N}` of the field of rational functions is `{1}` times a quantum integer. -/
theorem murakamiBracket_eq_mul (N : ℕ) :
    ColoredJones.murakamiBracket (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) N =
      ColoredJones.murakamiBracket (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) 1 *
        intLaurentToRatFunc (bracketQInt N) := by
  have h := sub_inv_mul_qNat (QHolonomicity.bracketUnit ^ 2) N
  rw [MelvinMorton.intLaurentToRatFunc_bracketQInt, qInt_natCast]
  have e : ∀ z : ℤ, QHolonomicity.bracketUnit ^ (2 * z) = (QHolonomicity.bracketUnit ^ 2) ^ z :=
    fun z => by rw [zpow_mul, zpow_ofNat]
  refine Eq.trans ?_ (h.symm.trans (congrArg (· * _) ?_))
  · rw [ColoredJones.murakamiBracket, ← mul_neg]
    exact congrArg₂ (fun a b : (RatFunc ℚ)ˣ => (a : RatFunc ℚ) - b) (e _) (e _)
  · rw [ColoredJones.murakamiBracket, ← mul_neg]
    exact (congrArg₂ (fun a b : (RatFunc ℚ)ˣ => (a : RatFunc ℚ) - b) ((e 1).trans (zpow_one _))
      ((e (-1)).trans (zpow_neg_one _))).symm

/-- The polynomial of the R-matrix is the polynomial of the state sum with `T` inverted, divided
by the value of the unknot. -/
theorem coloredJonesPolynomial_eq_div {m N : ℕ} (w : List (Fin (m - 1) × Bool)) :
    ColoredJones.coloredJonesPolynomial N m w =
      intLaurentToRatFunc (invert (ColoredJones.unnormalized N m w)) /
        intLaurentToRatFunc (bracketQInt N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : ∀ u : (RatFunc ℚ)ˣ, ColoredJones.murakamiBracket u ((0 : ℕ) : ℤ) = 0 := fun u => by
      simp [ColoredJones.murakamiBracket]
    have h1 : intLaurentToRatFunc (bracketQInt ((0 : ℕ) : ℤ)) = 0 := by
      simp [bracketQInt, qInt, qNat]
    rw [ColoredJones.coloredJonesPolynomial, h0, h1, div_zero, div_zero, mul_zero]
  · have hq : intLaurentToRatFunc (bracketQInt N) ≠ 0 := right_ne_zero_of_mul
      (murakamiBracket_eq_mul N ▸ ColoredJones.murakamiBracket_X_ne_zero N hN)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => Fin.elim0 x.1
      have h1 := ColoredJones.murakamiBracket_X_ne_zero 1 le_rfl
      rw [ColoredJones.unnormalized_zero_strands, map_one, map_one,
        ColoredJones.coloredJonesPolynomial, murakamiBracket_eq_mul]
      have h2 : ColoredJones.murakamiPartialTraces 0 (ColoredJones.murakamiWordMatrix
          (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) N 0 [] *
          Matrix.of fun x y => ∏ t : Fin 0, ColoredJones.murakamiMu
            (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) N (x t) (y t)) = 1 := by
        rw [ColoredJones.murakamiPartialTraces_eq_trace]
        simp [ColoredJones.murakamiWordMatrix, Matrix.trace]
      rw [h2]
      simp only [List.map_nil, List.sum_nil, neg_zero, zpow_zero, one_mul]
      rw [div_mul_eq_div_div, div_self (by exact_mod_cast h1)]
    · have hb : intLaurentToRatFunc (invert (_root_.QuantumGroup.qInt ColoredJones.v (N : ℤ))) =
          intLaurentToRatFunc (bracketQInt N) := by
        rw [ColoredJones.invert_qInt, bracketQInt, _root_.QuantumGroup.otherQInt_eq]
        congr 2
        exact Units.ext rfl
      rw [ColoredJones.coloredJonesPolynomial_eq_eval₂_normalized N m hN.ne' hm.ne', eval₂_inv_X,
        ColoredJones.unnormalized_of_ne_zero N hm.ne', map_mul, map_mul, hb,
        mul_div_cancel_left₀ _ hq]

/-- **Values of the coloured Jones polynomial of a link.**  Let the oriented code `D` be a diagram
of a closure of the braid word `w` on `m` strands.  Then the value at `q = exp θ` of the coloured
Jones polynomial of `D`, computed from the brackets of its cables, is the value at
`r = exp (θ / 4)` of the polynomial of the word, computed from the R-matrix. -/
theorem reducedColoredJonesValue_eq_coloredJonesPolynomialAt {m k : ℕ}
    {w : List (Fin (m - 1) × Bool)} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀) {D : LinkDiagram}
    (hD : D.Represents L₀.toPeriodOne) (N : ℕ) (θ : ℂ) :
    D.reducedColoredJonesValue N θ =
      ColoredJones.coloredJonesPolynomialAt N m w (Complex.exp (θ / 4)) := by
  have hw := h.closureDiagram_represents
  have hn : D.numComponents = (BraidWord.closureDiagram w).numComponents :=
    hD.numComponents_eq.trans hw.numComponents_eq.symm
  have ha : algebraMap ℚ ℂ = Rat.castHom ℂ := RingHom.ext_rat _ _
  rw [reducedColoredJonesValue, reducedColoredJones, coloredJones_eq_of_represents hw hD,
    coloredJones_closureDiagram, hn, negOnePow_strands, ColoredJones.coloredJonesPolynomialAt, ha,
    coloredJonesPolynomial_eq_div, map_mul, mul_div_assoc]
  rcases Int.even_or_odd (((N : ℤ) - 1) * (1 + ColoredJones.wordExponent w + m)) with hz | hz
  · simp [Int.negOnePow_even _ hz]
  · simp [Int.negOnePow_odd _ hz, ratFunc_eval_neg]

end Published3.Links

end
