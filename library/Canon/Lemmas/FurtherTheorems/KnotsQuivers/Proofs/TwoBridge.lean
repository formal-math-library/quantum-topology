/-
Two-bridge knots `b(p, s)` are rational, and `p` is odd.
-/
import Canon.Bridge.Proofs.Knot.TwoBridgeNumber
import Canon.Bridge.Proofs.Knot.TwoBridgeSufficiency
import Canon.Knot.RationalLink
import Canon.Knot.TwoBridgeLink
import Canon.Lemmas.Checks.CodeMoves.Reidemeister
import Canon.Lemmas.Checks.TwoBridgeClosure
import Canon.Lemmas.Checks.TwoBridgeUnwinding
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.FurtherTheory.RationalTangleClosures
import Canon.Lemmas.Knot.BridgeNumberInvariance

/-!
# The rational knot of a fraction

The knot of a fraction `p / s` is drawn by the denominator closure of a rational tangle whose last
band may have any number of crossings.  So it lies on a plat with two maxima.  A closed rational
tangle with an even denominator has two directions that agree on one closing arc and differ on the
other one, which no diagram of a knot has; so `p` is odd.

## Main results

* `FurtherTheorems.KnotsQuivers.exists_isDiagramOf_denominator`
* `FurtherTheorems.KnotsQuivers.isRationalLink_of_isTwoBridgeLink`
* `FurtherTheorems.KnotsQuivers.odd_of_isTwoBridgeLink`
-/

open scoped Manifold
open Canon.PlatModel Diagram Diagram.RationalJones Real

namespace FurtherTheorems.KnotsQuivers

/-- The link `b(p, s)` is drawn by the denominator closure of a rational tangle whose last band has
any given number of crossings. -/
theorem exists_isDiagramOf_denominator {n p : ℕ} {s : ℤ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : Knot.IsTwoBridgeLink p s K.toSphere) (x : ℤ) :
    ∃ a : List ℤ, HasValue a p (-s) ∧
      ∃ o, (denominator (rationalTangle (x :: a))).IsDiagramOf o K := by
  obtain ⟨-, b, hb, o, hK⟩ := Checks.TwoBridgeClosure.isTwoBridgeLink_iff_denominator.1 h
  refine ⟨0 :: b, ?_, (Checks.CodeMoves.exists_isDiagramOf_iff_of_reidemeisterEquivalent
    (Checks.TwoBridgeUnwinding.reidemeisterEquivalent_twoBridge x (0 :: b))).2
      ⟨o, PD.isDiagramOfSphere_toSphere_iff.1 hK⟩⟩
  unfold HasValue at hb ⊢
  simp only [fraction, zero_mul, zero_add]
  exact hb.symm

/-- The denominator closure of a rational tangle with a crossing has no component without
crossings if it draws a knot. -/
theorem loops_denominator_eq_zero {a : List ℤ}
    (h : (denominator (rationalTangle (1 :: a))).numComponentsB = 1) :
    (denominator (rationalTangle (1 :: a))).loops = 0 :=
  (((PD.numComponents_eq_one_iff _).1 h).resolve_left fun h0 => Nat.succ_ne_zero _ h0.1).2

/-- The denominator of the fraction of a rational tangle is odd if its denominator closure draws a
knot. -/
theorem odd_of_numComponents_denominator {a : List ℤ}
    (h : (denominator (rationalTangle (1 :: a))).numComponentsB = 1) :
    Odd (fraction (1 :: a)).2 := by
  have hl := loops_denominator_eq_zero h
  set b := 1 :: a
  by_contra hy
  rw [Int.not_odd_iff_even] at hy
  have hx : ¬ Even (fraction b).1 := fun hx => by
    have := (isCoprime_fraction b).isUnit_of_dvd' hx.two_dvd hy.two_dvd
    exact absurd (Int.isUnit_iff.1 this) (by decide)
  -- no arc joins two ends
  obtain ⟨h₁, h₂⟩ : (rationalTangle b).edge (Sum.inr endNW) ≠ Sum.inr endSW ∧
      (rationalTangle b).edge (Sum.inr endNE) ≠ Sum.inr endSE := by
    simp only [denominator, closeUp, Nat.add_eq_zero_iff, ite_eq_right_iff, one_ne_zero,
      imp_false] at hl
    have hne : endNE ≠ endNW ∧ endSE ≠ endNW ∧ endNE ≠ endSW ∧ endSE ≠ endSW := by decide
    exact ⟨hl.1.2, fun h => hl.2 (detach_of_pair (rationalTangle b).edge_edge h
      (Sum.inr_injective.ne hne.1) (Sum.inr_injective.ne hne.2.1) (Sum.inr_injective.ne hne.2.2.1)
      (Sum.inr_injective.ne hne.2.2.2))⟩
  have hT : ∀ e e', (rationalTangle b).edge (Sum.inr e) ≠ Sum.inr e' := fun e e' he => by
    have he' : (rationalTangle b).edge (Sum.inr e') = Sum.inr e := by
      rw [← he, (rationalTangle b).edge_edge]
    rcases (rationalAux_arcs true b).2 e e' he with ⟨-, h0⟩ | ⟨h', -⟩
    · exact hx (by rw [show (fraction b).1 = 0 from h0]; exact Even.zero)
    · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h₁ he, h₁ he', h₂ he, h₂ he']
  -- two directions that agree at the left ends and differ at the right ones
  have hdir : ∀ t : Bool, ∃ o : (denominator (rationalTangle b)).Orientation,
      ∀ d, ((rationalTangle b).edge (Sum.inr endNW) = Sum.inl d → o.out d = true) ∧
        ((rationalTangle b).edge (Sum.inr endNE) = Sum.inl d → o.out d = t) := fun t => by
    obtain ⟨out, hout, he⟩ := (FurtherTheory.exists_isDirection_rationalTangle_iff b fun e =>
      decide (e = endSW) || decide (e = if t then endSE else endNE)).2
        ((FurtherTheory.endsFit_iff (isCoprime_fraction b) _ _ _ _).2 (by
          rw [if_neg hx, if_pos hy]
          revert t
          decide))
    obtain ⟨o, ho⟩ := (FurtherTheory.exists_orientation_closeUp_iff (c := closePair false)
      (h := by decide) (hadj := by decide)
      (by decide : _ = endSW ∧ _ = endNW ∧ _ = endSE ∧ _ = endNE) hT _).2
        ⟨out, hout, fun _ => rfl, fun e => by
          rw [he, he]
          clear he
          revert t e
          decide⟩
    have key : ∀ e d, (rationalTangle b).edge (Sum.inr e) = Sum.inl d →
        o.out d = !out (Sum.inr e) := fun e d hd => by
      rw [← hout.1, hd, ho]
    refine ⟨o, fun d => ⟨fun hd => (key _ d hd).trans ?_, fun hd => (key _ d hd).trans ?_⟩⟩ <;>
      rw [he] <;> clear he <;> revert t <;> decide
  obtain ⟨o, ho⟩ := hdir true
  obtain ⟨o', ho'⟩ := hdir false
  have hend : ∀ e, ∃ d, (rationalTangle b).edge (Sum.inr e) = Sum.inl d := fun e => by
    rcases h : (rationalTangle b).edge (Sum.inr e) with d | e'
    exacts [⟨d, rfl⟩, (hT e e' h).elim]
  obtain ⟨d, hd⟩ := hend endNW
  obtain ⟨d', hd'⟩ := hend endNE
  rw [← PD.card_component, Fintype.card_eq_one_iff] at h
  obtain ⟨x, hx⟩ := h
  have := PD.eq_of_componentOf_eq _ (fun d => xor (o.out d) (o'.out d))
    (fun d => by simp [o.out_edge, o'.out_edge]) (fun d => by simp [o.out_opp, o'.out_opp])
    ((hx (PD.componentOf _ d)).trans (hx (PD.componentOf _ d')).symm)
  rw [(ho d).1 hd, (ho' d).1 hd, (ho d').2 hd', (ho' d').2 hd'] at this
  exact absurd this (by decide)

/-- A band of half twists about the middle of two neighbouring end points keeps the set of the four
end points. -/
theorem mapsTo_planeTwist (h : Bool) (k : ℤ) :
    Set.MapsTo (planeTwist (bandCentre h) k) endPoints endPoints := by
  have h1 : twistCutoff 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have h5 : twistCutoff 5 = 0 := smoothTransition.zero_of_nonpos (by norm_num)
  have hcos : cos (k * π) = 1 ∨ cos (k * π) = -1 := sin_eq_zero_iff_cos_eq.1 (sin_int_mul_pi k)
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change twistFun (bandCentre h) k (x, y) ∈ endPoints
  rcases sq_eq_one_iff.1 hx with rfl | rfl <;> rcases sq_eq_one_iff.1 hy with rfl | rfl <;>
    rcases hcos with hcos | hcos <;> cases h <;>
    norm_num [twistFun, bandCentre, endPoints, h1, h5, hcos]

/-- The half twists of a word permute the four end points. -/
theorem image_twistWord (h : Bool) (l : List ℤ) : twistWord h l '' endPoints = endPoints := by
  have hfin : endPoints.Finite :=
    ((Set.toFinite ({1, -1} ×ˢ {1, -1} : Set (ℝ × ℝ)))).subset fun p hp =>
      ⟨sq_eq_one_iff.1 hp.1, sq_eq_one_iff.1 hp.2⟩
  have hmaps : Set.MapsTo (twistWord h l) endPoints endPoints := by
    induction l generalizing h with
    | nil =>
      cases h
      · exact fun p hp => ⟨(neg_sq p.2).trans hp.2, hp.1⟩
      · exact fun p hp => hp
    | cons a l ih => exact fun p hp => mapsTo_planeTwist h (bandPower h a) (ih (!h) hp)
  exact ((hfin.injOn_iff_bijOn_of_mapsTo hmaps).1 (twistWord h l).injective.injOn).image_eq

/-- A code without directions is isomorphic to every code that is isomorphic to it. -/
theorem isIso_symm {D D' : Canon.UnorientedDiagram} (h : D.IsIso D') : D'.IsIso D := by
  obtain ⟨hc, e, r, he⟩ := h
  have htwo : ∀ (i : Fin 4) (t : Bool),
      i + (if t then 2 else 0) + (if t then 2 else 0) = i := by decide
  refine ⟨hc.symm, e.symm, fun c => r (e.symm c), fun ⟨c, i⟩ => ?_⟩
  have := he (e.symm c, i + if r (e.symm c) then 2 else 0)
  simp only [Equiv.apply_symm_apply, htwo] at this
  simp only [← this, Equiv.symm_apply_apply, htwo]

variable {p : ℕ} {s : ℤ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A link of period one isotopic, up to directions, to a link of period `2π` comes from one of
period `2π`. -/
theorem exists_toPeriodOne_eq {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {M : Canon.Link} (h : M.IsIsotopicUnoriented L.toPeriodOne) :
    ∃ A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      A.UnorientedEquivalent L ∧ A.toPeriodOne = M := by
  obtain ⟨r, e, -⟩ := id h
  obtain rfl : M.numComponents = n := Fin.equiv_iff_eq.1 ⟨e⟩
  refine ⟨.ofPeriodOne M (Equiv.refl _), ?_, Knot.Link.toPeriodOne_ofPeriodOne M⟩
  rwa [← Knot.Link.isIsotopicUnoriented_toPeriodOne_iff, Knot.Link.toPeriodOne_ofPeriodOne]

/-- The rational knot of a fraction has a position with two maxima. -/
theorem isRationalLink_of_isTwoBridgeLink (h : Knot.IsTwoBridgeLink p s K.toSphere) :
    Knot.IsRationalLink K := by
  obtain ⟨a, -, o, ho⟩ := exists_isDiagramOf_denominator h 1
  have hiso := isIso_denominatorClosure_rationalTangle (1 :: a)
  obtain ⟨L₀, hu, himg⟩ := Knot.TwoBridgeCover.exists_link_image_platSet_twistWord
    (ho.represents_toUnoriented (isIso_symm hiso))
    (hiso.1.trans (loops_denominator_eq_zero ho.numComponents_eq))
  obtain ⟨A, hA, rfl⟩ := exists_toPeriodOne_eq hu
  obtain ⟨hM, hnum⟩ := isMorse_and_numMaxima_eq_two (image_twistWord true _)
    (K := A.toPeriodOneKnot) himg
  have hAM : A.IsMorse := A.isMorse_toPeriodOne_iff.1 hM
  have hb : Knot.bridgeNumber K ≤ 2 := by
    have hA2 : Knot.bridgeNumber A ≤ 2 := Knot.bridgeNumber_le_of_isMorse (.refl A) hAM
      (hAM.encard_heightMaxima.trans (by rw [hnum]))
    rcases Knot.Link.unorientedEquivalent_iff.1 hA with h | h
    · rwa [← Knot.bridgeNumber_eq_of_isotopic h]
    · rwa [← Knot.bridgeNumber_eq_of_isotopic h, Knot.bridgeNumber_reverse]
  obtain ⟨K₁, h₁, h₂, h₃⟩ := Knot.exists_isMorse_encard_eq_bridgeNumber K
  refine ⟨Or.inl rfl, K₁, h₁, h₂, ?_⟩
  have hset : {q | ∃ i t, K₁ i t = q ∧ IsLocalMax (K₁.height i) t} = Knot.heightMaxima K₁ := by
    ext q
    exact ⟨fun ⟨i, t, ht⟩ => ⟨t, Subsingleton.elim i 0 ▸ ht⟩, fun ⟨t, ht⟩ => ⟨0, t, ht⟩⟩
  rw [hset, h₃]
  exact_mod_cast hb

/-- The numerator of the fraction of a rational knot is odd. -/
theorem odd_of_isTwoBridgeLink (h : Knot.IsTwoBridgeLink p s K.toSphere) : Odd p := by
  obtain ⟨a, ha, o, ho⟩ := exists_isDiagramOf_denominator h 1
  have hodd : Odd (fraction a).1 := odd_of_numComponents_denominator ho.numComponents_eq
  by_contra hp
  have hp2 : (2 : ℤ) ∣ p := by exact_mod_cast (Nat.not_odd_iff_even.1 hp).two_dvd
  have hs : Odd s := by
    by_contra hs
    have := h.1.isUnit_of_dvd' hp2 (Int.not_odd_iff_even.1 hs).two_dvd
    exact absurd (Int.isUnit_iff.1 this) (by decide)
  have := hodd.mul hs.neg
  rw [ha, Int.odd_mul] at this
  exact Int.not_even_iff_odd.2 this.2 (even_iff_two_dvd.2 hp2)

end FurtherTheorems.KnotsQuivers
