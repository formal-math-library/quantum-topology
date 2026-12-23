import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.SameType
import Canon.Knot.TwoBridgeLink
import Canon.Lemmas.Diagram.RationalFraction
import Canon.Lemmas.FurtherTheory.RationalTangleDirections
import Canon.Lemmas.Links2.Proofs.TwoBridge.FreeCircles
import Canon.Other.Proofs.Lemmas.Knot.SmallDiagramUnknot

/-!
# Two-bridge links of a given type

A link of period one is two-bridge of type `p, m` (`Canon.Link.IsTwoBridgeOfType`) when it is drawn
by the denominator closure of a rational tangle of value `n / p` with `m ≡ n` or `m n ≡ 1` modulo
`p`. This is the official unoriented two-bridge link `b(p, -m)` (`Knot.IsTwoBridgeLink`) of the
sphere; the sign comes from the other closure, by which the official links are drawn.

## Main results

* `Published2.Links.TwoBridge.represents_of_congr`: the denominator closures of two rational tangles
  with congruent or inverse values draw the same links.
* `Published2.Links.TwoBridge.isTwoBridgeOfType_iff`
-/

open scoped Manifold
open Metric
open Canon (continuedFractionPair)
open Canon.PlatModel (platSet twistWord)
open Canon.UnorientedVirtualTangleDiagram (rationalTangle denominatorClosure)
open Knot (IsTwoBridgeLink)
open Knot.Link (ofPeriodOne)

namespace Published2.Links.TwoBridge

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The denominator closure of a rational tangle is, for some directions, an official diagram of a
link exactly when its unoriented code represents the link in period one. -/
theorem exists_isDiagramOf_denominator_iff {l : List ℤ} :
    (∃ o, (Diagram.denominator (Diagram.rationalTangle l)).IsDiagramOf o L) ↔
      (denominatorClosure (rationalTangle l)).Represents L.toPeriodOne := by
  rw [Diagram.PD.exists_isDiagramOf_iff_represents]
  exact ⟨fun h => h.of_isIso (Diagram.isIso_denominatorClosure_rationalTangle l).symm,
    fun h => h.of_isIso (Diagram.isIso_denominatorClosure_rationalTangle l)⟩

/-- The numerator closure of a rational tangle, turned over, is the denominator closure of the
reflected tangle, so it is for some directions a diagram of the same links. -/
theorem exists_isDiagramOf_numerator_iff {l : List ℤ} :
    (∃ o, (Diagram.numerator (Diagram.rationalTangle l)).IsDiagramOf o L) ↔
      (denominatorClosure (rationalTangle (0 :: l.map Neg.neg))).Represents L.toPeriodOne := by
  have hturn : ∀ {P : Diagram.PD}, (∃ o, P.IsDiagramOf o L) → ∃ o, P.turnOver.IsDiagramOf o L :=
    fun ⟨_, ho⟩ => ⟨_, ho.turnOver⟩
  have hiso := (Diagram.numerator_rationalTangle_turnOver_iso l).isIso_toUnoriented
  rw [← exists_isDiagramOf_denominator_iff]
  constructor
  · intro h
    rw [Diagram.PD.exists_isDiagramOf_iff_represents]
    exact (Diagram.PD.exists_isDiagramOf_iff_represents.1 (hturn h)).of_isIso hiso
  · intro h
    rw [Diagram.PD.exists_isDiagramOf_iff_represents] at h
    have h' := hturn (Diagram.PD.exists_isDiagramOf_iff_represents.2 (h.of_isIso hiso.symm))
    rwa [Diagram.PD.turnOver_turnOver] at h'

/-- The unoriented links `b(p, -m)` are those drawn by the denominator closures of the rational
tangles of value `m / p`. -/
theorem isTwoBridgeLink_neg_toSphere_iff {p : ℕ} {m : ℤ} :
    IsTwoBridgeLink p (-m) L.toSphere ↔ IsCoprime (p : ℤ) m ∧
      ∃ l : List ℤ, (continuedFractionPair l).1 * p = (continuedFractionPair l).2 * m ∧
        (denominatorClosure (rationalTangle l)).Represents L.toPeriodOne := by
  have hs : ∀ {P : Diagram.PD} {o}, P.IsDiagramOfSphere o L.toSphere ↔ P.IsDiagramOf o L :=
    ⟨fun ⟨L', hL', hP⟩ => hP.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere hL').symm,
      fun h => ⟨L, .refl _, h⟩⟩
  simp only [IsTwoBridgeLink, hs, IsCoprime.neg_right_iff, exists_isDiagramOf_numerator_iff,
    Diagram.HasValue]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨_, ?_, h⟩
    obtain ⟨ε, hε, e⟩ := Diagram.fraction_map_neg a
    rw [← fraction_eq_continuedFractionPair]
    simp only [Diagram.fraction, e]
    linear_combination ε * ha
  · rintro ⟨l, hl, h⟩
    refine ⟨(0 :: l).map Neg.neg, ?_, ?_⟩
    · obtain ⟨ε, hε, e⟩ := Diagram.fraction_map_neg (0 :: l)
      rw [e]
      simp only [Diagram.fraction, fraction_eq_continuedFractionPair]
      linear_combination ε * hl
    · rw [show ((0 :: l).map Neg.neg).map Neg.neg = 0 :: l by simp]
      exact exists_isDiagramOf_denominator_iff.1 (exists_isDiagramOf_denominator_iff (l := l).2 h)

/-- Every denominator closure of a rational tangle draws a link. -/
theorem exists_represents (l : List ℤ) :
    ∃ (k : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
      (denominatorClosure (rationalTangle l)).Represents L.toPeriodOne := by
  obtain ⟨k, m, v, hv⟩ :=
    (Diagram.denominator (Diagram.rationalTangle l)).isPlanar.exists_isDiagramOfPolygons
  obtain ⟨o, L, hL, -⟩ := hv.exists_isDiagramOf one_pos one_pos
  exact ⟨k, L, exists_isDiagramOf_denominator_iff.1 ⟨o, hL⟩⟩

/-- A link drawn by the denominator closure of a rational tangle without free circle lies, up to
isotopy, directions and order, on the plat of the twist word. -/
theorem exists_carrier_eq_platSet {l : List ℤ}
    (h : (denominatorClosure (rationalTangle l)).Represents L.toPeriodOne)
    (hf : (denominatorClosure (rationalTangle l)).numFreeCircles = 0) :
    ∃ A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.UnorientedEquivalent A ∧ A.carrier = platSet (twistWord true l) := by
  obtain ⟨M, hu, himg⟩ := Knot.TwoBridgeCover.exists_link_image_platSet_twistWord h hf
  obtain ⟨r, hr⟩ := id hu
  have hn : M.numComponents = n := hr.numComponents_eq
  subst hn
  refine ⟨ofPeriodOne M (Equiv.refl _), ?_, ?_⟩
  · rw [← Knot.Link.isIsotopicUnoriented_toPeriodOne_iff, Knot.Link.toPeriodOne_ofPeriodOne]
    exact hu.symm
  · rw [← himg, Knot.Link.carrier_ofPeriodOne]

/-- The denominator closures of two rational tangles of values `a / p` and `a' / p`, with `a' ≡ a`
or `a a' ≡ 1` modulo `p`, draw the same links, if they have no free circles. -/
theorem represents_of_represents {l l' : List ℤ} (ε : ℤˣ)
    (h : (denominatorClosure (rationalTangle l)).Represents L.toPeriodOne)
    (hf : (denominatorClosure (rationalTangle l)).numFreeCircles = 0)
    (hf' : (denominatorClosure (rationalTangle l')).numFreeCircles = 0)
    (hn : (continuedFractionPair l').2 = ε * (continuedFractionPair l).2)
    (ha : (continuedFractionPair l).2 ∣
        ε * (continuedFractionPair l').1 - (continuedFractionPair l).1 ∨
      (continuedFractionPair l).2 ∣
        ε * (continuedFractionPair l').1 * (continuedFractionPair l).1 - 1) :
    (denominatorClosure (rationalTangle l')).Represents L.toPeriodOne := by
  obtain ⟨k, L', h'⟩ := exists_represents l'
  obtain ⟨A, hA, hAc⟩ := exists_carrier_eq_platSet h hf
  obtain ⟨A', hA', hAc'⟩ := exists_carrier_eq_platSet h' hf'
  obtain ⟨g, hg, hgi⟩ := Knot.TwoBridgeCover.exists_isotopicB_refl_image_platSet l l' ε hn ha
  have he : Knot.OrientationPreservingEquivalent A.toSphere.carrier A'.toSphere.carrier := by
    refine ⟨g, Knot.TwoBridgeCover.isOrientationPreserving_of_isotopicB_refl hg isOpen_univ
      fun _ => rfl, ?_⟩
    rw [Knot.Link.carrier_toSphere, Knot.Link.carrier_toSphere, hAc, hAc']
    exact hgi
  obtain rfl := Knot.Link.eq_of_orientationPreservingEquivalent _ _ he
  refine h'.of_isIsotopicUnoriented (Knot.Link.isIsotopicUnoriented_toPeriodOne_iff.2
    ((hA.trans (Knot.Link.unorientedEquivalent_toSphere_iff.1 ?_)).trans hA'.symm).symm)
  exact Knot.Link.unorientedEquivalent_of_orientationPreservingEquivalent _ _ he

/-- A denominator closure that is a knot diagram with at most one crossing draws the unknots. -/
theorem represents_iff_isUnknot {l : List ℤ} {M : Canon.Link}
    (hk : (denominatorClosure (rationalTangle l)).IsKnotDiagram)
    (hc : (denominatorClosure (rationalTangle l)).numCrossings ≤ 1) :
    (denominatorClosure (rationalTangle l)).Represents M ↔ M.IsUnknot := by
  refine ⟨fun h => h.isUnknot_of_numCrossings_le_one hk hc, fun h => ?_⟩
  obtain ⟨k, L, hL⟩ := exists_represents l
  exact hL.of_isIsotopicUnoriented
    ((hL.isUnknot_of_numCrossings_le_one hk hc).trans (Canon.Link.IsIsotopicUnoriented.symm h))

/-- The denominator closures of the rational tangles with an integral value draw the unknots. -/
theorem represents_iff_isUnknot_of_isUnit {l : List ℤ} (hl : IsUnit (continuedFractionPair l).2) :
    (denominatorClosure (rationalTangle l)).Represents L.toPeriodOne ↔ L.toPeriodOne.IsUnknot := by
  obtain ⟨ε, hε⟩ := hl
  have hu : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rcases numFreeCircles_eq_zero_or (hε ▸ ε.ne_zero) with hf | ⟨h0, -⟩
  · have h1 : (denominatorClosure (rationalTangle [1])).IsKnotDiagram := by
      change (denominatorClosure (rationalTangle [1])).numComponents = 1
      decide
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (represents_iff_isUnknot h1 (by decide))
    · exact represents_of_represents ε h hf (by decide) (by simp [continuedFractionPair, ← hε, hu])
        (Or.inl (hε ▸ ε.isUnit.dvd))
    · exact represents_of_represents ε h (by decide) hf (by simp [continuedFractionPair, hε])
        (Or.inl (by simp [continuedFractionPair]))
  · have h1 : (denominatorClosure (rationalTangle [0])).IsKnotDiagram := by
      change (denominatorClosure (rationalTangle [0])).numComponents = 1
      decide
    rw [← represents_iff_isUnknot h1 (by decide), ← exists_isDiagramOf_denominator_iff,
      ← exists_isDiagramOf_denominator_iff, h0]
    exact Iff.rfl

/-- The denominator closures of two rational tangles of values `a / p` and `a' / p`, with `p ≠ 0`
and `a' ≡ a` or `a a' ≡ 1` modulo `p`, draw the same links. -/
theorem represents_of_congr {l l' : List ℤ} (ε : ℤˣ) (h2 : (continuedFractionPair l).2 ≠ 0)
    (hn : (continuedFractionPair l').2 = ε * (continuedFractionPair l).2)
    (ha : (continuedFractionPair l).2 ∣
        ε * (continuedFractionPair l').1 - (continuedFractionPair l).1 ∨
      (continuedFractionPair l).2 ∣
        ε * (continuedFractionPair l').1 * (continuedFractionPair l).1 - 1)
    (h : (denominatorClosure (rationalTangle l)).Represents L.toPeriodOne) :
    (denominatorClosure (rationalTangle l')).Represents L.toPeriodOne := by
  by_cases hl : IsUnit (continuedFractionPair l).2
  · exact (represents_iff_isUnknot_of_isUnit (hn ▸ ε.isUnit.mul hl)).2
      ((represents_iff_isUnknot_of_isUnit hl).1 h)
  have key : ∀ {l : List ℤ}, (continuedFractionPair l).2 ≠ 0 →
      ¬ IsUnit (continuedFractionPair l).2 →
        (denominatorClosure (rationalTangle l)).numFreeCircles = 0 := fun {l} h2 hl =>
    (numFreeCircles_eq_zero_or h2).resolve_right fun ⟨_, h1⟩ => hl (by
      have h := Diagram.isCoprime_fraction l
      rwa [fraction_eq_continuedFractionPair, h1, isCoprime_zero_left] at h)
  exact represents_of_represents ε h (key h2 hl)
    (key (hn ▸ mul_ne_zero ε.ne_zero h2) (by rwa [hn, Units.isUnit_units_mul])) hn ha

/-- The terms of a continued fraction of the value `m / p`, for coprime `m` and `p`, are `m` and `p`
up to a common sign. -/
theorem exists_units_continuedFractionPair_eq {p m : ℤ} (hc : IsCoprime p m) {l : List ℤ}
    (hl : (continuedFractionPair l).1 * p = (continuedFractionPair l).2 * m) :
    ∃ σ : ℤˣ, continuedFractionPair l = (σ * m, σ * p) := by
  rw [← fraction_eq_continuedFractionPair] at hl ⊢
  rcases eq_or_ne m 0 with rfl | hm
  · have hp : IsUnit p := isCoprime_zero_right.1 hc
    have h1 : (Diagram.fraction l).1 = 0 := by simpa [hp.ne_zero] using hl
    have h2 : IsUnit (Diagram.fraction l).2 :=
      isCoprime_zero_left.1 (h1 ▸ Diagram.isCoprime_fraction l)
    exact ⟨h2.unit * hp.unit, Prod.ext (by simp [h1]) (by
      simp [mul_assoc, Int.isUnit_mul_self hp])⟩
  · exact Diagram.exists_units_fraction_eq hm hc.symm hl

/-- A link of space is, in period one, two-bridge of type `p, m` exactly when in the sphere it is
the official unoriented two-bridge link `b(p, -m)`. -/
theorem isTwoBridgeOfType_toPeriodOne_iff {p : ℕ} {m : ℤ} :
    L.toPeriodOne.IsTwoBridgeOfType p m ↔ IsTwoBridgeLink p (-m) L.toSphere := by
  rw [isTwoBridgeLink_neg_toSphere_iff]
  constructor
  · rintro ⟨l, h, hv⟩
    obtain ⟨ε, h2, hm⟩ : ∃ ε : ℤˣ, (continuedFractionPair l).2 = ε * p ∧
        ((p : ℤ) ∣ m - ε * (continuedFractionPair l).1 ∨
          (p : ℤ) ∣ m * (ε * (continuedFractionPair l).1) - 1) := by
      rcases hv with ⟨h2, h⟩ | ⟨h2, h⟩
      · exact ⟨1, by simp [h2], by simpa using h⟩
      · exact ⟨-1, by simp [h2], h.imp (fun h => by simpa using h) fun h => by
          simpa [neg_add, sub_eq_add_neg, add_comm] using h.neg_right⟩
    have hu : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hpm : IsCoprime (p : ℤ) m := by
      rcases hm with ⟨c, hc⟩ | ⟨c, hc⟩
      · have h := (Diagram.isCoprime_fraction l).symm
        rw [fraction_eq_continuedFractionPair, h2] at h
        rw [show m = ε * (continuedFractionPair l).1 + p * c by linear_combination hc]
        exact ((isCoprime_mul_unit_left_right ε.isUnit _ _).2
          ((isCoprime_mul_unit_left_left ε.isUnit _ _).1 h)).add_mul_left_right c
      · exact ⟨-c, ε * (continuedFractionPair l).1, by linear_combination hc⟩
    refine ⟨hpm, ?_⟩
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨l, by simp [h2], h⟩
    obtain ⟨l', hl'⟩ := FurtherTheory.exists_hasValue hpm.symm
    rw [fraction_eq_continuedFractionPair] at hl'
    obtain ⟨σ, hσ⟩ := exists_units_continuedFractionPair_eq hpm hl'
    have hs : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    refine ⟨l', hl', represents_of_congr (σ * ε) (by simp [h2, hp.ne']) ?_ ?_ h⟩
    · rw [h2, hσ]
      push_cast
      linear_combination -(σ * p) * hu
    · rw [h2, hσ, ε.isUnit.mul_left_dvd, ε.isUnit.mul_left_dvd]
      push_cast
      rcases hm with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact Or.inl ⟨ε * c, by
          linear_combination ε * hc + ε * m * hs + (continuedFractionPair l).1 * hu⟩
      · exact Or.inr ⟨c, by
          linear_combination hc + ε * m * (continuedFractionPair l).1 * hs⟩
  · rintro ⟨hc, l, hl, h⟩
    obtain ⟨σ, hσ⟩ := exists_units_continuedFractionPair_eq hc hl
    refine ⟨l, h, ?_⟩
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact Or.inl ⟨by simp [hσ], Or.inl (by simp [hσ])⟩
    · exact Or.inr ⟨by simp [hσ], Or.inl (by simp [hσ])⟩

/-- A link of period one is two-bridge of type `p, m` exactly when, with period `2π` and in the
sphere, it is the official unoriented two-bridge link `b(p, -m)`. -/
theorem isTwoBridgeOfType_iff {p : ℕ} {m : ℤ} {M : Canon.Link} :
    M.IsTwoBridgeOfType p m ↔ IsTwoBridgeLink p (-m) (ofPeriodOne M (Equiv.refl _)).toSphere := by
  rw [← isTwoBridgeOfType_toPeriodOne_iff, Knot.Link.toPeriodOne_ofPeriodOne]

end Published2.Links.TwoBridge
