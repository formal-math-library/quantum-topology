/-
Real parts of terms of the Kontsevich integrals of knots.
-/
import Canon.Lemmas.ChordDiagram.RealPart
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Kontsevich.KnotInvariant
import Canon.Lemmas.Kontsevich.Rationality.Final
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.KZAssociatorAxioms
import Canon.Lemmas.StrandChord.RationalPart

/-!
# Real parts of terms of the Kontsevich integrals of knots

The terms of the normalised Kontsevich integral of a knot are rational combinations of classes
of chord diagrams, so each of them is the image of its real part, a class of diagrams with real
coefficients. The rationality of the Kontsevich integral of Morse links
(`Kontsevich.isRational_of_isAssociator`) is stated from two facts about associators: the
Knizhnik–Zamolodchikov associator is an associator, and there is a rational associator. Both are
supplied here, and the result is read for knots, Morse or not.

This file also gives the real parts of the terms that are known in closed form: the normalised
integral of the trivial knot and of the left trefoil, the Kontsevich integral of the hump and of
the round unknot, and the final integral of the trivial knot.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Knot StrandChord

/-- **The normalised Kontsevich integral of a knot is rational.** For every knot in `ℝ³`, Morse
or not, each term of the normalised Kontsevich integral is a combination, with rational
coefficients, of classes of chord diagrams. -/
theorem isRational_normalizedIntegral_knot
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (normalizedIntegral K).IsRational := by
  obtain ⟨K', h, hK'⟩ := K.exists_isotopic_isMorse
  rw [normalizedIntegral_eq_of_isotopicB h]
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_rational_associator_of_isAssociator IsAssociator.kzAssociator
  exact (isRational_of_isAssociator IsAssociator.kzAssociator ⟨Ψ, hΨ, hΨ'⟩ K' hK').2.2.1

/-- The normalised Kontsevich integral of the trivial knot is one. -/
theorem normalizedIntegral_unknot_eq_one : normalizedIntegral Knot.unknot = 1 := by
  rw [normalizedIntegral_eq_of_isotopicB Invariance.unknot_isotopic_roundUnknot,
    normalizedIntegral_of_isMorse isMorse_roundUnknot]
  show Completed.connectedSum 0
    (Ring.inverse (integral hump) ^ (numCritical roundUnknot 0 / 2 - 1)) (integral roundUnknot)
      = 1
  rw [numCritical_roundUnknot, Invariance.integral_roundUnknot]
  show Ring.inverse (integral hump) ^ 0 * (1 : Completed ℂ 1) = 1
  rw [pow_zero, mul_one]

/-- The real part of the unit of the algebra of chord diagrams on the circle is the unit. -/
theorem _root_.ChordDiagram.ReducedSpace.realPart_one :
    ReducedSpace.realPart 1 (1 : ReducedSpace ℂ 1) = 1 := by
  rw [ReducedSpace.one_eq_of, ReducedSpace.realPart_of, ReducedSpace.one_eq_of]

/-- The real parts of the terms of the unit series: one in degree zero, zero in the other
degrees. -/
theorem realPart_one_apply (m : ℕ) :
    ReducedSpace.realPart 1 ((1 : Completed ℂ 1) m : ReducedSpace ℂ 1) =
      if m = 0 then 1 else 0 := by
  rw [Completed.one_apply]
  split_ifs
  · exact ReducedSpace.realPart_one
  · exact map_zero _

/-- The real parts of the terms of the normalised integral of the trivial knot: one in degree
zero, zero in the other degrees. -/
theorem realPart_normalizedIntegral_unknot (m : ℕ) :
    ReducedSpace.realPart 1 (normalizedIntegral Knot.unknot m : ReducedSpace ℂ 1) =
      if m = 0 then 1 else 0 := by
  rw [normalizedIntegral_unknot_eq_one, realPart_one_apply]

/-- The real parts of the terms of the Kontsevich integral of the round unknot: one in degree
zero, zero in the other degrees. -/
theorem realPart_integral_roundUnknot (m : ℕ) :
    ReducedSpace.realPart 1 (integral roundUnknot m : ReducedSpace ℂ 1) =
      if m = 0 then 1 else 0 := by
  rw [Invariance.integral_roundUnknot, realPart_one_apply]

/-- The real part of the term of degree two of the normalised integral of the left trefoil is
the diagram of two crossing chords. -/
theorem realPart_normalizedIntegral_leftTrefoil_two :
    ReducedSpace.realPart 1 (normalizedIntegral leftTrefoil 2 : ReducedSpace ℂ 1) =
      ReducedSpace.of ℝ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [normalizedIntegral_leftTrefoil_apply_two, ReducedSpace.realPart_of]

/-- The real part of the term of degree two of the Kontsevich integral of the hump is `1/24`
times the diagram of two crossing chords. -/
theorem realPart_integral_hump_two :
    ReducedSpace.realPart 1 (integral hump 2 : ReducedSpace ℂ 1) =
      (1 / 24 : ℝ) • ReducedSpace.of ℝ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [integral_hump_apply_two, ReducedSpace.realPart_smul_of]
  congr 1
  norm_num

/-- The real part of the term of degree two of the final integral of the trivial knot is
`-1/24` times the diagram of two crossing chords. -/
theorem realPart_finalIntegral_unknot_two :
    ReducedSpace.realPart 1 (finalIntegral Knot.unknot 2 : ReducedSpace ℂ 1) =
      (-1 / 24 : ℝ) • ReducedSpace.of ℝ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  rw [finalIntegral_eq_of_isotopicB Invariance.unknot_isotopic_hump,
    finalIntegral_hump_apply_two, ReducedSpace.realPart_smul_of]
  congr 1
  norm_num

/-- **The terms of the normalised integral are real.** Every term of the normalised Kontsevich
integral of a knot is a combination of classes of chord diagrams of its degree with rational
coefficients, and its real part is the same combination in the space of chord diagrams with
real coefficients. -/
theorem exists_rat_normalizedIntegral_eq
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ) :
    ∃ c : OnCircles 1 →₀ ℚ, (∀ D ∈ c.support, D.order = m) ∧
      (normalizedIntegral K m : ReducedSpace ℂ 1) =
        (c.sum fun D q => (q : ℂ) • ReducedSpace.of ℂ D) ∧
      ReducedSpace.realPart 1 (normalizedIntegral K m : ReducedSpace ℂ 1) =
        c.sum fun D q => (q : ℝ) • ReducedSpace.of ℝ D := by
  obtain ⟨c, hc, h⟩ := isRational_normalizedIntegral_knot K m
  have h' : (normalizedIntegral K m : ReducedSpace ℂ 1) =
      c.sum fun D q => (q : ℂ) • ReducedSpace.of ℂ D := by
    rw [h]
    refine Finsupp.sum_congr fun D _ => ?_
    rw [eq_ratCast]
  refine ⟨c, hc, h', ?_⟩
  rw [h, ReducedSpace.realPart_sum_ratCast]

end Kontsevich

end
