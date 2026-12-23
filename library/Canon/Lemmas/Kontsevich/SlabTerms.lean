/-
Terms of small degree of an integral of Kontsevich type for a knot: sums of chord diagrams with at
most two chords, the integrand in degree zero, and the integral of the hump in degree two.
-/
import Canon.Lemmas.Kontsevich.SlabLevels
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.ChordDiagram.UnitCounit

/-!
# Terms of small degree of the Kontsevich integral of a knot

The term of degree `m` of the Kontsevich integral of a knot is a combination of the classes of the
chord diagrams with `m` chords on a circle, modulo the four-term relations and the diagrams with
an isolated chord. For `m ≤ 2` such a combination has at most one term, whatever its coefficients
are.

## Main results

* `ChordDiagram.ReducedSpace.finsum_order_zero`, `ChordDiagram.ReducedSpace.finsum_order_one`,
  `ChordDiagram.ReducedSpace.finsum_order_two`: a combination of the classes of the diagrams with
  zero, one or two chords is a multiple of the unit, zero, or a multiple of the class of two
  crossing chords.
* `Kontsevich.integral.setIntegral_integrand_zero`: the integral of the integrand in degree
  zero.
* `Kontsevich.integral.setIntegral_eq_zero_of_not_between`: the integral over sequences of levels
  with a level at which the knot has no chord vanishes.
* `Kontsevich.integral.setIntegral_levels_cross_of_eq_hump`: the integral of the integrand of two
  crossing chords over the regular levels of the hump is `-π² / 6`;
  `Kontsevich.integral.setIntegral_noncritical_cross_of_eq_hump`: so is its integral over the
  increasing pairs of non-critical heights of a set that contains the heights of the hump.
-/

open scoped Manifold

noncomputable section

namespace ChordDiagram

/-- A combination of the classes of the chord diagrams without chords on a circle is a multiple
of the unit: there is one such diagram. -/
theorem ReducedSpace.finsum_order_zero (c : OnCircles 1 → ℂ) :
    ∑ᶠ (D : OnCircles 1) (_ : D.order = 0), c D • ReducedSpace.of ℂ D
      = c (OnCircles.mk (fun _ => []) isCode_empty) • (1 : ReducedSpace ℂ 1) := by
  rw [finsum_eq_single _ (OnCircles.mk (fun _ => []) isCode_empty)]
  · rw [finsum_eq_if, if_pos ((OnCircles.order_eq_zero_iff_eq_mk_empty _).2 rfl),
      ReducedSpace.one_eq_of]
  · intro D hD
    rw [finsum_eq_if, if_neg fun h => hD ((OnCircles.order_eq_zero_iff_eq_mk_empty D).1 h)]

/-- A combination of the classes of the chord diagrams with one chord on a circle vanishes modulo
the diagrams with an isolated chord. -/
theorem ReducedSpace.finsum_order_one (c : OnCircles 1 → ℂ) :
    ∑ᶠ (D : OnCircles 1) (_ : D.order = 1), c D • ReducedSpace.of ℂ D = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro D
  rw [finsum_eq_if]
  split_ifs with h
  · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ
      (Kontsevich.hasIsolatedChord_of_order_eq_one h), smul_zero]
  · rfl

/-- A combination of the classes of the chord diagrams with two chords on a circle is, modulo the
diagrams with an isolated chord, a multiple of the class of the two crossing chords. -/
theorem ReducedSpace.finsum_order_two (c : OnCircles 1 → ℂ) :
    ∑ᶠ (D : OnCircles 1) (_ : D.order = 2), c D • ReducedSpace.of ℂ D
      = c (OnCircles.mk ![[0, 1, 0, 1]] (by decide))
        • ReducedSpace.of ℂ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := by
  have key : ∀ D ∈ OnCircles.ofOrder 1 2,
      D = OnCircles.mk ![[0, 1, 0, 1]] (by decide) ∨ D.HasIsolatedChord := by decide
  rw [finsum_eq_single _ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))]
  · rw [finsum_eq_if, if_pos (by decide)]
  · intro D hD
    rw [finsum_eq_if]
    split_ifs with h'
    · rcases key D (OnCircles.mem_ofOrder.2 h') with h'' | h''
      · exact absurd h'' hD
      · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ h'', smul_zero]
    · rfl

end ChordDiagram

namespace Kontsevich

open ChordDiagram MeasureTheory Set

variable {n : ℕ}

/-- In degree zero the integrand of the Kontsevich integral is one at the diagram without chords
and zero at the other diagrams: there is one pairing, the empty one. -/
theorem integral.integrand_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D : OnCircles n) (τ : Fin 0 → ℝ) :
    integral.integrand L 0 D τ = if D = OnCircles.mk (fun _ => []) isCode_empty then 1 else 0 := by
  unfold integral.integrand
  by_cases hD : D = OnCircles.mk (fun _ => []) isCode_empty
  · rw [if_pos hD]
    have h : integral.pairings L D τ = univ := by
      ext P
      simp only [integral.pairings, mem_ofPred_eq, mem_univ, iff_true]
      exact ⟨fun j => j.elim0, by rw [ofEndpoints_zero, hD]⟩
    rw [h, finsum_mem_univ, finsum_eq_single _ (default : Fin 0 → (Fin n × ℝ) × (Fin n × ℝ))]
    · simp [integral.weight]
    · intro P hP
      exact absurd (Subsingleton.elim P default) hP
  · rw [if_neg hD]
    have h : integral.pairings L D τ = ∅ := by
      ext P
      simp only [integral.pairings, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ h
      exact hD (by rw [← h, ofEndpoints_zero])
    rw [h, finsum_mem_empty]

/-- The integral of the integrand of degree zero of the Kontsevich integral over a non-empty set
of sequences of no levels is one at the diagram without chords and zero at the other diagrams. -/
theorem integral.setIntegral_integrand_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (D : OnCircles n) {S : Set (Fin 0 → ℝ)} (hS : S.Nonempty) :
    ∫ τ in S, integral.integrand L 0 D τ
      = if D = OnCircles.mk (fun _ => []) isCode_empty then 1 else 0 := by
  have hS' : S = univ := by
    obtain ⟨τ, hτ⟩ := hS
    exact eq_univ_of_forall fun σ => Subsingleton.elim τ σ ▸ hτ
  rw [hS', Measure.restrict_univ]
  simp only [integral.integrand_zero]
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [integral_const, hv]
  simp

/-- The integral of the integrand of the Kontsevich integral over a set of sequences of levels
vanishes if each sequence has a level that is not critical and does not lie strictly between two
heights of the link. -/
theorem integral.setIntegral_eq_zero_of_not_between
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    (D : OnCircles n) {S : Set (Fin m → ℝ)}
    (hS : ∀ τ ∈ S, ∃ j, (∀ (i : Fin n) (s : ℝ), L.height i s = τ j → deriv (L.height i) s ≠ 0) ∧
      ¬ ∃ p q : Fin n × ℝ, L.height p.1 p.2 < τ j ∧ τ j < L.height q.1 q.2) :
    ∫ τ in S, integral.integrand L m D τ = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => ?_
  obtain ⟨j, hcrit, hbet⟩ := hS τ hτ
  exact integral.integrand_eq_zero_of_not_between L D j hcrit hbet

/-- The integral, over the decreasing pairs of regular levels, of the integrand of the diagram of
two crossing chords in the Kontsevich integral of a knot with the height `sin s + cos² s - 1/2`
and the complex coordinate `cos s` of the hump is `-π² / 6`. -/
theorem integral.setIntegral_levels_cross_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ)) :
    ∫ τ in integral.levels K 2,
        integral.integrand K 2 (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) τ
      = -((Real.pi : ℂ) ^ 2 / 6) := by
  have key := integral_cross_of_eq_hump K.height (integral.planar K) hh hz (by decide)
  simp only [integral.levels, integral.integrand, integral.pairings, integral.weight,
    integral.IsRegularLevel, integral.IsChord, integral.sign, integral.slope, integral.chordForm]
  exact key

/-- The integral of the integrand of the diagram of two crossing chords in the Kontsevich integral
of a knot with the height and the complex coordinate of the hump, over the increasing pairs of
non-critical heights of a measurable set `U`, is `-π² / 6` as soon as `U` contains the heights
strictly between the lowest and the highest point of the hump. -/
theorem integral.setIntegral_noncritical_cross_of_eq_hump
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hh : ∀ i, K.height i = humpHeight) (hz : ∀ i s, integral.planar K i s = (Real.cos s : ℂ))
    {U : Set ℝ} (hU : MeasurableSet U) (hsub : Ioo (-3 / 2 : ℝ) (3 / 4) ⊆ U) :
    ∫ τ in {τ : Fin 2 → ℝ | StrictMono τ ∧ ∀ j, τ j ∈ U ∧
        ∀ s : ℝ, K.height 0 s = τ j → deriv (K.height 0) s ≠ 0},
        integral.integrand K 2 (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) τ
      = -((Real.pi : ℂ) ^ 2 / 6) := by
  rw [integral.setIntegral_noncritical_eq_setIntegral_levels K hU ?_ 2,
    integral.setIntegral_levels_cross_of_eq_hump K hh hz]
  rintro t ⟨⟨p, q, hp, hq⟩, -⟩
  rw [hh] at hp hq
  exact hsub ⟨lt_of_le_of_lt (le_humpHeight p.2) hp, lt_of_lt_of_le hq (humpHeight_le q.2)⟩

end Kontsevich

end
