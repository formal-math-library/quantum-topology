/-
Other ways of writing the formula of the Kontsevich integral.
-/
import Canon.Lemmas.Kontsevich.MirrorImage
import Canon.Lemmas.Kontsevich.Reversal

/-!
# Other ways of writing the Kontsevich integral

Three changes in the formula of the Kontsevich integral that do not change its value.

## Main results

* `Kontsevich.integral.coefficient_eq_of_sign`: the signs of the feet may all be replaced by
  their opposites, because a chord has two feet.
* `Kontsevich.integral.coefficient_eq_of_isChord`: the two feet of the chords may be listed in the
  opposite order, because the summand is symmetric in them.
* `Kontsevich.integral.coefficient_eq_of_isRegularLevel`: the levels may be taken below the lowest
  point of the link as well, because there are no chords there.
* `Kontsevich.integral_eq_of_coefficient`: a series with the coefficients of the Kontsevich
  integral is the Kontsevich integral.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory Set

variable {n : ℕ}

/-- A series whose part of each degree has the coefficients of the Kontsevich integral of the
link `L` is the Kontsevich integral of `L`. -/
theorem integral_eq_of_coefficient
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {c : ℕ → OnCircles n → ℂ} (hc : ∀ m D, c m D = integral.coefficient L m D)
    {x : Completed ℂ n}
    (hx : ∀ m, (x m : ReducedSpace ℂ n) =
      ∑ᶠ (D : OnCircles n) (_ : D.order = m), c m D • ReducedSpace.of ℂ D) :
    x = integral L := by
  funext m
  apply Subtype.ext
  rw [hx m]
  simp only [hc]
  rfl

/-- In the Kontsevich integral the signs of the feet may all be replaced by their opposites: a
chord has two feet, and at a regular level the height has no critical point. -/
theorem integral.coefficient_eq_of_sign
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) {σ : Fin n × ℝ → ℂ}
    (hσ : ∀ p : Fin n × ℝ, deriv (L.height p.1) p.2 ≠ 0 → σ p = -integral.sign L p) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)},
        ∑ᶠ P ∈ {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ) |
            (∀ j, integral.IsChord L (τ j) (P j)) ∧
              ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D},
          ∏ j, (σ (P j).1 * σ (P j).2 * integral.chordForm L (P j)) =
      integral.coefficient L m D := by
  rw [integral.coefficient_eq]
  congr 1
  refine setIntegral_congr_fun (integral.measurableSet_levels L m) fun τ hτ => ?_
  refine finsum_mem_congr rfl fun P hP => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hσ _ ((hτ.2 j).2 _ _ (hP.1 j).2.2.1), hσ _ ((hτ.2 j).2 _ _ (hP.1 j).2.2.2.1)]
  ring

/-- In the Kontsevich integral the two feet of the chords may be listed in the opposite order:
the diagram of a pairing, the product of the two signs and the form of a chord do not depend on
the order of the two feet. -/
theorem integral.coefficient_eq_of_isChord
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) {C : ℝ → (Fin n × ℝ) × (Fin n × ℝ) → Prop}
    (hC : ∀ τ q, C τ q ↔ integral.IsChord L τ (q.2, q.1)) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)},
        ∑ᶠ P ∈ {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ) |
            (∀ j, C (τ j) (P j)) ∧
              ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D},
          ∏ j, (integral.sign L (P j).1 * integral.sign L (P j).2 * integral.chordForm L (P j)) =
      integral.coefficient L m D := by
  rw [integral.coefficient_eq]
  congr 1
  refine setIntegral_congr_fun (integral.measurableSet_levels L m) fun τ hτ => ?_
  have hinj : Function.Injective τ := hτ.1.injective
  have hD : ∀ Q : Fin m → (Fin n × ℝ) × (Fin n × ℝ), (∀ j, integral.IsChord L (τ j) (Q j)) →
      ofEndpoints (fun j b => bif b then (Q j).1 else (Q j).2) =
        ofEndpoints (fun j b => bif b then (Q j).2 else (Q j).1) := by
    intro Q hQ
    have h := ofEndpoints_swap_feet (fun j b => bif b then (Q j).2 else (Q j).1)
      (integral.feet_injective L hinj hQ)
    rw [← h]
    congr 1
    funext j b
    cases b <;> rfl
  refine finsum_mem_eq_of_bijOn (fun P j => ((P j).2, (P j).1)) ⟨?_, ?_, ?_⟩ fun P _ => ?_
  · rintro P ⟨hP, hPD⟩
    have hQ : ∀ j, integral.IsChord L (τ j) ((P j).2, (P j).1) := fun j => (hC _ _).1 (hP j)
    exact ⟨hQ, (hD _ hQ).symm.trans hPD⟩
  · intro P _ Q _ h
    funext j
    have h1 := congrFun h j
    exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
  · rintro Q ⟨hQ, hQD⟩
    refine ⟨fun j => ((Q j).2, (Q j).1), ⟨fun j => (hC _ _).2 (hQ j), ?_⟩, rfl⟩
    exact (hD Q hQ).trans hQD
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← integral.chordForm_swap L (P j).2 (P j).1]
    ring

/-- In the Kontsevich integral the levels may be taken below the lowest point of the link as
well: there are no chords below the lowest point, and the level of the lowest point is
critical. -/
theorem integral.coefficient_eq_of_isRegularLevel
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) {R : ℝ → Prop}
    (hR : ∀ τ, R τ ↔ (∃ q : Fin n × ℝ, τ < L.height q.1 q.2) ∧
      ∀ (i : Fin n) (s : ℝ), L.height i s = τ → deriv (L.height i) s ≠ 0) :
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)},
        ∑ᶠ P ∈ {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ) |
            (∀ j, integral.IsChord L (τ j) (P j)) ∧
              ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D},
          ∏ j, (integral.sign L (P j).1 * integral.sign L (P j).2 * integral.chordForm L (P j)) =
      integral.coefficient L m D := by
  rw [integral.coefficient_eq]
  congr 1
  have hopen : IsOpen {τ : ℝ | R τ} := by
    have h : {τ : ℝ | R τ} = (⋃ q : Fin n × ℝ, Iio (L.height q.1 q.2)) ∩
        {τ : ℝ | ∃ (i : Fin n) (s : ℝ), L.height i s = τ ∧ deriv (L.height i) s = 0}ᶜ := by
      ext τ
      simp only [hR, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_Iio, mem_compl_iff, not_exists,
        not_and]
    rw [h]
    exact (isOpen_iUnion fun q => isOpen_Iio).inter
      (integral.isClosed_setOf_criticalValue L).isOpen_compl
  have hmeas : MeasurableSet {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)} := by
    have h : {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)} =
        (⋂ i : Fin m, ⋂ j : Fin m, {τ : Fin m → ℝ | i < j → τ j < τ i}) ∩
          ⋂ j : Fin m, (fun τ : Fin m → ℝ => τ j) ⁻¹' {t | R t} := by
      ext τ
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
      exact ⟨fun h => ⟨fun i j hij => h.1 hij, h.2⟩, fun h => ⟨fun i j hij => h.1 i j hij, h.2⟩⟩
    rw [h]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
      (MeasurableSet.iInter fun j => ?_)
    · by_cases hij : i < j
      · simp only [hij, forall_true_left]
        exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
      · simp [hij]
    · exact hopen.measurableSet.preimage (measurable_pi_apply j)
  have hsub : integral.levels L m ⊆ {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)} := by
    rintro τ ⟨h1, h2⟩
    refine ⟨h1, fun j => (hR _).2 ⟨?_, (h2 j).2⟩⟩
    obtain ⟨-, q, -, hq⟩ := (h2 j).1
    exact ⟨q, hq⟩
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsub fun τ hτ => ?_
  obtain ⟨⟨h1, h2⟩, h3⟩ := hτ
  have h4 : ∃ j, ¬ integral.IsRegularLevel L (τ j) := by
    by_contra hcon
    push Not at hcon
    exact h3 ⟨h1, hcon⟩
  obtain ⟨j, hj⟩ := h4
  obtain ⟨⟨q, hq⟩, hreg⟩ := (hR _).1 (h2 j)
  have hlow : ∀ p : Fin n × ℝ, τ j ≤ L.height p.1 p.2 := by
    intro p
    by_contra hp
    exact hj ⟨⟨p, q, not_le.1 hp, hq⟩, hreg⟩
  have hempty : {P : Fin m → (Fin n × ℝ) × (Fin n × ℝ) |
      (∀ j, integral.IsChord L (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D} = ∅ := by
    ext P
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hP
    exfalso
    have hfoot := (hP j).2.2.1
    refine hreg _ _ hfoot (IsLocalMin.deriv_eq_zero ?_)
    exact Filter.Eventually.of_forall fun s => by
      rw [hfoot]
      exact hlow ((P j).1.1, s)
  rw [hempty]
  exact finsum_mem_empty

end Kontsevich
