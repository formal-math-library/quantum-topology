/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.EndpointsOrder
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.SplitDeframe
import Canon.Lemmas.Kontsevich.FramedLimit.ChordFamily
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# Iterated integrals of finite families of moving chords

Let the forms of a finite family of moving chords be integrable and the feet measurable.  Then the
iterated integral with the values of a function of chord diagrams converges, and it is the sum
over the chord diagrams of the value times the integral of the words with this diagram.

## Main results

* `ChordFamily.integrable_integrand`: the integrand of a word is integrable.
* `ChordFamily.value_eq_sum`: the sum over the chord diagrams.
* `ChordFamily.map_term`: a linear form on the class `F.term m` is the iterated integral with the
  values of the linear form.
* `ChordFamily.term_zero`, `ChordFamily.onlyOn_term_one`: the terms of degree zero and one.
-/

open ChordDiagram MeasureTheory

noncomputable section

namespace Kontsevich.FramedLimit.ChordFamily

variable {E : Type*} (F : ChordFamily E) {m : ℕ}

/-- The chord diagram of a word of `m` chords has `m` chords. -/
theorem order_diagram (w : Fin m → E) (τ : Fin m → ℝ) : (F.diagram w τ).order = m :=
  order_ofEndpoints _

/-- The heights at which the chord diagram of a word lies in a given set form a measurable set:
the diagram depends only on the order of the feet. -/
theorem measurableSet_diagram_mem (hfoot : ∀ q b, Measurable (F.foot q b)) (w : Fin m → E)
    (S : Set (OnCircles 1)) : MeasurableSet {τ | F.diagram w τ ∈ S} := by
  set R : (Fin m → ℝ) → (Fin m × Bool) → (Fin m × Bool) → Prop := fun τ x y =>
    F.foot (w x.1) x.2 (τ x.1) ≤ F.foot (w y.1) y.2 (τ y.1) with hR
  have hcongr : ∀ τ τ', R τ = R τ' → F.diagram w τ = F.diagram w τ' := fun τ τ' h =>
    ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' _ =>
      iff_of_eq (congrFun (congrFun h (j, s)) (j', s'))
  have hset : {τ | F.diagram w τ ∈ S} = ⋃ r ∈ R '' {τ | F.diagram w τ ∈ S}, R ⁻¹' {r} := by
    ext τ
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop,
      exists_eq_right']
    exact ⟨fun h => ⟨τ, h, rfl⟩, fun ⟨τ', h, h'⟩ => by
      rw [Set.mem_ofPred_eq] at h ⊢
      rwa [hcongr τ τ' h'.symm]⟩
  rw [hset]
  refine MeasurableSet.biUnion (Set.toFinite _).countable fun r _ => ?_
  have hr : R ⁻¹' {r} = ⋂ x, ⋂ y, {τ | R τ x y ↔ r x y} := by
    ext τ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h x y => by rw [h], fun h => funext fun x => funext fun y => propext (h x y)⟩
  rw [hr]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y => ?_
  have hxy : MeasurableSet {τ | R τ x y} :=
    measurableSet_le ((hfoot _ _).comp (measurable_pi_apply _))
      ((hfoot _ _).comp (measurable_pi_apply _))
  by_cases h : r x y
  · simpa only [h, iff_true] using hxy
  · simp only [h, iff_false]
    exact hxy.compl

/-- A function of the chord diagram of a word is a measurable function of the heights. -/
theorem measurable_comp_diagram (hfoot : ∀ q b, Measurable (F.foot q b)) (w : Fin m → E)
    {X : Type*} [MeasurableSpace X] (g : OnCircles 1 → X) :
    Measurable fun τ => g (F.diagram w τ) :=
  fun t _ => F.measurableSet_diagram_mem hfoot w (g ⁻¹' t)

/-- The product of the forms of a word is integrable. -/
theorem integrable_prod_form (hform : ∀ q, Integrable (F.form q)) (w : Fin m → E) :
    Integrable fun τ : Fin m → ℝ => ∏ j, F.form (w j) (τ j) :=
  Integrable.fintype_prod (f := fun j => F.form (w j)) fun j => hform (w j)

/-- The integrand of a word with the values of a function of chord diagrams is integrable. -/
theorem integrable_integrand (hform : ∀ q, Integrable (F.form q))
    (hfoot : ∀ q b, Measurable (F.foot q b)) (w : Fin m → E) (g : OnCircles 1 → ℂ) :
    Integrable fun τ : Fin m → ℝ => (∏ j, F.form (w j) (τ j)) * g (F.diagram w τ) := by
  refine (F.integrable_prod_form hform w).mul_bdd
    (c := ∑ D ∈ (OnCircles.finite_order 1 m).toFinset, ‖g D‖)
    (F.measurable_comp_diagram hfoot w g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  exact Finset.single_le_sum (f := fun D => ‖g D‖) (fun D _ => norm_nonneg _)
    ((OnCircles.finite_order 1 m).mem_toFinset.2 (F.order_diagram w τ))

variable [Fintype E]

/-- The iterated integral with the values of a function of chord diagrams is the sum over the
chord diagrams of the value times the integral of the words with this diagram. -/
theorem value_eq_sum (hform : ∀ q, Integrable (F.form q))
    (hfoot : ∀ q b, Measurable (F.foot q b)) (m : ℕ) (g : OnCircles 1 → ℂ) :
    F.value m g = ∑ D ∈ (OnCircles.finite_order 1 m).toFinset,
      F.value m (Set.indicator {D} fun _ => 1) * g D := by
  classical
  have hw : ∀ w : Fin m → E,
      ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, (∏ j, F.form (w j) (τ j)) * g (F.diagram w τ) =
        ∑ D ∈ (OnCircles.finite_order 1 m).toFinset,
          (∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, (∏ j, F.form (w j) (τ j)) *
            Set.indicator {D} (fun _ => 1) (F.diagram w τ)) * g D := by
    intro w
    simp only [← integral_mul_const]
    rw [← integral_finsetSum _ fun D _ =>
      ((F.integrable_integrand hform hfoot w _).integrableOn).mul_const _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    simp only
    rw [Finset.sum_eq_single (F.diagram w τ)]
    · simp
    · intro D _ hD
      rw [Set.indicator_of_notMem (by simpa using hD.symm), mul_zero, zero_mul]
    · exact fun h => absurd ((OnCircles.finite_order 1 m).mem_toFinset.2 (F.order_diagram w τ)) h
  unfold value
  rw [Finset.sum_congr rfl fun w _ => hw w, Finset.sum_comm]
  exact Finset.sum_congr rfl fun D _ => (Finset.sum_mul _ _ _).symm

/-- The class of the iterated integral is a finite sum over the chord diagrams with `m` chords. -/
theorem term_eq_sum (m : ℕ) :
    F.term m = ∑ D ∈ (OnCircles.finite_order 1 m).toFinset,
      F.value m (Set.indicator {D} fun _ => 1) • Space.of ℂ D :=
  finsum_mem_eq_finite_toFinset_sum _ (OnCircles.finite_order 1 m)

/-- A linear form on the class of the iterated integral is the iterated integral with the values
of the linear form. -/
theorem map_term (hform : ∀ q, Integrable (F.form q)) (hfoot : ∀ q b, Measurable (F.foot q b))
    (m : ℕ) (φ : Space ℂ 1 →ₗ[ℂ] ℂ) : φ (F.term m) = F.value m fun D => φ (Space.of ℂ D) := by
  rw [F.value_eq_sum hform hfoot, term_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun D _ => by rw [map_smul, smul_eq_mul]

/-- The term of degree zero is the diagram without chords. -/
theorem term_zero : F.term 0 = Space.ofWords ℂ fun _ => [] := by
  have hcode : IsCode (fun _ : Fin 1 => ([] : List ℕ)) := fun _ _ ha => absurd ha List.not_mem_nil
  have hD : ∀ (w : Fin 0 → E) (τ : Fin 0 → ℝ), F.diagram w τ = OnCircles.mk _ hcode := by
    intro w τ
    refine ofEndpoints_eq_mk hcode fun c => ?_
    simp [endpointWords]
  have hval : ∀ g, F.value 0 g = g (OnCircles.mk _ hcode) := by
    intro g
    have huniv : {τ : Fin 0 → ℝ | StrictAnti τ} = Set.univ :=
      Set.eq_univ_of_forall fun τ => Subsingleton.strictAnti τ
    simp only [value, hD, huniv, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      Measure.restrict_univ]
    rw [volume_pi, Measure.pi_of_empty, integral_dirac]
    simp
  rw [term_eq_sum, Space.ofWords_of_isCode ℂ hcode, Finset.sum_eq_single (OnCircles.mk _ hcode)]
  · rw [hval, Set.indicator_of_mem (Set.mem_singleton _), one_smul]
  · intro D _ hne
    rw [hval, Set.indicator_of_notMem (by simpa using hne.symm), zero_smul]
  · intro h
    refine absurd ((OnCircles.finite_order 1 0).mem_toFinset.2 ?_) h
    rw [Set.mem_ofPred_eq, OnCircles.order_mk]
    simp

/-- The iterated integral of degree one is the sum of the integrals of the forms. -/
theorem value_one (g : OnCircles 1 → ℂ) (hg : ∀ D, D.order = 1 → g D = 1) :
    F.value 1 g = ∑ q, ∫ t, F.form q t := by
  have huniv : {τ : Fin 1 → ℝ | StrictAnti τ} = Set.univ :=
    Set.eq_univ_of_forall fun τ => Subsingleton.strictAnti τ
  unfold value
  rw [← (Equiv.funUnique (Fin 1) E).symm.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [huniv, Measure.restrict_univ, hg _ (F.order_diagram _ _), mul_one,
    Fin.prod_univ_one]
  exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (g := fun t => F.form q t)

/-- The coefficient of the diagram with one chord in the term of degree one is the sum of the
integrals of the forms. -/
theorem onlyOn_term_one (hform : ∀ q, Integrable (F.form q))
    (hfoot : ∀ q b, Measurable (F.foot q b)) :
    onlyOn ℂ 0 (fun _ => (1 : ℂ)) (F.term 1) = ∑ q, ∫ t, F.form q t := by
  rw [F.map_term hform hfoot]
  refine F.value_one _ fun D _ => ?_
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [← Space.ofWords_of_isCode ℂ hw, onlyOn_ofWords ℂ 0 _ hw, onlyWords,
    if_pos fun d hd => absurd (Subsingleton.elim d 0) hd]

end Kontsevich.FramedLimit.ChordFamily

end
