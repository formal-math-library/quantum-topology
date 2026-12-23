/-
The decreasing sequences of regular levels of a knot that a picture presents.
-/
import Canon.Lemmas.Kontsevich.Invariance.EdgeArcs
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# Sequences of regular levels

The Kontsevich integral of a knot integrates over the decreasing sequences of regular levels, and
the integral of a picture over all decreasing sequences of heights. For a picture that presents
the knot the two domains differ by sequences at which the integrand of a word vanishes, up to the
null set of the sequences that meet a critical value.

## Main results

* `Kontsevich.Invariance.volume_critical_eq_zero`: the sequences that meet a critical value of
  the knot form a null set.
* `Picture.PresentsBy.measurableSet_regular`: the decreasing sequences of regular levels form a
  measurable set.
* `Picture.PresentsBy.setIntegral_regular_wordIntegrand`: the integral of a word over the
  decreasing sequences of regular levels is its integral over all decreasing sequences.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The sequences of `m` heights one of which is a critical value of the knot form a null set. -/
theorem volume_critical_eq_zero (K : Knot3) {c : ℕ} (s : Fin (c + 1) → ℝ) (m : ℕ) :
    volume {τ : Fin m → ℝ | ∃ (j : Fin m) (e : Fin c), τ j = K.height 0 (s e.castSucc)} = 0 := by
  have h : {τ : Fin m → ℝ | ∃ (j : Fin m) (e : Fin c), τ j = K.height 0 (s e.castSucc)} =
      ⋃ j, ⋃ e : Fin c, {τ : Fin m → ℝ | τ j = K.height 0 (s e.castSucc)} := by
    ext τ
    simp only [mem_ofPred_eq, mem_iUnion]
  rw [h, measure_iUnion_null_iff]
  intro j
  rw [measure_iUnion_null_iff]
  intro e
  rw [volume_pi]
  exact Measure.pi_hyperplane _ j _

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The regular levels of a knot that a picture presents form a measurable set. -/
theorem measurableSet_isRegularLevel (hP : M.PresentsBy K s) :
    MeasurableSet {t : ℝ | integral.IsRegularLevel K t} := by
  have h : {t : ℝ | integral.IsRegularLevel K t} =
      (⋃ e, Ioo (M.lo e) (M.hi e)) ∩ ⋂ e : Fin M.c, {K.height 0 (s e.castSucc)}ᶜ := by
    ext t
    simp only [mem_ofPred_eq, hP.isRegularLevel_iff, mem_inter_iff, mem_iUnion, mem_Ioo,
      mem_iInter, mem_compl_iff, mem_singleton_iff, Picture.Alive]
    exact and_congr Iff.rfl (forall_congr' fun e => ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩)
  rw [h]
  exact (MeasurableSet.iUnion fun e => measurableSet_Ioo).inter
    (MeasurableSet.iInter fun e => (measurableSet_singleton _).compl)

/-- The decreasing sequences of regular levels form a measurable set. -/
theorem measurableSet_regular (hP : M.PresentsBy K s) (m : ℕ) :
    MeasurableSet {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel K (τ j)} := by
  have h : {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel K (τ j)} =
      {τ | StrictAnti τ} ∩
        ⋂ j, (fun τ : Fin m → ℝ => τ j) ⁻¹' {t | integral.IsRegularLevel K t} := by
    ext τ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [h]
  exact (measurableSet_strictAnti m).inter
    (MeasurableSet.iInter fun j => measurable_pi_apply j hP.measurableSet_isRegularLevel)

/-- The integral of a word over the decreasing sequences of regular levels is its integral over
all decreasing sequences: off a null set, the integrand vanishes at the other sequences. -/
theorem setIntegral_regular_wordIntegrand (hP : M.PresentsBy K s) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) :
    ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel K (τ j)},
        M.wordIntegrand w τ = M.wordIntegral w := by
  refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_strictAnti m).nullMeasurableSet (fun τ hτ => hτ.1) ?_).symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_critical_eq_zero K s m)] with τ hτ hmem
  obtain ⟨j, hj⟩ : ∃ j, ¬ integral.IsRegularLevel K (τ j) := by
    by_contra hcon
    exact hmem.2 ⟨hmem.1, fun j => not_not.1 fun hj => hcon ⟨j, hj⟩⟩
  have hdead : ¬ M.Alive (w j).1 (τ j) := fun ha =>
    hj ((hP.isRegularLevel_iff (τ j)).2 ⟨⟨_, ha⟩, fun e he => hτ ⟨j, e, he.symm⟩⟩)
  exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun ha => hdead ha.1)

end Picture.PresentsBy

end Invariance

end Kontsevich

end
