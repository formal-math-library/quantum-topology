/-
Insertion of a term into a strictly decreasing sequence, and the integrals over the strictly
decreasing sequences.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# Insertion of a chord into a word of chords

The iterated integral of a word of `d + 1` chords is an integral over the strictly decreasing
sequences of `d + 1` heights.  Such a sequence is a strictly decreasing sequence of `d` heights
with one more height inserted at some place, and almost every height has exactly one place in a
given strictly decreasing sequence.  Hence a sum over the words `w` of `d + 1` letters and over
the places `i` of integrals, over the strictly decreasing sequences `τ`, of a function of the
letter and the height at the place `i` and of the rest of `w` and of `τ`, is a sum over the
letters `q` and the words `w'` of `d` letters of integrals over all heights `s` and all strictly
decreasing sequences `τ'` of `d` heights.

## Main results

* `Kontsevich.Milnor.strictAnti_insertNth_iff`: when a sequence with a new term is strictly
  decreasing.
* `Kontsevich.Milnor.existsUnique_strictAnti_insertNth`: the place of a new term in a strictly
  decreasing sequence.
* `Kontsevich.Milnor.setIntegral_strictAnti_succAbove`: the integral over the strictly
  decreasing sequences, with the term of one place split off.
* `Kontsevich.Milnor.sum_setIntegral_strictAnti_insertNth`: the sum over the places.
* `Kontsevich.Milnor.sum_integral_strictAnti_insert`: the insertion formula for sums over words.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

variable {d : ℕ}

/-- A sequence with a new term inserted is strictly decreasing exactly if the sequence is, the
terms before the new one are larger than it and the terms after it are smaller. -/
theorem strictAnti_insertNth_iff (q : Fin (d + 1)) (x : ℝ) (f : Fin d → ℝ) :
    StrictAnti (q.insertNth x f : Fin (d + 1) → ℝ) ↔
      StrictAnti f ∧ (∀ i, i.castSucc < q → x < f i) ∧ (∀ i, q ≤ i.castSucc → f i < x) :=
  Fin.strictMono_insertNth_iff (α := ℝᵒᵈ) q x f

/-- A real number that is not a term of a strictly decreasing sequence can be inserted at
exactly one place so that the sequence stays strictly decreasing. -/
theorem existsUnique_strictAnti_insertNth {f : Fin d → ℝ} (hf : StrictAnti f) {x : ℝ}
    (hx : ∀ j, x ≠ f j) : ∃! q : Fin (d + 1), StrictAnti (q.insertNth x f : Fin (d + 1) → ℝ) := by
  have hne : {q : Fin (d + 1) | ∀ i : Fin d, q ≤ i.castSucc → f i < x}.Nonempty :=
    ⟨Fin.last d, fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))⟩
  obtain ⟨q, hq, hmin⟩ := wellFounded_lt.has_min _ hne
  have hq' : ∀ i : Fin d, i.castSucc < q → x < f i := by
    intro i hi
    by_contra hcon
    have hlt : f i < x := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm (hx i))
    exact hmin i.castSucc (fun j hj => (hf.antitone (Fin.castSucc_le_castSucc_iff.1 hj)).trans_lt
      hlt) hi
  refine ⟨q, (strictAnti_insertNth_iff q x f).2 ⟨hf, hq', hq⟩, fun r hr => ?_⟩
  obtain ⟨-, h1, h2⟩ := (strictAnti_insertNth_iff r x f).1 hr
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · have hlast : r ≠ Fin.last d := (hlt.trans_le (Fin.le_last q)).ne
    have h3 := h2 (r.castPred hlast) (by rw [Fin.castSucc_castPred])
    have h4 := hq' (r.castPred hlast) (by rw [Fin.castSucc_castPred]; exact hlt)
    exact lt_asymm h3 h4
  · have hlast : q ≠ Fin.last d := (hlt.trans_le (Fin.le_last r)).ne
    have h3 := hq (q.castPred hlast) (by rw [Fin.castSucc_castPred])
    have h4 := h1 (q.castPred hlast) (by rw [Fin.castSucc_castPred]; exact hlt)
    exact lt_asymm h3 h4

/-- The integral over the strictly decreasing sequences of `d + 1` real numbers of a function
of the term number `i` and of the other terms is the integral of the function over the pairs of
a real number and a sequence of `d` real numbers such that the number inserted at the place `i`
makes a strictly decreasing sequence. -/
theorem setIntegral_strictAnti_succAbove (i : Fin (d + 1)) (F : ℝ × (Fin d → ℝ) → ℂ) :
    ∫ τ in {τ : Fin (d + 1) → ℝ | StrictAnti τ}, F (τ i, fun j => τ (i.succAbove j)) =
      ∫ p in {p : ℝ × (Fin d → ℝ) | StrictAnti (i.insertNth p.1 p.2 : Fin (d + 1) → ℝ)},
        F p := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).setIntegral_preimage_emb
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).measurableEmbedding F
    {p | StrictAnti (i.insertNth p.1 p.2 : Fin (d + 1) → ℝ)}
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i) ⁻¹'
      {p | StrictAnti (i.insertNth p.1 p.2 : Fin (d + 1) → ℝ)} = {τ | StrictAnti τ} := by
    ext τ
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
  rw [hpre] at h
  exact h

/-- For an integrable function of a real number and a sequence of `d` real numbers, the sum over
the places `i` of the integrals over the pairs such that the number inserted at the place `i`
makes a strictly decreasing sequence is the integral over all numbers and all strictly
decreasing sequences: almost every number has exactly one place in a strictly decreasing
sequence. -/
theorem sum_setIntegral_strictAnti_insertNth {G : ℝ × (Fin d → ℝ) → ℂ} (hG : Integrable G) :
    ∑ i : Fin (d + 1),
        ∫ p in {p : ℝ × (Fin d → ℝ) | StrictAnti (i.insertNth p.1 p.2 : Fin (d + 1) → ℝ)}, G p =
      ∫ s, ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, G (s, τ') := by
  have hA : ∀ i : Fin (d + 1), MeasurableSet
      {p : ℝ × (Fin d → ℝ) | StrictAnti (i.insertNth p.1 p.2 : Fin (d + 1) → ℝ)} := fun i =>
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm.measurable
      (measurableSet_strictAnti (d + 1))
  have hB : MeasurableSet {τ' : Fin d → ℝ | StrictAnti τ'} :=
    measurableSet_strictAnti d
  have hR : ∫ s, ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, G (s, τ') =
      ∫ p in univ ×ˢ {τ' : Fin d → ℝ | StrictAnti τ'}, G p := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ hG.integrableOn, Measure.restrict_univ]
  have hN : ∀ᵐ p : ℝ × (Fin d → ℝ), ∀ j, p.1 ≠ p.2 j := by
    rw [ae_all_iff]
    intro j
    have hmeas : MeasurableSet {p : ℝ × (Fin d → ℝ) | p.1 = p.2 j} :=
      (isClosed_eq continuous_fst
        ((continuous_apply (A := fun _ : Fin d => ℝ) j).comp continuous_snd)).measurableSet
    have h0 : (volume : Measure (ℝ × (Fin d → ℝ))) {p | p.1 = p.2 j} = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_apply_symm hmeas]
      simp
    exact measure_eq_zero_iff_ae_notMem.1 h0
  rw [hR]
  simp_rw [← integral_indicator (hA _)]
  rw [← integral_finsetSum _ fun i _ => hG.indicator (hA i),
    ← integral_indicator (MeasurableSet.univ.prod hB)]
  refine integral_congr_ae ?_
  filter_upwards [hN] with p hp
  by_cases hp2 : StrictAnti p.2
  · obtain ⟨q, hq, hqu⟩ := existsUnique_strictAnti_insertNth hp2 hp
    rw [Finset.sum_eq_single q (fun r _ hr => indicator_of_notMem (fun hmem => hr (hqu r hmem)) _)
      (fun h => absurd (Finset.mem_univ q) h), indicator_of_mem hq, indicator_of_mem]
    exact ⟨mem_univ _, hp2⟩
  · rw [indicator_of_notMem fun hmem => hp2 hmem.2]
    exact Finset.sum_eq_zero fun r _ => indicator_of_notMem
      (fun hmem => hp2 ((strictAnti_insertNth_iff r p.1 p.2).1 hmem).1) _

/-- **Insertion of a chord.**  For functions `Ψ q s w' τ'` of a letter `q`, a real number `s`, a
word `w'` of `d` letters and a sequence `τ'` of `d` real numbers, integrable in `(s, τ')`: the
sum over the words `w` of `d + 1` letters of the integral over the strictly decreasing sequences
`τ` of `d + 1` real numbers of the sum over the places `i` of `Ψ` at the letter and the number
at the place `i` and at the rest of `w` and of `τ`, is the sum over the letters `q` and the
words `w'` of the integral of `Ψ q s w' τ'` over all real `s` and all strictly decreasing
sequences `τ'`. -/
theorem sum_integral_strictAnti_insert {Q : Type*} [Fintype Q]
    (Ψ : Q → ℝ → (Fin d → Q) → (Fin d → ℝ) → ℂ)
    (hΨ : ∀ q w', Integrable fun p : ℝ × (Fin d → ℝ) => Ψ q p.1 w' p.2) :
    ∑ w : Fin (d + 1) → Q, ∫ τ in {τ : Fin (d + 1) → ℝ | StrictAnti τ},
        ∑ i, Ψ (w i) (τ i) (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j)) =
      ∑ q, ∑ w' : Fin d → Q, ∫ s, ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, Ψ q s w' τ' := by
  have hint : ∀ (i : Fin (d + 1)) (q : Q) (w' : Fin d → Q),
      Integrable fun τ : Fin (d + 1) → ℝ => Ψ q (τ i) w' fun j => τ (i.succAbove j) :=
    fun i q w' => ((volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ)
      i).integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ)
      i).measurableEmbedding).2 (hΨ q w')
  calc ∑ w : Fin (d + 1) → Q, ∫ τ in {τ : Fin (d + 1) → ℝ | StrictAnti τ},
        ∑ i, Ψ (w i) (τ i) (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j))
      = ∑ w : Fin (d + 1) → Q, ∑ i, ∫ τ in {τ : Fin (d + 1) → ℝ | StrictAnti τ},
          Ψ (w i) (τ i) (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j)) :=
        Finset.sum_congr rfl fun w _ =>
          integral_finsetSum _ fun i _ => (hint i _ _).integrableOn
    _ = ∑ i, ∑ w : Fin (d + 1) → Q, ∫ τ in {τ : Fin (d + 1) → ℝ | StrictAnti τ},
          Ψ (w i) (τ i) (fun j => w (i.succAbove j)) (fun j => τ (i.succAbove j)) :=
        Finset.sum_comm
    _ = ∑ i : Fin (d + 1), ∑ q, ∑ w' : Fin d → Q,
          ∫ τ in {τ : Fin (d + 1) → ℝ | StrictAnti τ},
            Ψ q (τ i) w' (fun j => τ (i.succAbove j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Fintype.sum_prod_type', ← (Fin.insertNthEquiv (fun _ => Q) i).sum_comp]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp
    _ = ∑ i : Fin (d + 1), ∑ q, ∑ w' : Fin d → Q,
          ∫ p in {p : ℝ × (Fin d → ℝ) | StrictAnti (i.insertNth p.1 p.2 : Fin (d + 1) → ℝ)},
            Ψ q p.1 w' p.2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun w' _ =>
            setIntegral_strictAnti_succAbove i fun p => Ψ q p.1 w' p.2
    _ = ∑ q, ∑ w' : Fin d → Q, ∑ i : Fin (d + 1),
          ∫ p in {p : ℝ × (Fin d → ℝ) | StrictAnti (i.insertNth p.1 p.2 : Fin (d + 1) → ℝ)},
            Ψ q p.1 w' p.2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
    _ = ∑ q, ∑ w' : Fin d → Q, ∫ s, ∫ τ' in {τ' : Fin d → ℝ | StrictAnti τ'}, Ψ q s w' τ' :=
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun w' _ =>
          sum_setIntegral_strictAnti_insertNth (hΨ q w')

end Milnor

end Kontsevich

end
