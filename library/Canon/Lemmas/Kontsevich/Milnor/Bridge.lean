/-
The Kontsevich integral of a tangle made of strings as a sum over the words of a string picture
that presents it.
-/
import Canon.Lemmas.Kontsevich.Milnor.BridgeChords
import Canon.Lemmas.Kontsevich.Milnor.BridgeForms
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# The coefficients of the Kontsevich integral of a tangle and the words of a string picture

Let the string picture `M` present the tangle `T`, the edges being numbered string after string
and every string having an edge.  At a sequence of decreasing regular levels, a pairing of `T`
chooses a horizontal chord at each level; each such chord joins the points of two edges of the
picture, so the pairings are the words of pairs of edges that live at these levels, and the
chord diagram of a pairing on the strings is read off its word.  The sum over the pairings with
a given diagram, which is the integrand of the coefficient of that diagram in the Kontsevich
integral, is therefore the sum over the words with that diagram of the signed integrands of the
picture, and the coefficient is the sum of the signed iterated integrals of these words.  The
convergence of the iterated integrals enters as a hypothesis.

## Main results

* `StringPicture.PresentsBy.prod_sign_mul_sign_mul_chordForm_edgePoint`: the signed product of
  the chord forms of the pairing of a word is the sign of the word times its integrand.
* `StringPicture.PresentsBy.finsum_pairings_eq_sum`: the sum over the pairings is the sum over
  the words.
* `StringPicture.PresentsBy.measurableSet_regular`: the decreasing sequences of regular levels
  form a measurable set.
* `StringPicture.PresentsBy.setIntegral_regular_wordIntegrand`: the integral of a word over the
  decreasing sequences of regular levels is its integral over all decreasing sequences.
* `StringPicture.PresentsBy.coefficient_eq_sum`: the coefficient of a chord diagram on the
  strings as a sum over words.
-/

open MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

variable {m : ℕ}

namespace StringPicture.PresentsBy

variable {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ}

/-! ### The sum over the pairings at decreasing regular levels -/

/-- The signed product of the chord forms of the pairing of a word, at heights at which all the
edges of the word live, is the sign of the word times the integrand of the word. -/
theorem prod_sign_mul_sign_mul_chordForm_edgePoint (hP : M.PresentsBy T a b) {d : ℕ}
    {τ : Fin d → ℝ} (w : Fin d → Fin M.c × Fin M.c)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) :
    ∏ j, (stringLinkIntegral.sign T (edgePoint M T a b (w j).1 (τ j)) *
        stringLinkIntegral.sign T (edgePoint M T a b (w j).2 (τ j)) *
          stringLinkIntegral.chordForm T
            (edgePoint M T a b (w j).1 (τ j), edgePoint M T a b (w j).2 (τ j))) =
      wordSign M.up w * M.wordIntegrand w τ := by
  have h1 : ∀ j, stringLinkIntegral.sign T (edgePoint M T a b (w j).1 (τ j)) *
      stringLinkIntegral.sign T (edgePoint M T a b (w j).2 (τ j)) *
        stringLinkIntegral.chordForm T
          (edgePoint M T a b (w j).1 (τ j), edgePoint M T a b (w j).2 (τ j)) =
      (((bif M.up (w j).1 then 1 else -1) * (bif M.up (w j).2 then 1 else -1) : ℤ) : ℂ) *
        M.form (w j) (τ j) := by
    intro j
    rw [hP.sign_mul_sign_mul_chordForm_edgePoint (ha j).1 (ha j).2]
    simp only [StringPicture.dir]
    cases M.up (w j).1 <;> cases M.up (w j).2 <;> simp
  rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, wordSign,
    Picture.wordIntegrand, Int.cast_prod, Finset.prod_congr rfl fun j _ => if_pos (ha j)]

/-- At decreasing regular levels, the sum over the pairings with a given chord diagram on the
strings is the sum over the words with that diagram of the signed integrands of the picture. -/
theorem finsum_pairings_eq_sum (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) {d : ℕ} {τ : Fin d → ℝ} (hτ : StrictAnti τ)
    (hreg : ∀ j, stringLinkIntegral.IsRegularLevel T (τ j))
    (W : Fin m → List (Fin d × Bool)) :
    ∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, stringLinkIntegral.IsChord T (τ j) (P j)) ∧ stringLinkIntegral.IsFeetOf P W},
        ∏ j, (stringLinkIntegral.sign T (P j).1 * stringLinkIntegral.sign T (P j).2 *
          stringLinkIntegral.chordForm T (P j)) =
      ∑ w : Fin d → Fin M.c × Fin M.c,
        if (∀ j, (w j).1 < (w j).2) ∧ M.wordFeet w = W then
          (wordSign M.up w : ℂ) * M.wordIntegrand w τ
        else 0 := by
  classical
  set S : Finset (Fin d → Fin M.c × Fin M.c) := Finset.univ.filter fun w =>
    (∀ j, (w j).1 < (w j).2) ∧ M.wordFeet w = W ∧
      ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j) with hS
  set Φ : (Fin d → Fin M.c × Fin M.c) → Fin d → (Fin m × ℝ) × (Fin m × ℝ) :=
    fun w j => (edgePoint M T a b (w j).1 (τ j), edgePoint M T a b (w j).2 (τ j)) with hΦ
  have himg : {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
      (∀ j, stringLinkIntegral.IsChord T (τ j) (P j)) ∧ stringLinkIntegral.IsFeetOf P W} =
      Φ '' (S : Set _) := by
    ext P
    constructor
    · rintro ⟨hc, hD⟩
      choose e f hef he hf hq using fun j =>
        hP.exists_edgePoint_of_isChord hmono hsurj (hreg j) (hc j)
      have hPΦ : P = Φ fun j => (e j, f j) := funext hq
      refine ⟨fun j => (e j, f j), ?_, hPΦ.symm⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hef, ?_, fun j => ⟨he j, hf j⟩⟩
      rw [hPΦ] at hD
      exact (hP.isFeetOf_iff hmono hτ (fun j => (hef j).ne) (fun j => ⟨he j, hf j⟩) W).1 hD
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨-, hlt, hD, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      exact ⟨fun j => hP.isChord_edgePoint hmono (hlt j) (ha j).1 (ha j).2,
        (hP.isFeetOf_iff hmono hτ (fun j => (hlt j).ne) ha W).2 hD⟩
  have hinj : Set.InjOn Φ (S : Set _) := by
    intro w hw w' hw' h
    obtain ⟨-, -, -, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
    obtain ⟨-, -, -, ha'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
    funext j
    have hj : Φ w j = Φ w' j := congrFun h j
    exact Prod.ext (hP.edgePoint_injective hmono (ha j).1 (ha' j).1 (congrArg Prod.fst hj))
      (hP.edgePoint_injective hmono (ha j).2 (ha' j).2 (congrArg Prod.snd hj))
  rw [himg, finsum_mem_image hinj, finsum_mem_coe_finset,
    Finset.sum_congr rfl fun w hw => hP.prod_sign_mul_sign_mul_chordForm_edgePoint w
      (Finset.mem_filter.1 hw).2.2.2,
    hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : (∀ j, (w j).1 < (w j).2) ∧ M.wordFeet w = W
  · by_cases h2 : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1]
    · obtain ⟨j, hj⟩ := not_forall.1 h2
      rw [if_neg fun h => h2 h.2.2, if_pos h1, Picture.wordIntegrand,
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero]
  · rw [if_neg fun h => h1 ⟨h.1, h.2.1⟩, if_neg h1]

/-! ### Sequences of regular levels -/

/-- The sequences of `d` heights one of which is the height of the end of the arc of an edge
form a null set. -/
theorem volume_critical_eq_zero (M : StringPicture m) (T : TangleB m 0) (b : Fin M.c → ℝ)
    (d : ℕ) :
    volume {τ : Fin d → ℝ | ∃ (j : Fin d) (e : Fin M.c),
      τ j = T.arcHeight (M.strand e) (b e)} = 0 := by
  have h : {τ : Fin d → ℝ | ∃ (j : Fin d) (e : Fin M.c),
        τ j = T.arcHeight (M.strand e) (b e)} =
      ⋃ j, ⋃ e : Fin M.c, {τ : Fin d → ℝ | τ j = T.arcHeight (M.strand e) (b e)} := by
    ext τ
    simp only [mem_ofPred_eq, mem_iUnion]
  rw [h, measure_iUnion_null_iff]
  intro j
  rw [measure_iUnion_null_iff]
  intro e
  rw [volume_pi]
  exact Measure.pi_hyperplane _ j _

/-- The regular levels of a tangle that a string picture presents form a measurable set. -/
theorem measurableSet_isRegularLevel (hP : M.PresentsBy T a b)
    (hsurj : Function.Surjective M.strand) :
    MeasurableSet {t : ℝ | stringLinkIntegral.IsRegularLevel T t} := by
  have h : {t : ℝ | stringLinkIntegral.IsRegularLevel T t} =
      Ioo 0 T.height ∩
        ⋂ e : Fin M.c, {t | M.IsTip e → T.arcHeight (M.strand e) (b e) ≠ t} := by
    ext t
    simp only [mem_ofPred_eq, hP.isRegularLevel_iff hsurj, mem_inter_iff, mem_iInter]
  rw [h]
  refine measurableSet_Ioo.inter (MeasurableSet.iInter fun e => ?_)
  by_cases he : M.IsTip e
  · have h2 : {t : ℝ | M.IsTip e → T.arcHeight (M.strand e) (b e) ≠ t} =
        {T.arcHeight (M.strand e) (b e)}ᶜ := by
      ext t
      simp only [mem_ofPred_eq, he, forall_true_left, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
    rw [h2]
    exact (measurableSet_singleton _).compl
  · simp [he]

/-- The decreasing sequences of regular levels form a measurable set. -/
theorem measurableSet_regular (hP : M.PresentsBy T a b) (hsurj : Function.Surjective M.strand)
    (d : ℕ) :
    MeasurableSet
      {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, stringLinkIntegral.IsRegularLevel T (τ j)} := by
  have h : {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, stringLinkIntegral.IsRegularLevel T (τ j)} =
      {τ | StrictAnti τ} ∩
        ⋂ j, (fun τ : Fin d → ℝ => τ j) ⁻¹' {t | stringLinkIntegral.IsRegularLevel T t} := by
    ext τ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [h]
  exact (measurableSet_strictAnti d).inter
    (MeasurableSet.iInter fun j => measurable_pi_apply j (hP.measurableSet_isRegularLevel hsurj))

/-- The heights of an edge lie strictly inside the box of the tangle. -/
theorem mem_Ioo_of_alive (hP : M.PresentsBy T a b) {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    t ∈ Ioo 0 T.height := by
  have hx := hP.edgeParam_mem ht
  have h := T.arcHeight_mem_Ioo (M.strand e) (s := edgeParam M T a b e t)
    ⟨lt_of_le_of_lt (hP.mem e).1 hx.1, lt_of_lt_of_le hx.2 (hP.mem e).2.2⟩
  rwa [hP.arcHeight_edgeParam ht] at h

/-- The integral of a word over the decreasing sequences of regular levels is its integral over
all decreasing sequences: off a null set, the integrand vanishes at the other sequences. -/
theorem setIntegral_regular_wordIntegrand (hP : M.PresentsBy T a b)
    (hsurj : Function.Surjective M.strand) {d : ℕ} (w : Fin d → Fin M.c × Fin M.c) :
    ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, stringLinkIntegral.IsRegularLevel T (τ j)},
        M.wordIntegrand w τ = M.wordIntegral w := by
  refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_strictAnti d).nullMeasurableSet (fun τ hτ => hτ.1) ?_).symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_critical_eq_zero M T b d)]
    with τ hτ hmem
  obtain ⟨j, hj⟩ : ∃ j, ¬ stringLinkIntegral.IsRegularLevel T (τ j) := by
    by_contra hcon
    exact hmem.2 ⟨hmem.1, fun j => not_not.1 fun hj => hcon ⟨j, hj⟩⟩
  have hdead : ¬ M.Alive (w j).1 (τ j) := fun ha =>
    hj ((hP.isRegularLevel_iff hsurj (τ j)).2
      ⟨hP.mem_Ioo_of_alive ha, fun e _ he => hτ ⟨j, e, he.symm⟩⟩)
  exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun ha => hdead ha.1)

/-! ### The coefficient of a chord diagram on the strings -/

/-- A word with a given chord diagram on the strings contributes an integrable function to the
sum over the words, if the integrands of such words are integrable. -/
theorem integrableOn_ite_wordIntegrand {d : ℕ} (W : Fin m → List (Fin d × Bool))
    (hB : ∀ w : Fin d → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) → M.wordFeet w = W →
      IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume)
    (w : Fin d → Fin M.c × Fin M.c) :
    IntegrableOn (fun τ => if (∀ j, (w j).1 < (w j).2) ∧ M.wordFeet w = W then
      (wordSign M.up w : ℂ) * M.wordIntegrand w τ else 0)
      {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, stringLinkIntegral.IsRegularLevel T (τ j)} := by
  by_cases hw : (∀ j, (w j).1 < (w j).2) ∧ M.wordFeet w = W
  · simp only [if_pos hw]
    exact ((hB w hw.1 hw.2).mono_set fun τ hτ => hτ.1).const_mul _
  · simp only [if_neg hw]
    exact integrable_zero _ _ _

/-- The coefficient of a chord diagram on the strings in the Kontsevich integral of the tangle
is the sum, over the words of pairs of edges with that diagram, of their signed iterated
integrals, if the integrands of these words are integrable. -/
theorem coefficient_eq_sum (hP : M.PresentsBy T a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) {d : ℕ} (W : Fin m → List (Fin d × Bool))
    (hB : ∀ w : Fin d → Fin M.c × Fin M.c, (∀ j, (w j).1 < (w j).2) → M.wordFeet w = W →
      IntegrableOn (M.wordIntegrand w) {τ | StrictAnti τ} volume) :
    stringLinkIntegral.coefficient T d W = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ∑ w : Fin d → Fin M.c × Fin M.c,
        if (∀ j, (w j).1 < (w j).2) ∧ M.wordFeet w = W then
          (wordSign M.up w : ℂ) * M.wordIntegral w
        else 0 := by
  have hS : MeasurableSet
      {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, stringLinkIntegral.IsRegularLevel T (τ j)} :=
    hP.measurableSet_regular hsurj d
  unfold stringLinkIntegral.coefficient
  congr 1
  rw [setIntegral_congr_fun hS fun τ hτ => hP.finsum_pairings_eq_sum hmono hsurj hτ.1 hτ.2 W,
    integral_finsetSum _ fun w _ => integrableOn_ite_wordIntegrand W hB w]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : (∀ j, (w j).1 < (w j).2) ∧ M.wordFeet w = W
  · simp only [if_pos hw]
    rw [integral_const_mul]
    congr 1
    exact hP.setIntegral_regular_wordIntegrand hsurj w
  · simp only [if_neg hw, integral_zero]

end StringPicture.PresentsBy

end Milnor

end Kontsevich

end
