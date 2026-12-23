/-
Convergence of the iterated integrals of the picture of a Morse knot.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordTip
import Canon.Lemmas.Kontsevich.Invariance.FormBound
import Canon.Lemmas.Kontsevich.Invariance.FamilyBasic
import Canon.Lemmas.Analysis.GuardedProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of the iterated integrals of a picture

The iterated integral of a word of chords in the picture of a Morse knot is an improper
integral: the form of a pair of edges blows up at the ends of the edges, like an inverse square
root of the distance to the end, and for the two edges at a critical point like the inverse of
the distance to the critical level.  The first singularity is integrable.  The second one is not
integrable by itself; but if the diagram of the word has no isolated chord, then between the
chord and the critical point there is another chord, a guard, with a foot on one of the two edges
and the other foot elsewhere, and on the decreasing sequences of heights the height of the guard
is nearer to the critical level.  A small power of the singularity is moved to the guard, and the
integrand is bounded by a product of integrable functions of one height each.

## Main results

* `Picture.IsMorseLike.integrableOn_wordIntegrand_of_form_bound`: the integrand of a word
  without isolated chord is integrable over the decreasing sequences of heights, given the bound
  of the forms by the weights of the edges and the inverse distances to the critical levels.
* `Picture.IsMorseLike.tendsto_wordIntegral_trunc_of_integrableOn`: the iterated integrals of the
  pictures cut off near the critical points converge to the iterated integral of the picture, if
  the integrand is integrable.
* `Picture.IsMorseLike.integrableOn_wordIntegrand`: in the picture of a Morse knot the integrand
  of a word without isolated chord is integrable over the decreasing sequences of heights.
* `Picture.IsMorseLike.tendsto_wordIntegral_trunc`: its iterated integral is the limit of the
  iterated integrals of the cut-off pictures.
-/

open scoped ContDiff
open MeasureTheory Set Filter ChordDiagram PowerSingularity

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The strictly decreasing sequences of `m` heights form a measurable set. -/
theorem measurableSet_strictAnti (m : ℕ) : MeasurableSet {τ : Fin m → ℝ | StrictAnti τ} := by
  have h : {τ : Fin m → ℝ | StrictAnti τ} =
      ⋂ i : Fin m, ⋂ j : Fin m, {τ | i < j → τ j < τ i} := by
    ext τ
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij => h hij, fun h i j hij => h i j hij⟩
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases hij : i < j
  · simp only [hij, forall_true_left]
    exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · simp [hij]

/-- A sum of a nonnegative term and two nonnegative terms with factors at least one is at most
the sum of the three terms times the two factors. -/
theorem add_mul_add_mul_le {X Y₀ Y₁ F₀ F₁ : ℝ} (hX : 0 ≤ X) (hY₀ : 0 ≤ Y₀) (hY₁ : 0 ≤ Y₁)
    (hF₀ : 1 ≤ F₀) (hF₁ : 1 ≤ F₁) : X + Y₀ * F₀ + Y₁ * F₁ ≤ (X + Y₀ + Y₁) * (F₀ * F₁) := by
  have ha : 0 ≤ F₀ - 1 := sub_nonneg.2 hF₀
  have hb : 0 ≤ F₁ - 1 := sub_nonneg.2 hF₁
  nlinarith [mul_nonneg hX ha, mul_nonneg hX hb, mul_nonneg (mul_nonneg hX ha) hb,
    mul_nonneg hY₀ hb, mul_nonneg (mul_nonneg hY₀ ha) hb, mul_nonneg hY₁ ha,
    mul_nonneg (mul_nonneg hY₁ ha) hb]

namespace Picture

variable {M : Picture}

/-- The common heights of two edges of a picture form an open set. -/
theorem isOpen_alive (M : Picture) (e f : Fin M.c) : IsOpen {t | M.Alive e t ∧ M.Alive f t} :=
  (isOpen_Ioo (a := M.lo e) (b := M.hi e)).inter (isOpen_Ioo (a := M.lo f) (b := M.hi f))

/-- The integrand of a word is a measurable function of the heights, if the form of each pair
of the word is continuous on the common heights of its two edges. -/
theorem measurable_wordIntegrand {m : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (hc : ∀ j, ContinuousOn (M.form (w j)) {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t}) :
    Measurable (M.wordIntegrand w) := by
  classical
  unfold wordIntegrand
  refine Finset.measurable_prod _ fun j _ => ?_
  have h1 : Measurable fun t : ℝ =>
      if M.Alive (w j).1 t ∧ M.Alive (w j).2 t then M.form (w j) t else 0 :=
    (hc j).measurable_piecewise (g := fun _ => (0 : ℂ)) continuousOn_const
      (M.isOpen_alive _ _).measurableSet
  exact h1.comp (measurable_pi_apply j)

/-- In the picture of a Morse knot the form of a pair of different edges is continuous on the
common heights of the two edges. -/
theorem IsMorseLike.continuousOn_form (h : M.IsMorseLike) {e f : Fin M.c} (hef : e ≠ f) :
    ContinuousOn (M.form (e, f)) {t | M.Alive e t ∧ M.Alive f t} := by
  have hsub_e : {t | M.Alive e t ∧ M.Alive f t} ⊆ Ioo (M.lo e) (M.hi e) := fun t ht => ht.1
  have hsub_f : {t | M.Alive e t ∧ M.Alive f t} ⊆ Ioo (M.lo f) (M.hi f) := fun t ht => ht.2
  have hd : ∀ g : Fin M.c, ContinuousOn (deriv (M.pos g)) (Ioo (M.lo g) (M.hi g)) := fun g =>
    (h.smooth g).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hp : ∀ g : Fin M.c, ContinuousOn (M.pos g) (Ioo (M.lo g) (M.hi g)) := fun g =>
    (h.smooth g).continuousOn
  exact (((hd e).mono hsub_e).sub ((hd f).mono hsub_f)).div
    (((hp e).mono hsub_e).sub ((hp f).mono hsub_f))
    fun t ht => sub_ne_zero.2 (h.pos_ne e f t hef ht.1 ht.2)

/-- On a height of an edge the weight of the edge is the sum of the inverse square roots of the
distances to the two ends, written with real powers. -/
theorem edgeWeight_eq_rpow {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    M.edgeWeight e t = |t - M.lo e| ^ (-(1 / 2) : ℝ) + |t - M.hi e| ^ (-(1 / 2) : ℝ) := by
  have h1 : 0 < t - M.lo e := sub_pos.2 ht.1
  have h2 : 0 < M.hi e - t := sub_pos.2 ht.2
  unfold edgeWeight
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le, ← Real.rpow_neg h2.le,
    abs_of_pos h1, abs_sub_comm t (M.hi e), abs_of_pos h2]

/-- In the picture of a Morse knot the critical points at the two ends of an edge lie on
different levels. -/
theorem IsMorseLike.tipLevel_succ_ne (h : M.IsMorseLike) (e : Fin M.c) :
    M.tipLevel (finRotate M.c e) ≠ M.tipLevel e := by
  have hup : M.up (finRotate M.c e) = !M.up e := h.up_succ e
  have hlt := h.lo_lt_hi (finRotate M.c e)
  unfold tipLevel
  cases hu : M.up e
  · have h1 : M.lo (finRotate M.c e) = M.lo e := h.lo_succ e hu
    simp only [hup, hu, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    linarith [h1]
  · have h1 : M.hi (finRotate M.c e) = M.hi e := h.hi_succ e hu
    simp only [hup, hu, Bool.not_true, if_true, Bool.false_eq_true, if_false]
    linarith [h1]

/-- In the picture of a Morse knot, let a pair `q` of edges consist of the two edges at the
critical point number `e'`, have a foot on one of the two edges at the critical point number
`e`, and not consist of these two edges.  Then the two critical points lie on different
levels. -/
theorem IsMorseLike.tipLevel_ne_of_foot (h : M.IsMorseLike) {q : Fin M.c × Fin M.c}
    {e e' : Fin M.c} (hq : q = (e', finRotate M.c e') ∨ q = (finRotate M.c e', e'))
    (hfoot : q.1 = e ∨ q.2 = e ∨ q.1 = finRotate M.c e ∨ q.2 = finRotate M.c e)
    (hnot : ¬ (q = (e, finRotate M.c e) ∨ q = (finRotate M.c e, e))) :
    M.tipLevel e ≠ M.tipLevel e' := by
  have hne : e' ≠ e := by
    rintro rfl
    exact hnot hq
  have hinj : finRotate M.c e' = finRotate M.c e → False := fun h' =>
    hne ((finRotate M.c).injective h')
  have h1 : finRotate M.c e' = e ∨ e' = finRotate M.c e := by
    rcases hq with rfl | rfl
    · rcases hfoot with h' | h' | h' | h'
      · exact absurd h' hne
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd h' hinj
    · rcases hfoot with h' | h' | h' | h'
      · exact Or.inl h'
      · exact absurd h' hne
      · exact absurd h' hinj
      · exact Or.inr h'
  rcases h1 with h1 | h1
  · rw [← h1]
    exact h.tipLevel_succ_ne e'
  · rw [h1]
    exact (h.tipLevel_succ_ne e).symm

/-- In the picture of a Morse knot the heights of the two edges at a maximum are below its
level. -/
theorem IsMorseLike.lt_tipLevel (h : M.IsMorseLike) {e g : Fin M.c}
    (hg : g = e ∨ g = finRotate M.c e) {t : ℝ} (ht : M.Alive g t) (hup : M.up e = true) :
    t < M.tipLevel e := by
  have h1 : M.tipLevel e = M.hi e := by
    unfold tipLevel
    rw [if_pos hup]
  rw [h1]
  rcases hg with rfl | rfl
  · exact ht.2
  · exact ht.2.trans_eq (h.hi_succ e hup)

/-- In the picture of a Morse knot the heights of the two edges at a minimum are above its
level. -/
theorem IsMorseLike.tipLevel_lt (h : M.IsMorseLike) {e g : Fin M.c}
    (hg : g = e ∨ g = finRotate M.c e) {t : ℝ} (ht : M.Alive g t) (hup : M.up e = false) :
    M.tipLevel e < t := by
  have h1 : M.tipLevel e = M.lo e := by
    unfold tipLevel
    rw [if_neg (by simp [hup])]
  rw [h1]
  rcases hg with rfl | rfl
  · exact ht.1
  · exact (h.lo_succ e hup).symm.trans_lt ht.1

/-- The guard is nearer to the critical point: in the picture of a Morse knot, along a strictly
decreasing sequence of heights, a height of one of the two edges at the critical point number
`e` which comes before the `j`-th height at a maximum, after it at a minimum, is at a positive
distance from the critical level, not larger than the distance of the `j`-th height. -/
theorem IsMorseLike.abs_sub_tipLevel_le_of_guard (h : M.IsMorseLike) {m : ℕ} {τ : Fin m → ℝ}
    (hτ : StrictAnti τ) {e g : Fin M.c} {i j : Fin m} (hij : if M.up e then i < j else j < i)
    (hg : g = e ∨ g = finRotate M.c e) (hgi : M.Alive g (τ i)) :
    0 < |τ i - M.tipLevel e| ∧ |τ i - M.tipLevel e| ≤ |τ j - M.tipLevel e| := by
  cases hu : M.up e
  · rw [hu] at hij
    have h1 : τ i < τ j := hτ (by simpa using hij)
    have h2 : M.tipLevel e < τ i := h.tipLevel_lt hg hgi hu
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    constructor <;> linarith
  · rw [hu] at hij
    have h1 : τ j < τ i := hτ (by simpa using hij)
    have h2 : τ i < M.tipLevel e := h.lt_tipLevel hg hgi hu
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    constructor <;> linarith

/-- **Convergence of the iterated integral of a word, from a bound on the forms.**  In the
picture of a Morse knot assume that the form of a pair of edges is bounded by `C` times the
weights of the two edges plus, for the two edges at a critical point, `C` over the distance to
the critical level.  Then the integrand of a word whose diagram has no isolated chord is
integrable over the strictly decreasing sequences of heights: every letter of the word which
consists of the two edges at a critical point has a guard, a letter nearer to the critical point
with a foot on one of the two edges, which does not consist of these two edges. -/
theorem IsMorseLike.integrableOn_wordIntegrand_of_form_bound (h : M.IsMorseLike) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ j, (w j).1 < (w j).2)
    (hD : ¬ (wordDiagram M.up w).HasIsolatedChord) {C : ℝ} (hC : 0 ≤ C)
    (hform : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0)) :
    IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume := by
  have hguard : ∀ (e : Fin M.c) (j : Fin m),
      (w j = (e, finRotate M.c e) ∨ w j = (finRotate M.c e, e)) →
      ∃ i, (if M.up e then i < j else j < i) ∧
        ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = finRotate M.c e ∨ (w i).2 = finRotate M.c e) ∧
        ¬ (w i = (e, finRotate M.c e) ∨ w i = (finRotate M.c e, e)) := fun e j hj =>
    exists_guard_of_not_hasIsolatedChord M.up w (fun i => (hw i).ne) hD e j (h.up_succ e) hj
  classical
  -- the slots: the two feet of each letter, each with the other foot
  obtain ⟨ed, ot, hslot⟩ : ∃ ed ot : Fin m × Bool → Fin M.c, ∀ j,
      ed (j, false) = (w j).1 ∧ ot (j, false) = (w j).2 ∧
      ed (j, true) = (w j).2 ∧ ot (j, true) = (w j).1 :=
    ⟨fun p => if p.2 then (w p.1).2 else (w p.1).1, fun p => if p.2 then (w p.1).1 else (w p.1).2,
      fun j => ⟨rfl, rfl, rfl, rfl⟩⟩
  have hpair : ∀ p : Fin m × Bool, ot p = finRotate M.c (ed p) →
      w p.1 = (ed p, finRotate M.c (ed p)) ∨ w p.1 = (finRotate M.c (ed p), ed p) := by
    rintro ⟨j, b⟩ hT
    obtain ⟨h1, h2, h3, h4⟩ := hslot j
    cases b
    · rw [h1, h2] at hT
      rw [h1]
      exact Or.inl (Prod.ext rfl hT)
    · rw [h3, h4] at hT
      rw [h3]
      exact Or.inr (Prod.ext hT rfl)
  -- the guards of the slots at a critical point
  have hex : ∀ p : Fin m × Bool, ∃ i : Fin m, ot p = finRotate M.c (ed p) →
      (if M.up (ed p) then i < p.1 else p.1 < i) ∧
      ((w i).1 = ed p ∨ (w i).2 = ed p ∨ (w i).1 = finRotate M.c (ed p) ∨
        (w i).2 = finRotate M.c (ed p)) ∧
      ¬ (w i = (ed p, finRotate M.c (ed p)) ∨ w i = (finRotate M.c (ed p), ed p)) := by
    intro p
    by_cases hT : ot p = finRotate M.c (ed p)
    · obtain ⟨i, hi⟩ := hguard (ed p) p.1 (hpair p hT)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨p.1, fun hT' => absurd hT' hT⟩
  choose g hg using hex
  -- the exponent
  set θ : ℝ := 1 / (6 * (m : ℝ) + 6) with hθdef
  have hden : (0 : ℝ) < 6 * (m : ℝ) + 6 := by positivity
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one hden]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hθP : θ * (3 * (Fintype.card (Fin m × Bool) : ℝ)) < 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hθdef]
    push_cast
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hden]
    linarith
  -- the functions of one variable
  set lev : Fin m × Bool → ℝ := fun p => M.tipLevel (ed p) with hlev
  set Γ : Fin m → ℝ → ℝ := fun i =>
    guardProd θ lev (fun p => ot p = finRotate M.c (ed p) ∧ g p = i) with hΓ
  set Y : Fin m × Bool → ℝ → ℝ := fun p t =>
    if ot p = finRotate M.c (ed p) then C * |t - lev p| ^ (θ - 1) else 0 with hY
  set own : Fin m → ℝ → ℝ := fun i t =>
    C * (|t - M.lo (w i).1| ^ (-(1 / 2) : ℝ) + |t - M.hi (w i).1| ^ (-(1 / 2) : ℝ)
      + (|t - M.lo (w i).2| ^ (-(1 / 2) : ℝ) + |t - M.hi (w i).2| ^ (-(1 / 2) : ℝ)))
      + Y (i, false) t + Y (i, true) t with hown
  set J : Fin m → Set ℝ := fun i => {t | M.Alive (w i).1 t ∧ M.Alive (w i).2 t} with hJ
  set Φ : Fin m → ℝ → ℝ := fun i => (J i).indicator fun t => own i t * Γ i t with hΦ
  have hY0 : ∀ p t, 0 ≤ Y p t := by
    intro p t
    simp only [hY]
    split_ifs
    · exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
    · exact le_refl 0
  have hX0 : ∀ i t, 0 ≤ C * (|t - M.lo (w i).1| ^ (-(1 / 2) : ℝ)
      + |t - M.hi (w i).1| ^ (-(1 / 2) : ℝ)
      + (|t - M.lo (w i).2| ^ (-(1 / 2) : ℝ) + |t - M.hi (w i).2| ^ (-(1 / 2) : ℝ))) :=
    fun i t => mul_nonneg hC (add_nonneg
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hown0 : ∀ i t, 0 ≤ own i t := fun i t =>
    add_nonneg (add_nonneg (hX0 i t) (hY0 _ t)) (hY0 _ t)
  have hΓ1 : ∀ i t, 1 ≤ Γ i t := fun i t => one_le_guardProd _ _ _ t
  have hΦ0 : ∀ i t, 0 ≤ Φ i t := fun i t =>
    indicator_nonneg (fun t _ => mul_nonneg (hown0 i t) (zero_le_one.trans (hΓ1 i t))) t
  -- each function of one variable is integrable
  have hΦint : ∀ i, Integrable (Φ i) volume := by
    intro i
    rw [hΦ, integrable_indicator_iff (M.isOpen_alive _ _).measurableSet]
    have hsub : J i ⊆ Ioo (M.lo (w i).1) (M.hi (w i).1) := fun t ht => ht.1
    refine IntegrableOn.mono_set ?_ hsub
    have hσ : ∀ a : ℝ, IntegrableOn (fun t => C * (|t - a| ^ (-(1 / 2) : ℝ) * Γ i t))
        (Ioo (M.lo (w i).1) (M.hi (w i).1)) := fun a =>
      (integrableOn_rpow_mul_guardProd hθP lev _ a _ _).const_mul C
    have htip : ∀ b : Bool, IntegrableOn (fun t => Y (i, b) t * Γ i t)
        (Ioo (M.lo (w i).1) (M.hi (w i).1)) := by
      intro b
      by_cases hT : ot (i, b) = finRotate M.c (ed (i, b))
      · have hsep : ∀ p : Fin m × Bool, (ot p = finRotate M.c (ed p) ∧ g p = i) →
            lev p ≠ lev (i, b) := by
          rintro p ⟨hTp, hgp⟩
          obtain ⟨-, hfoot, hnot⟩ := hg p hTp
          rw [hgp] at hfoot hnot
          exact h.tipLevel_ne_of_foot (hpair (i, b) hT) hfoot hnot
        have h1 := (integrableOn_tip_mul_guardProd hθ0 hθ1 hθP lev _ hsep
          (M.lo (w i).1) (M.hi (w i).1)).const_mul C
        refine h1.congr (Eventually.of_forall fun t => ?_)
        simp only [hY, hΓ, if_pos hT]
        ring
      · have h1 : (fun t => Y (i, b) t * Γ i t) = fun _ => (0 : ℝ) := by
          funext t
          simp only [hY, if_neg hT, zero_mul]
        rw [h1]
        exact integrableOn_zero
    have hsum := ((((hσ (M.lo (w i).1)).add (hσ (M.hi (w i).1))).add
      ((hσ (M.lo (w i).2)).add (hσ (M.hi (w i).2)))).add (htip false)).add (htip true)
    refine hsum.congr (Eventually.of_forall fun t => ?_)
    simp only [hown, Pi.add_apply]
    ring
  have hprod : Integrable (fun τ : Fin m → ℝ => ∏ i, Φ i (τ i)) volume :=
    Integrable.fintype_prod (f := Φ) (μ := fun _ => (volume : Measure ℝ)) hΦint
  -- the integrand is measurable
  have hmeas : Measurable (M.wordIntegrand w) :=
    measurable_wordIntegrand w fun j => h.continuousOn_form (hw j).ne
  -- the bound on the decreasing sequences
  have hbound : ∀ τ : Fin m → ℝ, StrictAnti τ → ‖M.wordIntegrand w τ‖ ≤ ∏ i, Φ i (τ i) := by
    intro τ hτ
    by_cases hal : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · set F : Fin m × Bool → ℝ := fun p =>
        if ot p = finRotate M.c (ed p) then 1 + |τ (g p) - lev p| ^ (-θ) else 1 with hF
      have hF1 : ∀ p, 1 ≤ F p := by
        intro p
        simp only [hF]
        split_ifs
        · exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
        · exact le_refl 1
      -- a tip term is bounded through the guard
      have htipb : ∀ p : Fin m × Bool,
          (if ot p = finRotate M.c (ed p) then C / |τ p.1 - lev p| else 0) ≤
            Y p (τ p.1) * F p := by
        intro p
        by_cases hT : ot p = finRotate M.c (ed p)
        · obtain ⟨hij, hfoot, -⟩ := hg p hT
          obtain ⟨g', hg', hgal⟩ : ∃ g', (g' = ed p ∨ g' = finRotate M.c (ed p)) ∧
              M.Alive g' (τ (g p)) := by
            rcases hfoot with h1 | h1 | h1 | h1
            · exact ⟨_, Or.inl h1, (hal (g p)).1⟩
            · exact ⟨_, Or.inl h1, (hal (g p)).2⟩
            · exact ⟨_, Or.inr h1, (hal (g p)).1⟩
            · exact ⟨_, Or.inr h1, (hal (g p)).2⟩
          obtain ⟨hpos, hle⟩ := h.abs_sub_tipLevel_le_of_guard hτ hij hg' hgal
          have h1 := PowerSingularity.inv_le_rpow_mul_rpow hθ0.le hpos hle
          have h2 : 0 ≤ |τ p.1 - lev p| ^ (θ - 1) := Real.rpow_nonneg (abs_nonneg _) _
          have h3 : 0 ≤ |τ (g p) - lev p| ^ (-θ) := Real.rpow_nonneg (abs_nonneg _) _
          simp only [hY, hF, if_pos hT]
          calc C / |τ p.1 - lev p| = C * |τ p.1 - lev p|⁻¹ := div_eq_mul_inv _ _
            _ ≤ C * (|τ p.1 - lev p| ^ (θ - 1) * |τ (g p) - lev p| ^ (-θ)) :=
                mul_le_mul_of_nonneg_left h1 hC
            _ ≤ C * |τ p.1 - lev p| ^ (θ - 1) * (1 + |τ (g p) - lev p| ^ (-θ)) := by
                nlinarith [mul_nonneg hC h2, mul_nonneg (mul_nonneg hC h2) h3]
        · simp only [hY, if_neg hT, zero_mul, le_refl]
      -- the bound for one letter
      have hlet : ∀ j, ‖M.form (w j) (τ j)‖ ≤ own j (τ j) * (F (j, false) * F (j, true)) := by
        intro j
        obtain ⟨h1, h2, h3, h4⟩ := hslot j
        have hf := hform (w j).1 (w j).2 (τ j) (hw j).ne (hal j).1 (hal j).2
        rw [edgeWeight_eq_rpow (hal j).1, edgeWeight_eq_rpow (hal j).2] at hf
        have ht0 := htipb (j, false)
        have ht1 := htipb (j, true)
        simp only [h1, h2, h3, h4, hlev] at ht0 ht1
        have hX := hX0 j (τ j)
        have hYf := hY0 (j, false) (τ j)
        have hYt := hY0 (j, true) (τ j)
        have hmain := add_mul_add_mul_le hX hYf hYt (hF1 (j, false)) (hF1 (j, true))
        calc ‖M.form (w j) (τ j)‖ ≤ _ := hf
          _ ≤ C * (|τ j - M.lo (w j).1| ^ (-(1 / 2) : ℝ) + |τ j - M.hi (w j).1| ^ (-(1 / 2) : ℝ)
                + (|τ j - M.lo (w j).2| ^ (-(1 / 2) : ℝ)
                  + |τ j - M.hi (w j).2| ^ (-(1 / 2) : ℝ)))
              + Y (j, false) (τ j) * F (j, false) + Y (j, true) (τ j) * F (j, true) := by
              linarith [ht0, ht1]
          _ ≤ own j (τ j) * (F (j, false) * F (j, true)) := hmain
      -- the guard factors, regrouped by the guard
      have hreg : ∏ i, Γ i (τ i) = ∏ j, F (j, false) * F (j, true) := by
        have h1 : ∏ i, Γ i (τ i) = ∏ p : Fin m × Bool, F p := by
          simp only [hΓ, guardProd]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun p _ => ?_
          by_cases hT : ot p = finRotate M.c (ed p)
          · simp only [hF, hT, true_and, if_true]
            rw [Finset.prod_ite_eq]
            simp only [Finset.mem_univ, if_true]
          · simp only [hF, hT, false_and, if_false, Finset.prod_const_one]
        rw [h1, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.prod_bool, mul_comm]
      have hL : ‖M.wordIntegrand w τ‖ = ∏ j, ‖M.form (w j) (τ j)‖ := by
        unfold wordIntegrand
        rw [norm_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [if_pos (hal j)]
      have hR : ∏ i, Φ i (τ i) = (∏ i, own i (τ i)) * ∏ j, F (j, false) * F (j, true) := by
        rw [← hreg, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [hΦ]
        exact indicator_of_mem (show τ i ∈ J i from hal i) _
      rw [hL, hR, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hlet j
    · rw [not_forall] at hal
      obtain ⟨j, hj⟩ := hal
      have h0 : M.wordIntegrand w τ = 0 := by
        unfold wordIntegrand
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [h0, norm_zero]
      exact Finset.prod_nonneg fun i _ => hΦ0 i (τ i)
  exact hprod.integrableOn.mono' hmeas.aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_strictAnti m)).2 (Eventually.of_forall hbound))

/-- A height of an edge of the picture cut off at the distance `η ≥ 0` from the critical levels
is a height of the edge. -/
theorem Alive.of_trunc {η : ℝ} (hη : 0 ≤ η) {e : Fin M.c} {t : ℝ}
    (ht : (M.trunc fun _ => η).Alive e t) : M.Alive e t := by
  have h1 : M.lo e + η < t := ht.1
  have h2 : t < M.hi e - η := ht.2
  exact ⟨by linarith, by linarith⟩

/-- The integrand of a word vanishes unless each height is a height of both edges of its
pair. -/
theorem wordIntegrand_eq_zero (M : Picture) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (τ : Fin m → ℝ) (hal : ¬ ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) :
    M.wordIntegrand w τ = 0 := by
  classical
  rw [not_forall] at hal
  obtain ⟨j, hj⟩ := hal
  unfold wordIntegrand
  exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-- At heights of the edges of the picture cut off at the distance `η ≥ 0` from the critical
levels, the integrand of a word in the cut-off picture is its integrand in the picture. -/
theorem wordIntegrand_trunc_of_alive {η : ℝ} (hη : 0 ≤ η) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (τ : Fin m → ℝ)
    (hal : ∀ j, (M.trunc fun _ => η).Alive (w j).1 (τ j) ∧
      (M.trunc fun _ => η).Alive (w j).2 (τ j)) :
    (M.trunc fun _ => η).wordIntegrand w τ = M.wordIntegrand w τ := by
  classical
  unfold wordIntegrand
  refine Finset.prod_congr rfl fun j _ => ?_
  have h2 : M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j) :=
    ⟨Alive.of_trunc hη (hal j).1, Alive.of_trunc hη (hal j).2⟩
  exact (if_pos (hal j)).trans (if_pos h2).symm

/-- **The cut-off integrals converge.**  In the picture of a Morse knot, if the integrand of a
word is integrable over the strictly decreasing sequences of heights, then the iterated integrals
of the word in the pictures cut off at the distance `η` from the critical levels converge to its
iterated integral in the picture, as `η` decreases to zero. -/
theorem IsMorseLike.tendsto_wordIntegral_trunc_of_integrableOn (h : M.IsMorseLike) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ j, (w j).1 < (w j).2)
    (hint : IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume) :
    Tendsto (fun η : ℝ => (M.trunc fun _ => η).wordIntegral w) (nhdsWithin 0 (Ioi 0))
      (nhds (M.wordIntegral w)) := by
  unfold wordIntegral
  refine tendsto_integral_filter_of_dominated_convergence (fun τ => ‖M.wordIntegrand w τ‖)
    ?_ ?_ hint.norm ?_
  · -- the integrands of the cut-off pictures are measurable
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : 0 ≤ η := le_of_lt hη
    refine (measurable_wordIntegrand (M := M.trunc fun _ => η) w fun j => ?_).aestronglyMeasurable
    exact (h.continuousOn_form (hw j).ne).mono fun t ht =>
      ⟨Alive.of_trunc hη0 ht.1, Alive.of_trunc hη0 ht.2⟩
  · -- and bounded by the integrand of the picture
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : 0 ≤ η := le_of_lt hη
    refine Eventually.of_forall fun τ => ?_
    by_cases hal : ∀ j, (M.trunc fun _ => η).Alive (w j).1 (τ j) ∧
        (M.trunc fun _ => η).Alive (w j).2 (τ j)
    · rw [wordIntegrand_trunc_of_alive hη0 w τ hal]
    · rw [wordIntegrand_eq_zero (M.trunc fun _ => η) w τ hal, norm_zero]
      exact norm_nonneg _
  · -- at every sequence of heights they are eventually equal to it
    refine Eventually.of_forall fun τ => tendsto_nhds_of_eventually_eq ?_
    by_cases hal : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · have hd : ∀ (e : Fin M.c) (t : ℝ), M.Alive e t →
          ∀ᶠ η in nhdsWithin (0 : ℝ) (Ioi 0), (M.trunc fun _ => η).Alive e t := by
        intro e t he
        have h1 : ∀ᶠ η in nhds (0 : ℝ), η < t - M.lo e := Iio_mem_nhds (sub_pos.2 he.1)
        have h2 : ∀ᶠ η in nhds (0 : ℝ), η < M.hi e - t := Iio_mem_nhds (sub_pos.2 he.2)
        filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2]
          with η h1 h2
        have h3 : M.lo e + η < t := by linarith
        have h4 : t < M.hi e - η := by linarith
        exact ⟨h3, h4⟩
      have hev : ∀ᶠ η in nhdsWithin (0 : ℝ) (Ioi 0), ∀ j,
          (M.trunc fun _ => η).Alive (w j).1 (τ j) ∧ (M.trunc fun _ => η).Alive (w j).2 (τ j) :=
        Filter.eventually_all.2 fun j => (hd _ _ (hal j).1).and (hd _ _ (hal j).2)
      filter_upwards [hev, self_mem_nhdsWithin] with η hη hpos
      exact wordIntegrand_trunc_of_alive (le_of_lt hpos) w τ hη
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη0 : 0 ≤ η := le_of_lt hη
      rw [wordIntegrand_eq_zero M w τ hal]
      exact wordIntegrand_eq_zero (M.trunc fun _ => η) w τ fun hal' => hal fun j =>
        ⟨Alive.of_trunc hη0 (hal' j).1, Alive.of_trunc hη0 (hal' j).2⟩

/-- **The iterated integral of a word without isolated chord converges.**  In the picture of a
Morse knot the integrand of a word whose diagram has no isolated chord is integrable over the
strictly decreasing sequences of heights. -/
theorem IsMorseLike.integrableOn_wordIntegrand (h : M.IsMorseLike) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ j, (w j).1 < (w j).2)
    (hD : ¬ (wordDiagram M.up w).HasIsolatedChord) :
    IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume := by
  obtain ⟨C, hC, hb⟩ := h.const.exists_form_bound isOpen_univ (a := 0) (b := 0) (subset_univ _)
  exact h.integrableOn_wordIntegrand_of_form_bound w hw hD hC.le
    fun e f t => hb 0 (left_mem_Icc.2 le_rfl) e f t

/-- **The iterated integral is the limit of the cut-off integrals.**  In the picture of a Morse
knot the iterated integrals of a word without isolated chord in the pictures cut off at the
distance `η` from the critical levels converge to its iterated integral in the picture, as `η`
decreases to zero. -/
theorem IsMorseLike.tendsto_wordIntegral_trunc (h : M.IsMorseLike) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ j, (w j).1 < (w j).2)
    (hD : ¬ (wordDiagram M.up w).HasIsolatedChord) :
    Tendsto (fun η : ℝ => (M.trunc fun _ => η).wordIntegral w) (nhdsWithin 0 (Ioi 0))
      (nhds (M.wordIntegral w)) :=
  h.tendsto_wordIntegral_trunc_of_integrableOn w hw (h.integrableOn_wordIntegrand w hw hD)

end Picture

end Invariance

end Kontsevich

end
