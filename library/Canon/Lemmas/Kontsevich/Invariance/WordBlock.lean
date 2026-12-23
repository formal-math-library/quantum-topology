/-
Uniform bounds for the iterated integrals of a word above and below a level.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable
import Canon.Lemmas.Kontsevich.Invariance.FormBound
import Canon.Lemmas.Analysis.GuardedProduct

/-!
# Uniform bounds for the integrals of a word above and below a level

In the picture of a Morse knot the iterated integral of a word of chords converges when every
letter that joins the two edges at a critical point has a guard, a letter nearer to the critical
point with a foot on one of the two edges
(`Picture.IsMorseLike.integrableOn_wordIntegrand_of_form_bound`).  Here the picture is cut at a
level `a`, and only the part above the level, or only the part below it, is integrated.  Then
guards are needed only for the critical points on that side of the level; and if the level moves
in a window that contains no critical level, the integrals are bounded uniformly in the level:
a critical point on the other side stays at a distance from all heights of the integral, so its
pole is bounded there, and the integrand is bounded by one integrable product of functions of
one height each (`PowerSingularity.integrableOn_prod_poleBound`).

## Main results

* `Picture.IsMorseLike.exists_integrableOn_prod_norm_form_le`: the product of the norms of the
  forms of the letters of a word, at heights in a bounded set, is bounded by a function that is
  integrable over the decreasing sequences of heights, if the critical points near the set have
  guards.
* `Picture.IsMorseLike.exists_norm_clipBelow_wordIntegral_le`: the uniform bound for the integrals
  above a level.
* `Picture.IsMorseLike.exists_norm_clipAbove_wordIntegral_le`: the uniform bound for the integrals
  below a level.
-/

open MeasureTheory Set Filter PowerSingularity

namespace Kontsevich

namespace Invariance

namespace Picture

variable {M : Picture}

/-- **A majorant for the letters of a word with guards on one side.**  In the picture of a Morse
knot let `U` be a measurable set of heights inside a bounded interval, and let `good` be a
property of critical points such that every critical point without it is at distance at least
`d > 0` from all heights of `U`.  If every letter of a word that consists of the two edges at a
critical point with the property has a guard in the word, then the product of the norms of the
forms of the letters, at heights of `U` that are heights of the edges of the letters, is bounded
by a nonnegative function of the sequence of heights that is integrable over the strictly
decreasing sequences. -/
theorem IsMorseLike.exists_integrableOn_prod_norm_form_le (hM : M.IsMorseLike) {d : ℝ}
    (hd : 0 < d) {U : Set ℝ} (hU : MeasurableSet U) {A B : ℝ} (hUAB : U ⊆ Ioo A B)
    (good : Fin M.c → Prop)
    (hfar : ∀ e, ¬ good e → ∀ t ∈ U, d ≤ |t - M.tipLevel e|) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ j, (w j).1 ≠ (w j).2)
    (hg : ∀ (e : Fin M.c) (j : Fin m), good e →
      (w j = (e, finRotate M.c e) ∨ w j = (finRotate M.c e, e)) →
      ∃ i, (if M.up e then i < j else j < i) ∧
        ((w i).1 = e ∨ (w i).2 = e ∨ (w i).1 = finRotate M.c e ∨ (w i).2 = finRotate M.c e) ∧
        ¬ (w i = (e, finRotate M.c e) ∨ w i = (finRotate M.c e, e))) :
    ∃ G : (Fin m → ℝ) → ℝ, IntegrableOn G {τ : Fin m → ℝ | StrictAnti τ} volume ∧
      (∀ τ, 0 ≤ G τ) ∧
      ∀ τ : Fin m → ℝ, (∀ j, τ j ∈ U ∧ M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) →
        ∏ j, ‖M.form (w j) (τ j)‖ ≤ G τ := by
  classical
  obtain ⟨C, hC, hb⟩ := hM.const.exists_form_bound isOpen_univ (a := 0) (b := 0) (subset_univ _)
  have hform : ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t)
        + (if f = finRotate M.c e then C / |t - M.tipLevel e| else 0)
        + (if e = finRotate M.c f then C / |t - M.tipLevel f| else 0) :=
    fun e f t => hb 0 (left_mem_Icc.2 le_rfl) e f t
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
  -- the poles: the slots at a critical point that needs a guard
  set Q : Fin m × Bool → Prop := fun p => ot p = finRotate M.c (ed p) ∧ good (ed p) with hQ
  have hex : ∀ p : {p : Fin m × Bool // Q p}, ∃ i : Fin m,
      (if M.up (ed p.1) then i < p.1.1 else p.1.1 < i) ∧
      ((w i).1 = ed p.1 ∨ (w i).2 = ed p.1 ∨ (w i).1 = finRotate M.c (ed p.1) ∨
        (w i).2 = finRotate M.c (ed p.1)) ∧
      ¬ (w i = (ed p.1, finRotate M.c (ed p.1)) ∨ w i = (finRotate M.c (ed p.1), ed p.1)) :=
    fun p => hg (ed p.1) p.1.1 p.2.2 (hpair p.1 p.2.1)
  choose g hg' using hex
  -- the constant
  set C' : ℝ := C + 2 * C / d * Real.sqrt (B - A) with hC'
  have hCd : 0 ≤ 2 * C / d := div_nonneg (by linarith) hd.le
  have hCC' : C ≤ C' := by
    rw [hC']
    linarith [mul_nonneg hCd (Real.sqrt_nonneg (B - A))]
  have hC'0 : 0 ≤ C' := hC.le.trans hCC'
  -- the majorant
  set J : Fin m → Set ℝ := fun i => U ∩ {t | M.Alive (w i).1 t ∧ M.Alive (w i).2 t} with hJ
  set pts : Fin m → Fin 5 → ℝ := fun i =>
    ![M.lo (w i).1, M.hi (w i).1, M.lo (w i).2, M.hi (w i).2, A] with hpts
  set lev : {p : Fin m × Bool // Q p} → ℝ := fun p => M.tipLevel (ed p.1) with hlev
  set letter : {p : Fin m × Bool // Q p} → Fin m := fun p => p.1.1 with hletter
  refine ⟨fun τ => ∏ i, poleBound C' (J i) (pts i) lev letter i (τ i), ?_, ?_, ?_⟩
  · refine integrableOn_prod_poleBound
      (fun i => hU.inter (M.isOpen_alive _ _).measurableSet) (fun i t ht => hUAB ht.1) pts
      letter g lev hC'0 (measurableSet_strictAnti m) ?_ ?_
    · intro p τ hτ hal
      obtain ⟨hij, hfoot, -⟩ := hg' p
      obtain ⟨g', hg1, hgal⟩ : ∃ g', (g' = ed p.1 ∨ g' = finRotate M.c (ed p.1)) ∧
          M.Alive g' (τ (g p)) := by
        rcases hfoot with h1 | h1 | h1 | h1
        · exact ⟨_, Or.inl h1, (hal (g p)).2.1⟩
        · exact ⟨_, Or.inl h1, (hal (g p)).2.2⟩
        · exact ⟨_, Or.inr h1, (hal (g p)).2.1⟩
        · exact ⟨_, Or.inr h1, (hal (g p)).2.2⟩
      exact hM.abs_sub_tipLevel_le_of_guard hτ hij hg1 hgal
    · intro p q hq
      obtain ⟨-, hfoot, hnot⟩ := hg' p
      have hq' := hpair q.1 q.2.1
      rw [show q.1.1 = g p from hq] at hq'
      exact (hM.tipLevel_ne_of_foot hq' hfoot hnot).symm
  · exact fun τ => Finset.prod_nonneg fun i _ => poleBound_nonneg hC'0 _ _ _ _ _ _
  · intro τ hal
    refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
    obtain ⟨htU, hal1, hal2⟩ := hal j
    obtain ⟨h1, h2, h3, h4⟩ := hslot j
    have hmem : τ j ∈ J j := ⟨htU, hal1, hal2⟩
    have hAB := hUAB htU
    unfold poleBound
    rw [indicator_of_mem hmem]
    -- the poles of the letter
    have hnn : ∀ p ∈ Finset.univ.filter fun p : {p : Fin m × Bool // Q p} => letter p = j,
        0 ≤ C' / |τ j - lev p| := fun p _ => div_nonneg hC'0 (abs_nonneg _)
    have hin : ∀ (b : Bool) (hb : Q (j, b)), (⟨(j, b), hb⟩ : {p : Fin m × Bool // Q p}) ∈
        Finset.univ.filter fun p : {p : Fin m × Bool // Q p} => letter p = j := fun b hb =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    have hpole : (if Q (j, false) then C' / |τ j - M.tipLevel (ed (j, false))| else 0) +
        (if Q (j, true) then C' / |τ j - M.tipLevel (ed (j, true))| else 0) ≤
        ∑ p with letter p = j, C' / |τ j - lev p| := by
      by_cases hf : Q (j, false) <;> by_cases ht : Q (j, true)
      · rw [if_pos hf, if_pos ht]
        exact Finset.add_le_sum hnn (hin false hf) (hin true ht)
          (fun h => by simpa using congrArg (fun p => p.1.2) h)
      · rw [if_pos hf, if_neg ht, add_zero]
        exact Finset.single_le_sum hnn (hin false hf)
      · rw [if_neg hf, if_pos ht, zero_add]
        exact Finset.single_le_sum hnn (hin true ht)
      · rw [if_neg hf, if_neg ht, add_zero]
        exact Finset.sum_nonneg hnn
    -- a slot at a critical point: a pole, or far away
    have hslotb : ∀ p : Fin m × Bool, p.1 = j →
        (if ot p = finRotate M.c (ed p) then C / |τ j - M.tipLevel (ed p)| else 0) ≤
          (if Q p then C' / |τ j - M.tipLevel (ed p)| else 0) + C / d := by
      intro p hp
      by_cases hT : ot p = finRotate M.c (ed p)
      · rw [if_pos hT]
        by_cases hgd : good (ed p)
        · rw [if_pos ⟨hT, hgd⟩]
          have := div_le_div_of_nonneg_right hCC' (abs_nonneg (τ j - M.tipLevel (ed p)))
          linarith [div_nonneg hC.le hd.le]
        · rw [if_neg fun h => hgd h.2, zero_add]
          exact div_le_div_of_nonneg_left hC.le hd (hfar _ hgd _ htU)
      · rw [if_neg hT, if_neg fun h => hT h.1, zero_add]
        exact div_nonneg hC.le hd.le
    -- the constant is absorbed by the singularity at the end of the interval
    have hone : 1 ≤ Real.sqrt (B - A) * |τ j - A| ^ (-(1 / 2) : ℝ) := by
      have h5 : 0 < τ j - A := sub_pos.2 hAB.1
      rw [abs_of_pos h5, Real.rpow_neg h5.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
        one_le_div (Real.sqrt_pos.2 h5)]
      exact Real.sqrt_le_sqrt (by linarith [hAB.2])
    have hf := hform (w j).1 (w j).2 (τ j) (hw j) hal1 hal2
    rw [edgeWeight_eq_rpow hal1, edgeWeight_eq_rpow hal2] at hf
    rw [Prod.mk.eta] at hf
    have ht0 := hslotb (j, false) rfl
    have ht1 := hslotb (j, true) rfl
    generalize (if Q (j, false) then C' / |τ j - M.tipLevel (ed (j, false))| else 0) = S₀
      at ht0 hpole
    generalize (if Q (j, true) then C' / |τ j - M.tipLevel (ed (j, true))| else 0) = S₁
      at ht1 hpole
    rw [h1, h2] at ht0
    rw [h3, h4] at ht1
    have hsum : ∑ k, |τ j - pts j k| ^ (-(1 / 2) : ℝ) =
        |τ j - M.lo (w j).1| ^ (-(1 / 2) : ℝ) + |τ j - M.hi (w j).1| ^ (-(1 / 2) : ℝ) +
          |τ j - M.lo (w j).2| ^ (-(1 / 2) : ℝ) + |τ j - M.hi (w j).2| ^ (-(1 / 2) : ℝ) +
          |τ j - A| ^ (-(1 / 2) : ℝ) := by
      rw [Fin.sum_univ_five]
      simp [hpts]
    rw [hsum]
    have hr1 : 0 ≤ |τ j - M.lo (w j).1| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hr2 : 0 ≤ |τ j - M.hi (w j).1| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hr3 : 0 ≤ |τ j - M.lo (w j).2| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hr4 : 0 ≤ |τ j - M.hi (w j).2| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hr5 : 0 ≤ |τ j - A| ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    have hab : 2 * C / d ≤ C' * |τ j - A| ^ (-(1 / 2) : ℝ) := by
      have h6 : 2 * C / d * 1 ≤ 2 * C / d * (Real.sqrt (B - A) * |τ j - A| ^ (-(1 / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hone hCd
      rw [hC', add_mul]
      nlinarith [mul_nonneg hC.le hr5]
    have hfour : C * (|τ j - M.lo (w j).1| ^ (-(1 / 2) : ℝ) + |τ j - M.hi (w j).1| ^ (-(1 / 2) : ℝ)
        + (|τ j - M.lo (w j).2| ^ (-(1 / 2) : ℝ) + |τ j - M.hi (w j).2| ^ (-(1 / 2) : ℝ))) ≤
        C' * (|τ j - M.lo (w j).1| ^ (-(1 / 2) : ℝ) + |τ j - M.hi (w j).1| ^ (-(1 / 2) : ℝ)
        + (|τ j - M.lo (w j).2| ^ (-(1 / 2) : ℝ) + |τ j - M.hi (w j).2| ^ (-(1 / 2) : ℝ))) :=
      mul_le_mul_of_nonneg_right hCC' (by linarith)
    have hd2 : 2 * C / d = C / d + C / d := by ring
    linarith

/-- The level of a critical point is outside a window that contains no end of an edge. -/
theorem tipLevel_notMem_of_forall {h₁ d : ℝ}
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (e : Fin M.c) : M.tipLevel e ∉ Icc (h₁ - d) (h₁ + d) := by
  unfold tipLevel
  split_ifs
  · exact (hwin e).2
  · exact (hwin e).1

/-- In the picture of a Morse knot, the integrals of a word over the heights above a level `a`
are bounded uniformly in `a` in a window `[h₁, h₁ + d]` without critical levels, if every chord
of the word that joins the two edges at a critical point above `h₁` has a guard in the word. -/
theorem IsMorseLike.exists_norm_clipBelow_wordIntegral_le (hM : M.IsMorseLike) {h₁ d : ℝ}
    (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (x : List (Fin M.c × Fin M.c)) (hx : ∀ q ∈ x, q.1 ≠ q.2)
    (hg : ∀ (e : Fin M.c) (j : Fin x.length), h₁ < M.tipLevel e →
      (x.get j = (e, finRotate M.c e) ∨ x.get j = (finRotate M.c e, e)) →
      ∃ i, (if M.up e then i < j else j < i) ∧
        ((x.get i).1 = e ∨ (x.get i).2 = e ∨ (x.get i).1 = finRotate M.c e ∨
          (x.get i).2 = finRotate M.c e) ∧
        ¬ (x.get i = (e, finRotate M.c e) ∨ x.get i = (finRotate M.c e, e))) :
    ∃ K : ℝ, ∀ a ∈ Icc h₁ (h₁ + d), ‖(M.clipBelow a).wordIntegral x.get‖ ≤ K := by
  classical
  have hB : ∀ e, M.hi e < 1 + ∑ e, |M.hi e| := fun e =>
    lt_of_le_of_lt ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun e => |M.hi e|) (fun e _ => abs_nonneg _)
        (Finset.mem_univ e))) (lt_one_add _)
  obtain ⟨G, hGint, hG0, hGle⟩ := hM.exists_integrableOn_prod_norm_form_le hd
    (U := Ioo h₁ (1 + ∑ e, |M.hi e|)) measurableSet_Ioo subset_rfl (fun e => h₁ < M.tipLevel e)
    (fun e he t ht => by
      have h1 := tipLevel_notMem_of_forall hwin e
      have h2 : M.tipLevel e < h₁ - d := by
        by_contra h3
        exact h1 ⟨not_lt.1 h3, by linarith [not_lt.1 he]⟩
      rw [abs_of_pos (by linarith [ht.1])]
      linarith [ht.1])
    x.get (fun j => hx _ (List.get_mem _ _)) hg
  refine ⟨∫ τ in {τ : Fin x.length → ℝ | StrictAnti τ}, G τ, fun a ha => ?_⟩
  unfold wordIntegral
  refine norm_integral_le_of_norm_le hGint (Eventually.of_forall fun τ => ?_)
  by_cases hal : ∀ j, (M.clipBelow a).Alive (x.get j).1 (τ j) ∧
      (M.clipBelow a).Alive (x.get j).2 (τ j)
  · have h1 : (M.clipBelow a).wordIntegrand x.get τ = ∏ j, M.form (x.get j) (τ j) := by
      unfold wordIntegrand
      exact Finset.prod_congr rfl fun j _ => if_pos (hal j)
    rw [h1, norm_prod]
    refine hGle τ fun j => ?_
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hal j
    exact ⟨⟨lt_of_le_of_lt ha.1 (lt_of_le_of_lt (le_max_right _ _) h2), h3.trans (hB _)⟩,
      ⟨lt_of_le_of_lt (le_max_left _ _) h2, h3⟩, ⟨lt_of_le_of_lt (le_max_left _ _) h4, h5⟩⟩
  · rw [wordIntegrand_eq_zero _ _ _ hal, norm_zero]
    exact hG0 τ

/-- In the picture of a Morse knot, the integrals of a word over the heights below a level `a`
are bounded uniformly in `a` in a window `[h₁ - d, h₁]` without critical levels, if every chord
of the word that joins the two edges at a critical point below `h₁` has a guard in the word. -/
theorem IsMorseLike.exists_norm_clipAbove_wordIntegral_le (hM : M.IsMorseLike) {h₁ d : ℝ}
    (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (x : List (Fin M.c × Fin M.c)) (hx : ∀ q ∈ x, q.1 ≠ q.2)
    (hg : ∀ (e : Fin M.c) (j : Fin x.length), M.tipLevel e < h₁ →
      (x.get j = (e, finRotate M.c e) ∨ x.get j = (finRotate M.c e, e)) →
      ∃ i, (if M.up e then i < j else j < i) ∧
        ((x.get i).1 = e ∨ (x.get i).2 = e ∨ (x.get i).1 = finRotate M.c e ∨
          (x.get i).2 = finRotate M.c e) ∧
        ¬ (x.get i = (e, finRotate M.c e) ∨ x.get i = (finRotate M.c e, e))) :
    ∃ K : ℝ, ∀ a ∈ Icc (h₁ - d) h₁, ‖(M.clipAbove a).wordIntegral x.get‖ ≤ K := by
  classical
  have hA : ∀ e, -(1 + ∑ e, |M.lo e|) < M.lo e := fun e => by
    have h1 := Finset.single_le_sum (f := fun e => |M.lo e|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ e)
    linarith [neg_abs_le (M.lo e)]
  obtain ⟨G, hGint, hG0, hGle⟩ := hM.exists_integrableOn_prod_norm_form_le hd
    (U := Ioo (-(1 + ∑ e, |M.lo e|)) h₁) measurableSet_Ioo subset_rfl
    (fun e => M.tipLevel e < h₁)
    (fun e he t ht => by
      have h1 := tipLevel_notMem_of_forall hwin e
      have h2 : h₁ + d < M.tipLevel e := by
        by_contra h3
        exact h1 ⟨by linarith [not_lt.1 he], not_lt.1 h3⟩
      rw [abs_of_neg (by linarith [ht.2])]
      linarith [ht.2])
    x.get (fun j => hx _ (List.get_mem _ _)) hg
  refine ⟨∫ τ in {τ : Fin x.length → ℝ | StrictAnti τ}, G τ, fun a ha => ?_⟩
  unfold wordIntegral
  refine norm_integral_le_of_norm_le hGint (Eventually.of_forall fun τ => ?_)
  by_cases hal : ∀ j, (M.clipAbove a).Alive (x.get j).1 (τ j) ∧
      (M.clipAbove a).Alive (x.get j).2 (τ j)
  · have h1 : (M.clipAbove a).wordIntegrand x.get τ = ∏ j, M.form (x.get j) (τ j) := by
      unfold wordIntegrand
      exact Finset.prod_congr rfl fun j _ => if_pos (hal j)
    rw [h1, norm_prod]
    refine hGle τ fun j => ?_
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hal j
    exact ⟨⟨(hA _).trans h2, lt_of_lt_of_le (lt_of_lt_of_le h3 (min_le_right _ _)) ha.2⟩,
      ⟨h2, lt_of_lt_of_le h3 (min_le_left _ _)⟩, ⟨h4, lt_of_lt_of_le h5 (min_le_left _ _)⟩⟩
  · rw [wordIntegrand_eq_zero _ _ _ hal, norm_zero]
    exact hG0 τ

end Picture

end Invariance

end Kontsevich
