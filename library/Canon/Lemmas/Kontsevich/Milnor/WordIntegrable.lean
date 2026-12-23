/-
Convergence of the iterated integrals of the picture of a Morse string link.
-/
import Canon.Lemmas.Kontsevich.Milnor.FormBound
import Canon.Lemmas.Kontsevich.Milnor.WordFeet
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable

/-!
# Convergence of the iterated integrals of a string picture

The iterated integral of a word of chords in the picture of a Morse string link is an improper
integral: the form of a pair of edges blows up at the ends of the edges, like an inverse square
root of the distance to the end, and for the two edges at a critical point like the inverse of
the distance to the critical level.  The first singularity is integrable.  The second one is not
integrable by itself; but if the word is guarded, then between a chord at a critical point and
the critical point there is another chord, a guard, with a foot on one of the two edges and the
other foot elsewhere, and on the decreasing sequences of heights the height of the guard is
nearer to the critical level.  A small power of the singularity is moved to the guard, and the
integrand is bounded by a product of integrable functions of one height each.

## Main results

* `StringPicture.IsMorseLike.integrableOn_wordIntegrand`: the integrand of a guarded word is
  integrable over the decreasing sequences of heights, given the bound of the forms.
* `StringPicture.IsMorseLike.tendsto_wordIntegral_trunc_of_integrableOn`: the iterated integrals
  of the cut-off pictures converge to the iterated integral of the picture, if the integrand is
  integrable.
* `StringPicture.IsMorseLike.tendsto_wordIntegral_trunc`: the iterated integral of a guarded
  word is the limit of its iterated integrals in the cut-off pictures.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter PowerSingularity

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

namespace StringPicture

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

/-! ### The levels of the critical points -/

/-- In the picture of a Morse string link the critical points at the two ends of an edge lie on
different levels. -/
theorem IsMorseLike.tipLevel_next_ne (hM : M.IsMorseLike h p) {e : Fin M.c} (he : M.IsTip e) :
    M.tipLevel (M.next e) ≠ M.tipLevel e := by
  have hup : M.up (M.next e) = !M.up e := hM.up_next e he
  have hlt := hM.lo_lt_hi (M.next e)
  unfold tipLevel Picture.tipLevel
  cases hu : M.up e
  · have h1 : M.lo (M.next e) = M.lo e := hM.lo_next e he hu
    simp only [hup, hu, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    linarith [h1]
  · have h1 : M.hi (M.next e) = M.hi e := hM.hi_next e he hu
    simp only [hup, hu, Bool.not_true, if_true, Bool.false_eq_true, if_false]
    linarith [h1]

/-- In the picture of a Morse string link, let a pair `q` of edges consist of the two edges at
the critical point number `e'`, have a foot on one of the two edges at the critical point
number `e`, and not consist of these two edges.  Then the two critical points lie on different
levels. -/
theorem IsMorseLike.tipLevel_ne_of_foot (hM : M.IsMorseLike h p) {q : Fin M.c × Fin M.c}
    {e e' : Fin M.c} (he : M.IsTip e) (he' : M.IsTip e') (hq : q = (e', M.next e'))
    (hfoot : q.1 = e ∨ q.2 = e ∨ q.1 = M.next e ∨ q.2 = M.next e)
    (hnot : q ≠ (e, M.next e)) : M.tipLevel e ≠ M.tipLevel e' := by
  subst hq
  have hne : e' ≠ e := by
    rintro rfl
    exact hnot rfl
  rcases hfoot with h' | h' | h' | h'
  · exact absurd h' hne
  · have h1 : M.next e' = e := h'
    rw [← h1]
    exact hM.tipLevel_next_ne he'
  · have h1 : e' = M.next e := h'
    rw [h1]
    exact (hM.tipLevel_next_ne he).symm
  · have h1 : M.next e' = M.next e := h'
    have h2 := he.val_next
    have h3 := he'.val_next
    rw [h1] at h3
    exact absurd (Fin.ext (by omega)) hne

/-- The guard is nearer to the critical point: in the picture of a Morse string link, along a
strictly decreasing sequence of heights, a height of one of the two edges at the critical point
number `e` which comes before the `j`-th height at a maximum, after it at a minimum, is at a
positive distance from the critical level, not larger than the distance of the `j`-th height. -/
theorem IsMorseLike.abs_sub_tipLevel_le_of_guard (hM : M.IsMorseLike h p) {d : ℕ}
    {τ : Fin d → ℝ} (hτ : StrictAnti τ) {e g : Fin M.c} (he : M.IsTip e) {i j : Fin d}
    (hij : if M.up e then i < j else j < i) (hg : g = e ∨ g = M.next e)
    (hgi : M.Alive g (τ i)) :
    0 < |τ i - M.tipLevel e| ∧ |τ i - M.tipLevel e| ≤ |τ j - M.tipLevel e| := by
  have hside := hM.tip_side he hg hgi
  cases hu : M.up e
  · rw [hu] at hij hside
    simp only [Bool.false_eq_true, if_false, one_mul] at hij hside
    have h1 : τ i < τ j := hτ hij
    rw [abs_of_pos hside, abs_of_pos (by linarith)]
    constructor <;> linarith
  · rw [hu] at hij hside
    simp only [if_true] at hij hside
    have h1 : τ j < τ i := hτ hij
    have h2 : τ i - M.tipLevel e < 0 := by linarith
    rw [abs_of_neg h2, abs_of_neg (by linarith)]
    constructor <;> linarith

/-! ### The bound of the form of a pair `e < f` -/

/-- Under the bound of the forms, the form of a pair `e < f` of edges is at most the constant
times the weights of the two edges and the inverse distance to the level of the critical point
at which `f` follows `e`. -/
theorem HasFormBound.norm_form_le_of_lt {C : ℝ} (hform : M.HasFormBound C) {e f : Fin M.c}
    (hef : e < f) {t : ℝ} (he : M.Alive e t) (hf : M.Alive f t) :
    ‖M.form (e, f) t‖ ≤ C * (M.edgeWeight e t + M.edgeWeight f t) + C * M.tipWeight e f t := by
  classical
  have h1 := hform e f t hef.ne he hf
  have h2 : ¬ (M.IsTip f ∧ e = M.next f) := by
    rintro ⟨hf', rfl⟩
    have h3 := hf'.val_next
    exact absurd (Fin.lt_def.1 hef) (by omega)
  rw [if_neg h2, add_zero] at h1
  refine h1.trans (le_of_eq ?_)
  unfold tipWeight
  split_ifs
  · rw [div_eq_mul_inv]
  · rw [mul_zero]

/-! ### Integrability -/

/-- **Convergence of the iterated integral of a guarded word.**  In the picture of a Morse
string link whose forms are bounded with the constant `C`, the integrand of a word of pairs
`e < f` of edges in which every chord at a critical point has a guard is integrable over the
strictly decreasing sequences of heights. -/
theorem IsMorseLike.integrableOn_wordIntegrand (hM : M.IsMorseLike h p) {C : ℝ} (hC : 0 ≤ C)
    (hform : M.HasFormBound C) {d : ℕ} (w : Fin d → Fin M.c × Fin M.c)
    (hw : ∀ j, (w j).1 < (w j).2) (hg : M.IsGuarded w) :
    IntegrableOn (M.wordIntegrand w) {τ : Fin d → ℝ | StrictAnti τ} volume := by
  classical
  -- the letters at a critical point and their guards
  set tip : Fin d → Prop := fun j => M.IsTip (w j).1 ∧ (w j).2 = M.next (w j).1 with htip
  have hex : ∀ j : Fin d, ∃ i : Fin d, tip j →
      (if M.up (w j).1 then i < j else j < i) ∧
      ((w i).1 = (w j).1 ∨ (w i).2 = (w j).1 ∨ (w i).1 = M.next (w j).1 ∨
        (w i).2 = M.next (w j).1) ∧ w i ≠ ((w j).1, M.next (w j).1) := by
    intro j
    by_cases hT : tip j
    · obtain ⟨i, hi⟩ := hg (w j).1 j hT.1 (Prod.ext rfl hT.2)
      exact ⟨i, fun _ => hi⟩
    · exact ⟨j, fun hT' => absurd hT' hT⟩
  choose g hg' using hex
  -- the exponent
  set θ : ℝ := 1 / (3 * (d : ℝ) + 3) with hθdef
  have hden : (0 : ℝ) < 3 * (d : ℝ) + 3 := by positivity
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one hden]
    linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hθP : θ * (3 * (Fintype.card (Fin d) : ℝ)) < 1 := by
    rw [Fintype.card_fin, hθdef, div_mul_eq_mul_div, one_mul, div_lt_one hden]
    linarith
  -- the functions of one variable
  set lev : Fin d → ℝ := fun j => M.tipLevel (w j).1 with hlev
  set Γ : Fin d → ℝ → ℝ := fun i => guardProd θ lev (fun j => tip j ∧ g j = i) with hΓ
  set Y : Fin d → ℝ → ℝ := fun j t => if tip j then C * |t - lev j| ^ (θ - 1) else 0 with hY
  set X : Fin d → ℝ → ℝ := fun i t =>
    C * (|t - M.lo (w i).1| ^ (-(1 / 2) : ℝ) + |t - M.hi (w i).1| ^ (-(1 / 2) : ℝ)
      + (|t - M.lo (w i).2| ^ (-(1 / 2) : ℝ) + |t - M.hi (w i).2| ^ (-(1 / 2) : ℝ))) with hX
  set J : Fin d → Set ℝ := fun i => {t | M.Alive (w i).1 t ∧ M.Alive (w i).2 t} with hJ
  set Φ : Fin d → ℝ → ℝ := fun i => (J i).indicator fun t => (X i t + Y i t) * Γ i t with hΦ
  have hY0 : ∀ j t, 0 ≤ Y j t := by
    intro j t
    simp only [hY]
    split_ifs
    · exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
    · exact le_refl 0
  have hX0 : ∀ i t, 0 ≤ X i t := fun i t => mul_nonneg hC (add_nonneg
    (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hΓ1 : ∀ i t, 1 ≤ Γ i t := fun i t => one_le_guardProd _ _ _ t
  have hΦ0 : ∀ i t, 0 ≤ Φ i t := fun i t =>
    indicator_nonneg (fun t _ => mul_nonneg (add_nonneg (hX0 i t) (hY0 i t))
      (zero_le_one.trans (hΓ1 i t))) t
  -- each function of one variable is integrable
  have hΦint : ∀ i, Integrable (Φ i) volume := by
    intro i
    rw [hΦ, integrable_indicator_iff (Picture.isOpen_alive M.toPicture _ _).measurableSet]
    have hsub : J i ⊆ Ioo (M.lo (w i).1) (M.hi (w i).1) := fun t ht => ht.1
    refine IntegrableOn.mono_set ?_ hsub
    have hσ : ∀ a : ℝ, IntegrableOn (fun t => C * (|t - a| ^ (-(1 / 2) : ℝ) * Γ i t))
        (Ioo (M.lo (w i).1) (M.hi (w i).1)) := fun a =>
      (integrableOn_rpow_mul_guardProd hθP lev _ a _ _).const_mul C
    have htipi : IntegrableOn (fun t => Y i t * Γ i t) (Ioo (M.lo (w i).1) (M.hi (w i).1)) := by
      by_cases hT : tip i
      · have hsep : ∀ j : Fin d, (tip j ∧ g j = i) → lev j ≠ lev i := by
          rintro j ⟨hTj, hgj⟩
          obtain ⟨-, hfoot, hnot⟩ := hg' j hTj
          rw [hgj] at hfoot hnot
          exact hM.tipLevel_ne_of_foot (q := w i) hTj.1 hT.1 (Prod.ext rfl hT.2) hfoot hnot
        have h1 := (integrableOn_tip_mul_guardProd hθ0 hθ1 hθP lev _ hsep
          (M.lo (w i).1) (M.hi (w i).1)).const_mul C
        refine h1.congr (Eventually.of_forall fun t => ?_)
        simp only [hY, hΓ, if_pos hT]
        ring
      · have h1 : (fun t => Y i t * Γ i t) = fun _ => (0 : ℝ) := by
          funext t
          simp only [hY, if_neg hT, zero_mul]
        rw [h1]
        exact integrableOn_zero
    have hsum := (((hσ (M.lo (w i).1)).add (hσ (M.hi (w i).1))).add
      ((hσ (M.lo (w i).2)).add (hσ (M.hi (w i).2)))).add htipi
    refine hsum.congr (Eventually.of_forall fun t => ?_)
    simp only [hX, Pi.add_apply]
    ring
  have hprod : Integrable (fun τ : Fin d → ℝ => ∏ i, Φ i (τ i)) volume :=
    Integrable.fintype_prod (f := Φ) (μ := fun _ => (volume : Measure ℝ)) hΦint
  -- the integrand is measurable
  have hmeas : Measurable (M.wordIntegrand w) :=
    Picture.measurable_wordIntegrand w fun j => hM.continuousOn_form (hw j).ne
  -- the bound on the decreasing sequences
  have hbound : ∀ τ : Fin d → ℝ, StrictAnti τ → ‖M.wordIntegrand w τ‖ ≤ ∏ i, Φ i (τ i) := by
    intro τ hτ
    by_cases hal : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · set F : Fin d → ℝ := fun j => if tip j then 1 + |τ (g j) - lev j| ^ (-θ) else 1 with hF
      have hF1 : ∀ j, 1 ≤ F j := by
        intro j
        simp only [hF]
        split_ifs
        · exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
        · exact le_refl 1
      -- a tip term is bounded through the guard
      have htipb : ∀ j : Fin d, C * M.tipWeight (w j).1 (w j).2 (τ j) ≤ Y j (τ j) * F j := by
        intro j
        by_cases hT : tip j
        · obtain ⟨hij, hfoot, -⟩ := hg' j hT
          obtain ⟨g', hgg, hgal⟩ : ∃ g', (g' = (w j).1 ∨ g' = M.next (w j).1) ∧
              M.Alive g' (τ (g j)) := by
            rcases hfoot with h1 | h1 | h1 | h1
            · exact ⟨_, Or.inl h1, (hal (g j)).1⟩
            · exact ⟨_, Or.inl h1, (hal (g j)).2⟩
            · exact ⟨_, Or.inr h1, (hal (g j)).1⟩
            · exact ⟨_, Or.inr h1, (hal (g j)).2⟩
          obtain ⟨hpos, hle⟩ := hM.abs_sub_tipLevel_le_of_guard hτ hT.1 hij hgg hgal
          have h1 := PowerSingularity.inv_le_rpow_mul_rpow hθ0.le hpos hle
          have h2 : 0 ≤ |τ j - lev j| ^ (θ - 1) := Real.rpow_nonneg (abs_nonneg _) _
          have h3 : 0 ≤ |τ (g j) - lev j| ^ (-θ) := Real.rpow_nonneg (abs_nonneg _) _
          have h4 : M.tipWeight (w j).1 (w j).2 (τ j) = |τ j - lev j|⁻¹ := by
            unfold tipWeight
            rw [if_pos hT]
          rw [h4]
          simp only [hY, hF, if_pos hT]
          calc C * |τ j - lev j|⁻¹
              ≤ C * (|τ j - lev j| ^ (θ - 1) * |τ (g j) - lev j| ^ (-θ)) :=
                mul_le_mul_of_nonneg_left h1 hC
            _ ≤ C * |τ j - lev j| ^ (θ - 1) * (1 + |τ (g j) - lev j| ^ (-θ)) := by
                nlinarith [mul_nonneg hC h2, mul_nonneg (mul_nonneg hC h2) h3]
        · have h4 : M.tipWeight (w j).1 (w j).2 (τ j) = 0 := by
            unfold tipWeight
            rw [if_neg hT]
          rw [h4]
          simp only [hY, if_neg hT, zero_mul, mul_zero, le_refl]
      -- the bound for one letter
      have hlet : ∀ j, ‖M.form (w j) (τ j)‖ ≤ (X j (τ j) + Y j (τ j)) * F j := by
        intro j
        have hf := hform.norm_form_le_of_lt (hw j) (hal j).1 (hal j).2
        rw [Picture.edgeWeight_eq_rpow (hal j).1, Picture.edgeWeight_eq_rpow (hal j).2] at hf
        have hXj := hX0 j (τ j)
        have hFj := hF1 j
        calc ‖M.form (w j) (τ j)‖ ≤ _ := hf
          _ ≤ X j (τ j) + Y j (τ j) * F j := by
              simp only [hX]
              linarith [htipb j]
          _ ≤ (X j (τ j) + Y j (τ j)) * F j := by
              nlinarith [mul_nonneg hXj (sub_nonneg.2 hFj)]
      -- the guard factors, regrouped by the guard
      have hreg : ∏ i, Γ i (τ i) = ∏ j, F j := by
        simp only [hΓ, guardProd]
        rw [Finset.prod_comm]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hT : tip j
        · simp only [hF, hT, true_and, if_true]
          rw [Finset.prod_ite_eq]
          simp only [Finset.mem_univ, if_true]
        · simp only [hF, hT, false_and, if_false, Finset.prod_const_one]
      have hL : ‖M.wordIntegrand w τ‖ = ∏ j, ‖M.form (w j) (τ j)‖ := by
        unfold Picture.wordIntegrand
        rw [norm_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [if_pos (hal j)]
      have hR : ∏ i, Φ i (τ i) = (∏ i, (X i (τ i) + Y i (τ i))) * ∏ j, F j := by
        rw [← hreg, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [hΦ]
        exact indicator_of_mem (show τ i ∈ J i from hal i) _
      rw [hL, hR, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hlet j
    · rw [Picture.wordIntegrand_eq_zero M.toPicture w τ hal, norm_zero]
      exact Finset.prod_nonneg fun i _ => hΦ0 i (τ i)
  exact hprod.integrableOn.mono' hmeas.aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_strictAnti d)).2 (Eventually.of_forall hbound))

/-! ### The cut-off pictures -/

/-- A height of an edge is a height of the edge in the string pictures cut off at small
distances from the ends of the edges. -/
theorem eventually_alive_trunc {e : Fin M.c} {t : ℝ} (he : M.Alive e t) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), (M.trunc η).Alive e t := by
  have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), η < t - M.lo e := Iio_mem_nhds (sub_pos.2 he.1)
  have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), η < M.hi e - t := Iio_mem_nhds (sub_pos.2 he.2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h2] with η h1 h2
  have h3 : M.lo e + η < t := by linarith
  have h4 : t < M.hi e - η := by linarith
  exact ⟨h3, h4⟩

/-- At heights of the edges of the string picture cut off at the distance `η ≥ 0` from the ends
of the edges, the integrand of a word in the cut-off picture is its integrand in the picture. -/
theorem wordIntegrand_trunc_of_alive {η : ℝ} (hη : 0 ≤ η) {d : ℕ}
    (w : Fin d → Fin M.c × Fin M.c) (τ : Fin d → ℝ)
    (hal : ∀ j, (M.trunc η).Alive (w j).1 (τ j) ∧ (M.trunc η).Alive (w j).2 (τ j)) :
    (M.trunc η).wordIntegrand w τ = M.wordIntegrand w τ :=
  Picture.wordIntegrand_trunc_of_alive (M := M.toPicture) hη w τ hal

/-- **The cut-off integrals converge.**  In the picture of a Morse string link, if the integrand
of a word is integrable over the strictly decreasing sequences of heights, then the iterated
integrals of the word in the pictures cut off at the distance `η` from the ends of the edges
converge to its iterated integral in the picture, as `η` decreases to zero. -/
theorem IsMorseLike.tendsto_wordIntegral_trunc_of_integrableOn (hM : M.IsMorseLike h p) {d : ℕ}
    (w : Fin d → Fin M.c × Fin M.c) (hw : ∀ j, (w j).1 < (w j).2)
    (hint : IntegrableOn (M.wordIntegrand w) {τ : Fin d → ℝ | StrictAnti τ} volume) :
    Tendsto (fun η : ℝ => (M.trunc η).wordIntegral w) (𝓝[>] 0) (𝓝 (M.wordIntegral w)) := by
  unfold Picture.wordIntegral
  refine tendsto_integral_filter_of_dominated_convergence (fun τ => ‖M.wordIntegrand w τ‖)
    ?_ ?_ hint.norm ?_
  · -- the integrands of the cut-off pictures are measurable
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : 0 ≤ η := le_of_lt hη
    refine (Picture.measurable_wordIntegrand (M := (M.trunc η).toPicture) w
      fun j => ?_).aestronglyMeasurable
    exact (hM.continuousOn_form (hw j).ne).mono fun t ht =>
      ⟨Picture.Alive.of_trunc (M := M.toPicture) hη0 ht.1,
        Picture.Alive.of_trunc (M := M.toPicture) hη0 ht.2⟩
  · -- and bounded by the integrand of the picture
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη0 : 0 ≤ η := le_of_lt hη
    refine Eventually.of_forall fun τ => ?_
    by_cases hal : ∀ j, (M.trunc η).Alive (w j).1 (τ j) ∧ (M.trunc η).Alive (w j).2 (τ j)
    · rw [wordIntegrand_trunc_of_alive hη0 w τ hal]
    · rw [Picture.wordIntegrand_eq_zero (M.trunc η).toPicture w τ hal, norm_zero]
      exact norm_nonneg _
  · -- at every sequence of heights they are eventually equal to it
    refine Eventually.of_forall fun τ => tendsto_nhds_of_eventually_eq ?_
    by_cases hal : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j,
          (M.trunc η).Alive (w j).1 (τ j) ∧ (M.trunc η).Alive (w j).2 (τ j) :=
        Filter.eventually_all.2 fun j =>
          (eventually_alive_trunc (hal j).1).and (eventually_alive_trunc (hal j).2)
      filter_upwards [hev, self_mem_nhdsWithin] with η hη hpos
      exact wordIntegrand_trunc_of_alive (le_of_lt hpos) w τ hη
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hη0 : 0 ≤ η := le_of_lt hη
      rw [Picture.wordIntegrand_eq_zero M.toPicture w τ hal]
      exact Picture.wordIntegrand_eq_zero (M.trunc η).toPicture w τ fun hal' => hal fun j =>
        ⟨Picture.Alive.of_trunc (M := M.toPicture) hη0 (hal' j).1,
          Picture.Alive.of_trunc (M := M.toPicture) hη0 (hal' j).2⟩

/-- **The iterated integral of a guarded word is the limit of the cut-off integrals.**  In the
picture of a Morse string link whose forms are bounded with the constant `C`, the iterated
integrals of a guarded word of pairs `e < f` of edges in the pictures cut off at the distance
`η` from the ends of the edges converge to its iterated integral in the picture, as `η`
decreases to zero. -/
theorem IsMorseLike.tendsto_wordIntegral_trunc (hM : M.IsMorseLike h p) {C : ℝ} (hC : 0 ≤ C)
    (hform : M.HasFormBound C) {d : ℕ} (w : Fin d → Fin M.c × Fin M.c)
    (hw : ∀ j, (w j).1 < (w j).2) (hg : M.IsGuarded w) :
    Tendsto (fun η : ℝ => (M.trunc η).wordIntegral w) (𝓝[>] 0) (𝓝 (M.wordIntegral w)) :=
  hM.tendsto_wordIntegral_trunc_of_integrableOn w hw
    (hM.integrableOn_wordIntegrand hC hform w hw hg)

end StringPicture

end Milnor

end Kontsevich

end
