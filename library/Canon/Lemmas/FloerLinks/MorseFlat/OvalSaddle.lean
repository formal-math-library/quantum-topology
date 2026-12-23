/-
A saddle that merges two ovals is a flat event.
-/
import Canon.Knot.CobordismReverse
import Canon.Lemmas.FloerLinks.MorseFlat.DiscDrawing
import Canon.Lemmas.FloerLinks.MorseFlat.DiscFixed
import Canon.Lemmas.FloerLinks.MorseFlat.Retime
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleMove
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleStep
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleSurgery
import Canon.Lemmas.Knot.Cobordism.SaddleConnected
import Canon.Lemmas.Knot.Cobordism.SaddleEuler

/-!
# Two ovals merge

The saddle from an ellipse to two ovals, run backwards, merges the ovals.  In a disc round the
critical point its levels are the curves `x₀² = γ x₁ t` of one profile, and outside the disc
nothing moves.  So it is a flat event between drawings of the ovals and of the ellipse.

## Main results

* `FloerLinks.MorseFlat.OvalSaddle.exists_flatEvent`: the merging saddle as a flat event.
-/

open Set FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.MorseFlat.OvalSaddle

/-- A disc whose rim meets all levels of the saddle in the points `(± 2 / 5, ± 6 / 5)`, with a
square in it. -/
def square : SquareInDisc where
  lam := 1 / 5
  u := 2 / 5
  v := 6 / 5
  r := √(8 / 5)
  lam_pos := by norm_num
  two_lam_le := by norm_num
  u_le := by norm_num
  r_pos := by positivity
  sq_add_sq := by rw [Real.sq_sqrt (by norm_num)]; norm_num

theorem sq_radius : square.r ^ 2 = 8 / 5 := Real.sq_sqrt (by norm_num)

/-! ### The levels -/

/-- Half the gap between the two arcs of a level. -/
def gap (t : ℝ) : ℝ := √(1 - 15 / (16 * max (saddleTime t) (15 / 16)))

theorem continuous_gap : Continuous gap := by
  have h := contDiff_saddleTime.continuous
  have h0 : ∀ t, 16 * max (saddleTime t) (15 / 16) ≠ 0 := fun t =>
    (mul_pos (by norm_num) (lt_max_of_lt_right (by norm_num))).ne'
  exact (continuous_const.sub (continuous_const.div
    (continuous_const.mul (h.max continuous_const)) h0)).sqrt

theorem gap_of_le {t : ℝ} (h : t ≤ 1 / 2) : gap t = 0 := by
  have : saddleTime t ≤ 15 / 16 := by
    rcases h.eq_or_lt with rfl | h
    exacts [saddleTime_half.le, (saddleTime_lt h).le]
  rw [gap, max_eq_right this]
  norm_num

theorem sq_gap {t : ℝ} (h : 1 / 2 < t) : gap t ^ 2 = saddleZeroSq t := by
  rw [gap, max_eq_left (saddleTime_gt h).le, ← saddleZeroSq, Real.sq_sqrt (saddleZeroSq_pos h).le]

theorem gap_nonneg (t : ℝ) : 0 ≤ gap t := Real.sqrt_nonneg _

theorem gap_eq_zero_iff {t : ℝ} : gap t = 0 ↔ t ≤ 1 / 2 :=
  ⟨fun h => not_lt.1 fun ht => (saddleZeroSq_pos ht).ne (by rw [← sq_gap ht, h]; norm_num),
    gap_of_le⟩

theorem gap_le (t : ℝ) : gap t ≤ 1 / 4 := by
  rcases le_or_gt t (1 / 2) with h | h
  · rw [gap_of_le h]
    norm_num
  · exact abs_le_of_sq_le_sq' (by linarith [sq_gap h, saddleZeroSq_le h]) (by norm_num) |>.2

/-- Where the profile is not positive. -/
theorem profile_sign {q : ℝ} (hq : |q| ≤ 6 / 5) (t : ℝ) :
    (saddleProfile q t ≤ 0 ↔ 1 / 2 ≤ t ∧ |q| ≤ gap t) ∧ (saddleProfile q t < 0 ↔ |q| < gap t) := by
  have hq2 : q ^ 2 ≤ 36 / 25 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg q]
  rcases le_or_gt (q ^ 2) 1 with h1 | h1
  · rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · have := saddleProfile_pos h1 ht
      rw [gap_of_le ht.le]
      exact ⟨iff_of_false this.not_ge fun h => h.1.not_gt ht,
        iff_of_false this.not_gt (abs_nonneg q).not_gt⟩
    · have hp : saddleProfile q (1 / 2) = (4 - q ^ 2) / 16 * (1 - saddleBump q * (1 - q ^ 2)) := by
        rw [saddleProfile, saddleTime_half]
        ring
      have hb : saddleBump q * (1 - q ^ 2) ≤ 1 - q ^ 2 :=
        mul_le_of_le_one_left (by linarith) (saddleBump_le_one q)
      have h0 : 0 ≤ saddleProfile q (1 / 2) := by
        rw [hp]
        exact mul_nonneg (by linarith) (by nlinarith [sq_nonneg q])
      rw [gap_of_le le_rfl]
      refine ⟨⟨fun h => ⟨le_rfl, ?_⟩, fun h => ?_⟩,
        iff_of_false h0.not_gt (abs_nonneg q).not_gt⟩
      · rw [hp] at h
        have : q ^ 2 ≤ 0 := by
          by_contra hne
          exact h.not_gt (mul_pos (by linarith) (by linarith [not_le.1 hne]))
        rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg q)), abs_zero]
      · obtain rfl : q = 0 := abs_eq_zero.1 (le_antisymm h.2 (abs_nonneg q))
        rw [hp, saddleBump_of_sq_le (by norm_num)]
        norm_num
    · have h : ∀ {a b : ℝ}, 0 ≤ b → (a ^ 2 < b ^ 2 ↔ |a| < b) ∧ (a ^ 2 = b ^ 2 ↔ |a| = b) :=
        fun hb => ⟨by rw [sq_lt_sq, abs_of_nonneg hb],
          by rw [sq_eq_sq_iff_abs_eq_abs, abs_of_nonneg hb]⟩
      rw [le_iff_lt_or_eq, saddleProfile_neg_iff h1 ht, saddleProfile_eq_zero_iff_sq h1 ht,
        ← sq_gap ht, (h (gap_nonneg t)).1, (h (gap_nonneg t)).2, ← le_iff_lt_or_eq]
      exact ⟨(and_iff_right ht.le).symm, Iff.rfl⟩
  · have hpos : 0 < saddleProfile q t := by
      rw [saddleProfile_of_le_sq (by linarith)]
      linarith
    have hg : gap t < |q| := by
      have := gap_le t
      nlinarith [sq_abs q, abs_nonneg q]
    exact ⟨iff_of_false hpos.not_ge fun h => h.2.not_gt hg, iff_of_false hpos.not_gt hg.not_gt⟩

/-- Outside the disc all levels are on the ellipse. -/
theorem profile_outside {p q : ℝ} (h : 8 / 5 ≤ p ^ 2 + q ^ 2) (t : ℝ) :
    (p ^ 2 = saddleProfile q t ↔ p ^ 2 = (4 - q ^ 2) / 16) ∧
      (p ^ 2 = saddleProfile q t → 36 / 25 ≤ q ^ 2) := by
  have key : p ^ 2 = saddleProfile q t → 9 / 16 ≤ q ^ 2 := fun e => by
    have : q ^ 2 ≤ 4 := not_lt.1 fun h4 =>
      (saddleProfile_neg_of_lt h4 t).not_ge (e ▸ sq_nonneg p)
    linarith [saddleProfile_le this t]
  have key' : p ^ 2 = (4 - q ^ 2) / 16 → 36 / 25 ≤ q ^ 2 := fun e => by linarith
  exact ⟨⟨fun e => by rw [e, saddleProfile_of_le_sq (key e)],
    fun e => by rw [e, saddleProfile_of_le_sq (by linarith [key' e])]⟩,
    fun e => key' (by rw [e, saddleProfile_of_le_sq (key e)])⟩

/-! ### The sense of the two ends -/

/-- The two ovals run along the field of the saddle. -/
theorem exists_deriv_top (i : Fin 2) (θ : ℝ) :
    ∃ a : ℝ, 0 < a ∧ deriv (saddleTop i) θ = a • saddleField (saddleTop i θ, 1) := by
  have hN := ovalN_pos (a := 1 / 4) (b := 2) (by norm_num) (fun _ hq => saddleNu_pos_of_mem hq) θ
  refine ⟨(2 * ovalN (1 / 4) 2 saddleNu θ)⁻¹, inv_pos.2 (by linarith), ?_⟩
  rw [saddleTop_apply, saddleTopCurve, saddleField_ovalCurve (by norm_num) contDiff_saddleNu
    (fun _ hq => saddleNu_pos_of_mem hq) (saddleSign_eq i)
    (fun q => saddleProfile_eq_mul_saddleNu q (by norm_num)) θ, smul_smul,
    inv_mul_cancel₀ (by linarith), one_smul]
  rfl

/-- So does the ellipse. -/
theorem exists_deriv_bottom (i : Fin 1) (θ : ℝ) :
    ∃ a : ℝ, 0 < a ∧ deriv (saddleBottom i) θ = a • saddleField (saddleBottom i θ, 0) := by
  have hN := ovalN_pos (a := -2) (b := 2) (ν := fun _ => 1 / 16) (by norm_num)
    (fun _ _ => by norm_num) θ
  refine ⟨(2 * ovalN (-2) 2 (fun _ => 1 / 16) θ)⁻¹, inv_pos.2 (by linarith), ?_⟩
  rw [saddleBottom_apply, saddleBottomCurve, saddleField_ovalCurve (by norm_num) contDiff_const
    (fun _ _ => by norm_num) (Or.inl rfl)
    (fun q => saddleProfile_eq_mul_const q (by norm_num)) θ, smul_smul,
    inv_mul_cancel₀ (by linarith), one_smul]
  rfl

/-- Outside the disc the field does not change. -/
theorem field_outside {x : EuclideanSpace ℝ (Fin 3)} (h : 9 / 16 < x 1 ^ 2) (t : ℝ) :
    saddleField (x, t) = !₂[-x 1 / 8, 2 * x 0, 0] := by
  rw [saddleField]
  show !₂[deriv (fun q => saddleProfile q t) (x 1), 2 * x 0, 0] = _
  rw [(hasDerivAt_saddleProfile_fst_of_lt_sq h t).deriv]

/-- A curve along the field crosses the rim of the disc transversally. -/
theorem transversal {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Differentiable ℝ γ) {θ a t : ℝ}
    (ha : 0 < a) (hd : deriv γ θ = a • saddleField (γ θ, t))
    (hp : γ θ 0 ^ 2 = saddleProfile (γ θ 1) t) (hr : γ θ 0 ^ 2 + γ θ 1 ^ 2 = 8 / 5) :
    deriv (fun s => γ s 0 ^ 2 + γ s 1 ^ 2) θ ≠ 0 := by
  have h1 := (profile_outside hr.ge t).2 hp
  have h0 := (profile_outside hr.ge t).1.1 hp
  rw [field_outside (by linarith)] at hd
  have hc : ∀ k, HasDerivAt (fun s => γ s k) (deriv γ θ k) θ := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt θ (hγ θ).hasDerivAt
  rw [(((hc 0).fun_pow 2).fun_add ((hc 1).fun_pow 2)).deriv, hd]
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hne : γ θ 0 * γ θ 1 ≠ 0 := fun h => by
    have : γ θ 0 ^ 2 * γ θ 1 ^ 2 = 0 := by rw [← mul_pow, h]; norm_num
    nlinarith
  intro h
  have h' : a * (15 / 4) * (γ θ 0 * γ θ 1) = 0 := by
    rw [← h]
    push_cast
    ring
  exact hne ((mul_eq_zero.1 h').resolve_left (by positivity))

/-! ### The drawings -/

/-- The first and the last level of the piece. -/
theorem level_ends (S : SquareInDisc) : S.level S.lam = S.chords ∪ S.levelSides ∧
    S.level (-S.lam) = S.chords ∪ S.uprightSides := by
  have hl := S.lam_pos
  have hsq : ∀ q, (q ∈ S.levelSides → q ∈ S.square) ∧ (q ∈ S.uprightSides → q ∈ S.square) :=
    fun q => ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.2.le, h.1⟩⟩
  have hb := fun q hq => S.abs_fanHeight_le (q := q) hq
  constructor <;> ext q <;> simp only [SquareInDisc.level, mem_union, mem_ofPred_eq]
  · refine ⟨?_, fun hq => ?_⟩
    · rintro (((hq | ⟨hq, -⟩) | ⟨hq, hle⟩) | ⟨hq, he⟩)
      exacts [.inl hq, .inr hq, .inl ((hb q ((hsq q).2 hq)).2 (le_antisymm (hb q ((hsq q).2 hq)).1
        (hle.trans (le_abs_self _)))), .inl ((hb q hq).2 (by rw [he, abs_of_pos hl]))]
    · rcases hq with hq | hq
      exacts [.inl (.inl (.inl hq)),
        .inl (.inl (.inr ⟨hq, (abs_le.1 (hb q ((hsq q).1 hq)).1).2⟩))]
  · refine ⟨?_, fun hq => ?_⟩
    · rintro (((hq | ⟨hq, hle⟩) | ⟨hq, -⟩) | ⟨hq, he⟩)
      exacts [.inl hq, .inl ((hb q ((hsq q).1 hq)).2 (le_antisymm (hb q ((hsq q).1 hq)).1
        ((le_neg.2 hle).trans (neg_le_abs _)))), .inr hq,
        .inl ((hb q hq).2 (by rw [he, abs_neg, abs_of_pos hl]))]
    · rcases hq with hq | hq
      exacts [.inl (.inl (.inl hq)), .inl (.inr ⟨hq, (abs_le.1 (hb q ((hsq q).2 hq)).1).1⟩)]

theorem mem_disc_iff {p : ℝ × ℝ} : (p ∈ roundDisc 0 square.r ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 8 / 5) ∧
    (p ∈ interior (roundDisc 0 square.r) ↔ p.1 ^ 2 + p.2 ^ 2 < 8 / 5) ∧
    (p ∈ frontier (roundDisc 0 square.r) ↔ p.1 ^ 2 + p.2 ^ 2 = 8 / 5) := by
  rw [← sq_radius]
  refine ⟨?_, ?_, ?_⟩
  · simp [mem_roundDisc_iff_discFun, discFun]
  · simp [mem_interior_iff_discFun square.r_pos.ne', discFun, sub_neg]
  · simp [mem_frontier_iff_discFun square.r_pos.ne', discFun, sub_eq_zero]

/-- The two ovals are drawn with the rim of the disc in the drawing. -/
theorem exists_isRimDrawing : ∃ D h, IsRimDrawing D saddleTop h square.r := by
  obtain ⟨P, hP⟩ : ∃ P : Diagram.PlaneDiagram 2, P.IsProjectionOf saddleTop :=
    ⟨_, Diagram.PlaneDiagram.isProjectionOf_ofLinkInjective _
      (vertProj_deriv_ne_zero_of_flat _ saddleTop_apply_two)
      (sameParam_of_vertProj_eq_of_flat _ saddleTop_apply_two)⟩
  have htr : ∀ i θ, saddleTop i θ 0 ^ 2 + saddleTop i θ 1 ^ 2 = 8 / 5 →
      deriv (fun s => saddleTop i s 0 ^ 2 + saddleTop i s 1 ^ 2) θ ≠ 0 := fun i θ h => by
    obtain ⟨a, ha, hd⟩ := exists_deriv_top i θ
    exact transversal ((saddleTop.contDiff i).differentiable (by simp)) ha hd
      ((mem_carrier_saddleTop_iff _ (by norm_num)).1 (mem_iUnion.2 ⟨i, θ, rfl⟩)).2 h
  obtain ⟨D, h, hD, hA, hdraw, hfix, himg, himgi, hfit, hquad⟩ :=
    exists_draws_fitsRim hP (c := 0) square.r_pos
      (fun i θ e => by simpa using htr i θ (by simpa [sq_radius] using e))
      fun i j s t e _ => by
        simp only [planeProj, Prod.mk.injEq] at e
        ext k
        fin_cases k
        exacts [e.1, e.2, (saddleTop_apply_two i s).trans (saddleTop_apply_two j t).symm]
  refine ⟨D, h, hdraw, hD, hA, hfit, hquad, fun p => ⟨?_, ?_⟩, hfix, fun i θ e =>
    htr i θ (mem_disc_iff.2.2.1 e)⟩
  · conv_lhs => rw [← himg]
    exact h.injective.mem_set_image
  · conv_lhs => rw [← himgi]
    exact h.injective.mem_set_image

variable {E : LinkCobordism saddleTop saddleBottom} {ρ : ℝ → ℝ} {D : GlFoam.DrawnDiagram}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- **The charts.**  For each small slope `s` homeomorphisms of the plane, the chart of the
drawing outside the disc, carry the levels of the piece onto those of the saddle. -/
theorem exists_charts (hR : IsRimDrawing D saddleTop h square.r) (hρc : Continuous ρ)
    (hρm : StrictMono ρ) (hρ₀ : ρ 0 = 0) (hρ₁ : ρ 1 = 1) (hρt : ρ (5 / 8) = 1 / 2)
    (hE : ∀ z x, (x, z) ∈ E.carrier ↔ (x, 1 - ρ z) ∈ saddleCarrier) {s : ℝ} (hs : 0 < s)
    (hs8 : s * square.lam < 1 / 8) :
    ∃ G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ), Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
      (∀ z, EqOn (G z) h (interior (roundDisc 0 square.r))ᶜ) ∧
      square.IsEndLink saddleTop saddleTop h (G 0) false ∧
      square.IsEndLink saddleTop saddleBottom h (G 1) true ∧
      ∀ z x, planeProj x ∈ roundDisc 0 square.r → ((x, z) ∈ E.carrier ↔
        x 2 = 0 ∧ ∃ q ∈ roundDisc 0 square.r, G z q = planeProj x ∧
          q ∈ square.level (max (-square.lam) (min square.lam ((5 / 8 - z) / s)))) := by
  have hl := square.lam_pos
  have hv : square.v = 6 / 5 := rfl
  -- the levels of the piece and the profiles
  set c : ℝ → ℝ := fun z => max (-square.lam) (min square.lam ((5 / 8 - z) / s)) with hcdef
  have hc0 : ∀ z, (c z ≤ 0 ↔ 1 - ρ z ≤ 1 / 2) ∧ (0 ≤ c z ↔ 1 / 2 ≤ 1 - ρ z) := fun z => by
    have e₁ : 5 / 8 ≤ z ↔ 1 - ρ z ≤ 1 / 2 := by
      rw [← hρm.le_iff_le, hρt]
      constructor <;> intro h <;> linarith
    have e₂ : z ≤ 5 / 8 ↔ 1 / 2 ≤ 1 - ρ z := by
      rw [← hρm.le_iff_le, hρt]
      constructor <;> intro h <;> linarith
    rw [← e₁, ← e₂]
    constructor
    · simp only [hcdef, max_le_iff, min_le_iff, neg_nonpos, hl.le, true_and, hl.not_ge, false_or,
        div_le_iff₀ hs, zero_mul, sub_nonpos]
    · simp only [hcdef, le_max_iff, le_min_iff, neg_nonneg, hl.not_ge, false_or, hl.le, true_and,
        le_div_iff₀ hs, zero_mul, sub_nonneg]
  have hrim : ∀ {q : ℝ}, q ^ 2 = 36 / 25 → ∀ t, saddleProfile q t = (2 / 5) ^ 2 := fun hq t => by
    rw [saddleProfile_of_le_sq (by linarith), hq]
    norm_num
  obtain ⟨H, hHc, hHfix, hHlev⟩ := square.exists_saddleMoves (c := c)
    (g := fun z => gap (1 - ρ z)) (v := fun p => saddleProfile p.2 (1 - ρ p.1)) (by fun_prop)
    (continuous_gap.comp (by fun_prop))
    (contDiff_saddleProfile.continuous.comp
      (f := fun p : ℝ × ℝ => (p.2, 1 - ρ p.1)) (by fun_prop))
    (fun z => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
    (fun z => ⟨gap_nonneg _, (gap_le _).trans_lt (by rw [hv]; norm_num)⟩)
    (fun z => gap_eq_zero_iff.trans (hc0 z).1.symm)
    (fun z => ⟨hrim (by rw [hv]; norm_num) _, hrim (by rw [hv]; norm_num) _⟩)
    (fun z q hq => by
      have hq2 : q ^ 2 < 36 / 25 := by
        rw [← sq_abs]
        rw [hv] at hq
        nlinarith [abs_nonneg q]
      show saddleProfile q _ + q ^ 2 < square.r ^ 2
      rw [sq_radius]
      rcases le_or_gt (9 / 16) (q ^ 2) with h1 | h1
      · rw [saddleProfile_of_le_sq h1]
        linarith
      · linarith [saddleProfile_le (q := q) (by linarith) (1 - ρ z)])
    (fun z q hq => ((profile_sign (hv ▸ hq) _).1).trans (and_congr_left fun _ => (hc0 z).2.symm))
    (fun z q hq => (profile_sign (hv ▸ hq) _).2)
  -- the moves keep disc and interior
  have hHfix' : ∀ z p, p ∉ interior (roundDisc 0 square.r) → H z p = p := fun z p hp =>
    hHfix z p (by rw [sq_radius]; exact not_lt.1 fun hlt => hp (mem_disc_iff.2.1.2 hlt))
  have hkeep : ∀ z p, (H z p ∈ roundDisc 0 square.r ↔ p ∈ roundDisc 0 square.r) := fun z p => by
    have hfix : ∀ q ∉ roundDisc 0 square.r, H z q = q := fun q hq =>
      hHfix' z q fun hi => hq (interior_subset hi)
    refine ⟨fun hp => by_contra fun hp' => hp' (hfix p hp' ▸ hp), fun hp => by_contra fun hp' => ?_⟩
    have e : H z p = p := (H z).injective (hfix _ hp')
    exact hp' (by rwa [e])
  -- the outer chart
  obtain ⟨g₀, hg₀, hg₀out, hg₀iso⟩ := exists_outerChart hR.fix
    (Set.ext fun p => ⟨fun ⟨q, hq, e⟩ => e ▸ (hR.keeps q).1.2 hq, fun hp =>
      ⟨h.symm p, (hR.keeps _).1.1 (by simpa using hp), h.apply_symm_apply p⟩⟩) hR.draws.1
  set G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun z => (H z).trans g₀ with hG
  have hGout : ∀ z, EqOn (G z) h (interior (roundDisc 0 square.r))ᶜ := fun z p hp => by
    show g₀ (H z p) = _
    rw [hHfix' z p hp]
    exact hg₀out hp
  have hGiso : ∀ z, ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = G z p := fun z => by
    obtain ⟨ψ, hψ⟩ := exists_planeIsotopy_of_fixed (H z) (r := square.r) fun q hq =>
      hHfix' z q fun hi => hq (interior_subset hi)
    obtain ⟨χ, hχ⟩ := hg₀iso
    refine ⟨⟨fun τ => (ψ.toFun τ).trans (χ.toFun τ),
      χ.2.1.comp (continuous_fst.prodMk ψ.2.1), fun p => ?_⟩, fun p => ?_⟩
    · show χ.toFun 0 (ψ.toFun 0 p) = p
      rw [show ψ.toFun 0 p = p from ψ.2.2 p]
      exact χ.2.2 p
    · show χ.toFun 1 (ψ.toFun 1 p) = g₀ (H z p)
      rw [hψ, hχ]
  have hin : ∀ z x, planeProj x ∈ roundDisc 0 square.r → ((x, z) ∈ E.carrier ↔
      x 2 = 0 ∧ ∃ q ∈ roundDisc 0 square.r, G z q = planeProj x ∧ q ∈ square.level (c z)) := by
    intro z x hx
    rw [hE]
    refine and_congr_right fun _ => ⟨fun e => ?_, ?_⟩
    · have hq : (H z).symm (planeProj x) ∈ roundDisc 0 square.r :=
        (hkeep z _).1 (by simpa using hx)
      refine ⟨_, hq, ?_, (hHlev z _).2 ?_⟩
      · show g₀ (H z ((H z).symm (planeProj x))) = _
        rw [Homeomorph.apply_symm_apply, hg₀ hx, id]
      · rw [Homeomorph.apply_symm_apply]
        refine ⟨abs_le_of_sq_le_sq ?_ (by rw [hv]; norm_num), e⟩
        rw [hv]
        show x 1 ^ 2 ≤ _
        by_contra hlt
        have hx' : x 0 ^ 2 + x 1 ^ 2 ≤ 8 / 5 := mem_disc_iff.1.1 hx
        have e' : x 0 ^ 2 = _ := e
        rw [saddleProfile_of_le_sq (by linarith [not_le.1 hlt])] at e'
        linarith [not_le.1 hlt]
    · rintro ⟨q, hq, hqx, hql⟩
      have e : H z q = planeProj x := by
        rw [← hqx]
        exact (hg₀ ((hkeep z q).2 hq)).symm
      have := ((hHlev z q).1 hql).2
      rwa [e] at this
  have hcend : c 0 = square.lam ∧ c 1 = -square.lam := by
    constructor
    · simp only [hcdef]
      rw [min_eq_left (by rw [le_div_iff₀ hs]; linarith), max_eq_right (by linarith)]
    · simp only [hcdef]
      refine max_eq_left ((min_le_right _ _).trans ?_)
      rw [div_le_iff₀ hs]
      linarith
  -- the two ends
  have hend : ∀ {m : ℕ} {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
      {z t : ℝ} {u : Bool}, (∀ i θ, M i θ 2 = 0) → (∀ x, x ∈ M.carrier ↔ (x, z) ∈ E.carrier) →
      (∀ i θ, ∃ a : ℝ, 0 < a ∧ deriv (M i) θ = a • saddleField (M i θ, t)) →
      square.level (c z) = square.chords ∪ (if u then square.uprightSides else square.levelSides) →
      square.IsEndLink saddleTop M h (G z) u := fun {m M z t u} hflat hcar hfield hlevel => by
    have hout : ∀ x, planeProj x ∉ interior (roundDisc 0 square.r) →
        8 / 5 ≤ x 0 ^ 2 + x 1 ^ 2 := fun x hx => not_lt.1 fun hlt => hx (mem_disc_iff.2.1.2 hlt)
    refine ⟨hGout z, hGiso z, ⟨_, Diagram.PlaneDiagram.isProjectionOf_ofLinkInjective _
      (vertProj_deriv_ne_zero_of_flat _ hflat) (sameParam_of_vertProj_eq_of_flat _ hflat)⟩,
      fun x hx => ?_, fun x hx => ?_, fun i θ j η hx he => ?_⟩
    · rw [hcar, hin z x hx, ← hlevel]
      refine and_congr_right fun _ => ⟨fun ⟨q, _, e, hq⟩ => ⟨q, hq, e⟩, fun ⟨q, hq, e⟩ =>
        ⟨q, ?_, e, hq⟩⟩
      by_contra hqd
      have hqi : q ∈ (interior (roundDisc 0 square.r))ᶜ := fun hi => hqd (interior_subset hi)
      rw [← e, hGout z hqi] at hx
      exact hqd ((hR.keeps q).1.1 hx)
    · rw [hcar, hE, mem_carrier_saddleTop_iff x (t := 1) (by norm_num)]
      exact and_congr_right fun _ => ((profile_outside (hout x hx) _).1).trans
        ((profile_outside (hout x hx) _).1).symm
    · obtain ⟨a, ha, hda⟩ := exists_deriv_top i θ
      obtain ⟨b, hb, hdb⟩ := hfield j η
      have h1 := (profile_outside (hout _ hx) 1).2
        ((mem_carrier_saddleTop_iff _ (by norm_num)).1 (mem_iUnion.2 ⟨i, θ, rfl⟩)).2
      refine ⟨b / a, div_pos hb ha, ?_⟩
      rw [hdb, hda, he, field_outside (by linarith), field_outside (by linarith), smul_smul,
        div_mul_cancel₀ _ ha.ne']
  refine ⟨G, g₀.continuous.comp hHc, hGout, ?_, ?_, hin⟩
  · refine hend (t := 1) saddleTop_apply_two (fun x => ?_) exists_deriv_top
      (by rw [hcend.1, (level_ends square).1]; rfl)
    rw [hE, hρ₀, sub_zero]
    exact mem_carrier_saddleTop_iff x (by norm_num)
  · refine hend (t := 0) saddleBottom_apply_two (fun x => ?_) exists_deriv_bottom
      (by rw [hcend.2, (level_ends square).2]; rfl)
    rw [hE, hρ₁, sub_self, mem_carrier_saddleBottom_iff]
    show _ ↔ x 2 = 0 ∧ x 0 ^ 2 = saddleProfile (x 1) 0
    rw [saddleProfile_of_le _ (by norm_num)]

theorem sign_smul {M : Type*} [AddCommGroup M] {χ : ℤ} (h : χ = -1) (x : M) :
    x = ((χ + (2 : ℕ) - (1 : ℕ)) / 2).negOnePow • x := by
  rw [h]
  exact (one_smul ℤˣ x).symm

/-- **Two ovals merge.**  The saddle run backwards, a connected surface of Euler characteristic `-1`
from two circles to one, is isotopic to a flat event.  Its map is that of the piece of foam, with
the sign `1`. -/
theorem exists_flatEvent (N : ℕ) : ∃ (X Y : DrawnLink) (S E : LinkCobordism X.link Y.link)
    (U : Set (ℝ × ℝ)) (T : LocalTerm N) (F : GradedChainMap N X.diagram Y.diagram ((N : ℤ) - 1)),
    X.numComponents = 2 ∧ Y.numComponents = 1 ∧ S.carrier = saddleCobordism.reverse.carrier ∧
      IsConnected S.surface ∧ AlgebraicTopology.eulerCharacteristic S.surface = -1 ∧
        S.IsotopicB E ∧ IsFlatMap U T F ∧
          ∀ (k : Type) [CommRing k], IsFlatEvent N k X Y E (F.homologyMap k) := by
  obtain ⟨D, h, hR⟩ := exists_isRimDrawing
  obtain ⟨E, ρ, hiso, hρc, hρm, hρ₀, hρ₁, hρt, hE'⟩ :=
    exists_retimed saddleCobordism.reverse (a := 5 / 8) (b := 1 / 2) (by norm_num) (by norm_num)
  have hE : ∀ z x, (x, z) ∈ E.carrier ↔ (x, 1 - ρ z) ∈ saddleCarrier := hE'
  obtain ⟨G₀, -, -, h₀, h₁, -⟩ := exists_charts hR hρc hρm hρ₀ hρ₁ hρt hE (s := 1 / 2)
    (by norm_num) (by norm_num [square])
  obtain ⟨b, hF⟩ := SquareInDisc.exists_fitsInside hR h₀ h₁
  obtain ⟨s, T, F, hs, hs8, hTF, hT, -⟩ := square.exists_isFlatMap_saddle (N := N)
    (SquareInDisc.agreeOutside_surgered hR hF) rfl
    (SquareInDisc.discSegments_surgered hR hF false)
    (SquareInDisc.discSegments_surgered hR hF true)
  obtain ⟨G, hGc, hGout, h₀, h₁, hin⟩ := exists_charts hR hρc hρm hρ₀ hρ₁ hρt hE hs hs8
  have hχ : AlgebraicTopology.eulerCharacteristic saddleCobordism.reverse.surface = -1 := by
    rw [LinkCobordism.reverse_surface, ← eulerCharacteristic_saddleCobordism]
    exact (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
      (timeFlip.image saddleCobordism.surface)).symm
  have himg : G 0 '' roundDisc 0 square.r = roundDisc 0 square.r := Set.ext fun p =>
    ⟨fun ⟨q, hq, e⟩ => e ▸ (h₀.keeps hR q).1.2 hq, fun hp =>
      ⟨(G 0).symm p, (h₀.keeps hR _).1.1 (by simpa using hp), (G 0).apply_symm_apply p⟩⟩
  let X : DrawnLink := ⟨_, SquareInDisc.isUncoloured_surgered hR hF false,
    SquareInDisc.crossingsApart_surgered hR hF false, 2, saddleTop, G 0,
    SquareInDisc.draws_surgered hR hF h₀⟩
  let Y : DrawnLink := ⟨_, SquareInDisc.isUncoloured_surgered hR hF true,
    SquareInDisc.crossingsApart_surgered hR hF true, 1, saddleBottom, G 1,
    SquareInDisc.draws_surgered hR hF h₁⟩
  refine ⟨X, Y, saddleCobordism.reverse, E, roundDisc 0 square.r, T, F, rfl, rfl, rfl, ?_, hχ, hiso,
    hTF, fun k _ =>
    ⟨roundDisc 0 square.r, T, _, F, 0, G, hTF, ?_,
      fun q hq => (hGout 0 hq).trans (hGout 1 hq).symm, hGc,
      fun z _ q hq => (hGout z hq).trans (hGout 0 hq).symm, eqOn_refl _ _, eqOn_refl _ _,
      fun z hz x hx => ?_, fun z hz x hx => ?_⟩⟩
  · rw [LinkCobordism.reverse_surface]
    exact isConnected_surface_saddleCobordism.image _ timeFlip.continuous.continuousOn
  · exact sign_smul ((LinkCobordism.eulerCharacteristic_congr hiso).symm.trans hχ) _
  · replace hx : planeProj x ∉ roundDisc 0 square.r := himg ▸ hx
    have hx' : 8 / 5 ≤ x 0 ^ 2 + x 1 ^ 2 := le_of_not_ge fun hle => hx (mem_disc_iff.1.2 hle)
    show _ ↔ x ∈ saddleTop.carrier
    rw [hE, mem_carrier_saddleTop_iff x (t := 1) (by norm_num)]
    exact and_congr_right fun _ => (profile_outside hx' _).1.trans (profile_outside hx' _).1.symm
  · rw [hin z x (himg ▸ hx)]
    simp only [hT _ z hz]

end FloerLinks.MorseFlat.OvalSaddle

end
