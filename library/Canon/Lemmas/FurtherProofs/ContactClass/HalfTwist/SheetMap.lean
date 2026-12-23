/-
The page before and after a half twist, in the twist box.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.OpenSheets

/-!
# The page before and after a half twist

In a twist box the page of angle zero consists, before the half twist, of two half planes, one at
each strand.  After it the page is the same with two segments of the edges glued: there is a map of
the old page onto the new one, the identity near the sides of the box, that identifies only these.

## Main definitions

* `HalfTwist.oldPage`, `HalfTwist.newPage`: the two pages in the box.
* `HalfTwist.edgePoint`: the two segments.

## Main results

* `HalfTwist.IsTwist.exists_sheetMap`: the map.
-/

open Set Function Filter Topology

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {ε θ t₁ : ℝ} {χ a : ℝ → ℝ}

/-- The page of angle `θ` in the box before the half twist. -/
def oldPage (θ ε : ℝ) : Set (ℝ × ℂ) :=
  {p | p ∈ box ε ∧ ∃ r : ℝ, 0 ≤ r ∧
    Complex.exp (p.1 * Complex.I) * (p.2 ^ 2 - 1) = r * Complex.exp (θ * Complex.I)}

/-- The page of angle `θ` in the box after the half twist. -/
def newPage (θ : ℝ) (χ a : ℝ → ℝ) (ε : ℝ) : Set (ℝ × ℂ) :=
  {p | p ∈ box ε ∧ ∃ r : ℝ, 0 ≤ r ∧ twistModel χ a p = r * Complex.exp (θ * Complex.I)}

/-- The segments of the two strands, in opposite directions. -/
def edgePoint (ε t₁ : ℝ) (b : Bool) (σ : ℝ) : ℝ × ℂ :=
  cond b (t₁ - ε / 8 * (σ * |σ|), 1) (t₁ + ε / 8 * (σ * |σ|), -1)

/-- The old page is a double cover of the half plane of the times and depths. -/
theorem exp_mul_eq_iff {t r : ℝ} {ζ : ℂ} :
    Complex.exp (t * Complex.I) * (ζ ^ 2 - 1) = r * Complex.exp (θ * Complex.I) ↔
      ζ ^ 2 = 1 + r * Complex.exp ((θ - t) * Complex.I) := by
  rw [← sub_eq_iff_eq_add', sub_mul, Complex.exp_sub, ← mul_div_assoc,
    eq_div_iff (Complex.exp_ne_zero _), mul_comm]

/-- The depth of a point of the old page. -/
theorem sq_eq_of_mem_oldPage {p : ℝ × ℂ} (hp : p ∈ oldPage θ ε) :
    p.2 ^ 2 = 1 + ‖p.2 ^ 2 - 1‖ * Complex.exp ((θ - p.1) * Complex.I) := by
  obtain ⟨-, r, hr, h⟩ := hp
  have h := exp_mul_eq_iff.1 h
  have h1 : ‖p.2 ^ 2 - 1‖ = r := by
    rw [h, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
      ← Complex.ofReal_sub, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [h1]
  exact h

/-- A number with the square of another is the other up to sign. -/
theorem div_eq_one_or {z w : ℂ} (hw : w ≠ 0) (h : z ^ 2 = w ^ 2) : z / w = 1 ∨ z / w = -1 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with rfl | rfl
  · exact Or.inl (div_self hw)
  · exact Or.inr (by rw [neg_div, div_self hw])

/-- The product with the absolute value keeps the segment. -/
theorem abs_mul_abs_le_one {σ : ℝ} (hσ : σ ∈ Icc (-1 : ℝ) 1) : abs (σ * |σ|) ≤ 1 := by
  rw [abs_mul, abs_abs]
  exact mul_le_one₀ (abs_le.2 hσ) (abs_nonneg σ) (abs_le.2 hσ)

/-- The product with the absolute value is onto the segment. -/
theorem exists_mul_abs_eq {v : ℝ} (hv : |v| ≤ 1) : ∃ σ ∈ Icc (-1 : ℝ) 1, σ * |σ| = v := by
  have h0 := Real.sqrt_nonneg |v|
  have h1 : √|v| ≤ 1 := Real.sqrt_le_one.2 hv
  have h2 := Real.mul_self_sqrt (abs_nonneg v)
  rcases le_total 0 v with h | h
  · exact ⟨√|v|, ⟨by linarith, h1⟩, by rw [abs_of_nonneg h0, h2, abs_of_nonneg h]⟩
  · exact ⟨-√|v|, ⟨by linarith, by linarith⟩, by
      rw [abs_neg, abs_of_nonneg h0, neg_mul, h2, abs_of_nonpos h, neg_neg]⟩

/-- The points of the edges. -/
theorem edgePoint_mem_oldPage (hε : 0 < ε) (ht₁ : |t₁| < ε / 2) (b : Bool) {σ : ℝ}
    (hσ : σ ∈ Icc (-1 : ℝ) 1) : edgePoint ε t₁ b σ ∈ oldPage θ ε := by
  have h2 := abs_le.1 (abs_mul_abs_le_one hσ)
  have h3 := abs_lt.1 ht₁
  cases b
  · exact ⟨⟨⟨by dsimp only [edgePoint, cond]; nlinarith,
      by dsimp only [edgePoint, cond]; nlinarith⟩,
      by simp [edgePoint]⟩, 0, le_rfl, by simp [edgePoint]⟩
  · exact ⟨⟨⟨by dsimp only [edgePoint, cond]; nlinarith,
      by dsimp only [edgePoint, cond]; nlinarith⟩,
      by simp [edgePoint]⟩, 0, le_rfl, by simp [edgePoint]⟩

/-- The distance of a point of an edge from the time `t₁`. -/
theorem abs_edgePoint_sub (hε : 0 < ε) (b : Bool) (σ : ℝ) :
    |(edgePoint ε t₁ b σ).1 - t₁| = ε / 8 * (|σ| * |σ|) := by
  have h8 : 0 < ε / 8 := by positivity
  have h1 : abs (ε / 8 * (σ * |σ|)) = ε / 8 * (|σ| * |σ|) := by
    rw [abs_mul, abs_mul, abs_abs, abs_of_pos h8]
  cases b
  · rw [← h1]
    congr 1
    show t₁ + ε / 8 * (σ * |σ|) - t₁ = _
    ring
  · rw [← h1, ← abs_neg]
    congr 1
    show -(t₁ - ε / 8 * (σ * |σ|) - t₁) = _
    ring

/-- The points of the edges lie on the strands. -/
theorem edgePoint_sq (b : Bool) (σ : ℝ) : (edgePoint ε t₁ b σ).2 ^ 2 = 1 := by
  cases b <;> simp [edgePoint]

/-- A point of a strand near the time `t₁` is on an edge. -/
theorem exists_eq_edgePoint (hε : 0 < ε) {p : ℝ × ℂ} (hp : p.2 ^ 2 = 1)
    (h : |p.1 - t₁| ≤ ε / 8) : ∃ b, ∃ σ ∈ Icc (-1 : ℝ) 1, p = edgePoint ε t₁ b σ := by
  have h8 : 0 < ε / 8 := by positivity
  have h1 : |(p.1 - t₁) / (ε / 8)| ≤ 1 := by rwa [abs_div, abs_of_pos h8, div_le_one h8]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hp.trans (one_pow 2).symm) with h2 | h2
  · obtain ⟨σ, hσ, he⟩ := exists_mul_abs_eq (v := -((p.1 - t₁) / (ε / 8))) (by rwa [abs_neg])
    refine ⟨true, σ, hσ, Prod.ext ?_ h2⟩
    show p.1 = t₁ - ε / 8 * (σ * |σ|)
    rw [he, mul_neg, mul_div_cancel₀ _ h8.ne']
    ring
  · obtain ⟨σ, hσ, he⟩ := exists_mul_abs_eq h1
    refine ⟨false, σ, hσ, Prod.ext ?_ h2⟩
    show p.1 = t₁ + ε / 8 * (σ * |σ|)
    rw [he, mul_div_cancel₀ _ h8.ne']
    ring

/-- **The page before and after a half twist.** -/
theorem IsTwist.exists_sheetMap (h : IsTwist 1 ε χ a) (hε : 0 < ε) (hθ : |θ| + ε < Real.pi) :
    ∃ (t₁ : ℝ) (R : ℝ × ℂ → ℝ × ℂ), |t₁| < ε / 2 ∧ t₁ + a t₁ = Real.pi + θ ∧
      ContinuousOn R (oldPage θ ε) ∧ R '' oldPage θ ε = newPage θ χ a ε ∧
      (∀ p ∈ oldPage θ ε, 7 * (ε / 8) ≤ |p.1| ∨ 14 ≤ ‖p.2 ^ 2 - 1‖ → R p = p) ∧
      (∀ b, ∀ σ ∈ Icc (-1 : ℝ) 1,
        R (edgePoint ε t₁ b σ) = (t₁, Complex.exp (a t₁ / 2 * Complex.I) * σ)) ∧
      (∀ p ∈ oldPage θ ε, ∀ q ∈ oldPage θ ε, R p = R q → p = q ∨
        ∃ b, ∃ σ ∈ Icc (-1 : ℝ) 1, p = edgePoint ε t₁ b σ ∧ q = edgePoint ε t₁ (!b) σ) ∧
      ∀ p ∈ oldPage θ ε, (twistModel χ a (R p) = 0 ↔
        p.2 ^ 2 = 1 ∧ ∀ b, p ∉ edgePoint ε t₁ b '' Ioo (-1) 1) := by
  have h8 : 0 < ε / 8 := by positivity
  obtain ⟨t₁, ht₁, hπ, hu⟩ := h.exists_turnTime hε hθ
  have ht₁' : |t₁| < ε / 2 := abs_lt.2 ht₁
  obtain ⟨D, hD, hDe, hfar, hnear, hnorm, hzero⟩ := h.exists_sheets θ
  obtain ⟨S, hS, hsq, hSfar, hSe⟩ := h.exists_openSheets hε hθ ht₁' hπ hu hD hfar hnear hzero
  let P : ℝ × ℂ → ℝ × ℝ := fun p => (p.1, ‖p.2 ^ 2 - 1‖)
  let R : ℝ × ℂ → ℝ × ℂ := fun p => ((openPoint ε t₁ (P p)).1, p.2 / pageRoot θ (P p) * S (P p))
  have hP0 : ∀ p, 0 ≤ (P p).2 := fun p => norm_nonneg _
  have hPm : ∀ p ∈ oldPage θ ε, P p ∈ Ioo (-ε) ε ×ˢ Ici (0 : ℝ) := fun p hp => ⟨hp.1.1, hP0 p⟩
  have hθt : ∀ {t : ℝ}, |t| < ε → |θ - t| < Real.pi := fun {t} ht => by linarith [abs_sub θ t]
  have hP1 : ∀ p ∈ oldPage θ ε, |θ - (P p).1| < Real.pi := fun p hp => hθt (abs_lt.2 hp.1.1)
  have hroot : ∀ p ∈ oldPage θ ε, pageRoot θ (P p) ≠ 0 := fun p hp =>
    pageRoot_ne_zero (hP1 p hp) (hP0 p)
  have hrsq : ∀ p ∈ oldPage θ ε, p.2 ^ 2 = pageRoot θ (P p) ^ 2 := fun p hp => by
    rw [pageRoot_sq]
    exact sq_eq_of_mem_oldPage hp
  have hsign : ∀ p ∈ oldPage θ ε, p.2 / pageRoot θ (P p) = 1 ∨ p.2 / pageRoot θ (P p) = -1 :=
    fun p hp => div_eq_one_or (hroot p hp) (hrsq p hp)
  have hRsq : ∀ p ∈ oldPage θ ε, (R p).2 ^ 2 = D (openPoint ε t₁ (P p)) := fun p hp => by
    have h1 : (p.2 / pageRoot θ (P p)) ^ 2 = 1 := by
      rw [div_pow, hrsq p hp, div_self (pow_ne_zero _ (hroot p hp))]
    show (p.2 / pageRoot θ (P p) * S (P p)) ^ 2 = _
    rw [mul_pow, h1, one_mul, hsq _ (hP0 p)]
  have hRm : ∀ p ∈ oldPage θ ε, twistModel χ a (R p) =
      (openPoint ε t₁ (P p)).2 * Complex.exp (θ * Complex.I) := fun p hp =>
    (hDe _ _ _).2 (hRsq p hp)
  have hid : ∀ p ∈ oldPage θ ε, 7 * (ε / 8) ≤ |p.1| ∨ 14 ≤ ‖p.2 ^ 2 - 1‖ → R p = p := by
    intro p hp hfar
    have h1 : openPoint ε t₁ (P p) = P p := openPoint_eq_self hε (hP0 p)
      (hfar.symm.imp (fun h => by linarith) fun h => by
        have := abs_sub_abs_le_abs_sub p.1 t₁
        linarith)
    refine Prod.ext (by show (openPoint ε t₁ (P p)).1 = _; rw [h1]) ?_
    show p.2 / pageRoot θ (P p) * S (P p) = p.2
    rw [hSfar _ (hPm p hp) hfar, div_mul_cancel₀ _ (hroot p hp)]
  have hRe : ∀ b, ∀ σ ∈ Icc (-1 : ℝ) 1,
      R (edgePoint ε t₁ b σ) = (t₁, Complex.exp (a t₁ / 2 * Complex.I) * σ) := by
    intro b σ hσ
    have h1 := abs_mul_abs_le_one hσ
    have h2 : |σ| * |σ| ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rwa [abs_mul, abs_abs] at h1⟩
    have h3 : √(|σ| * |σ|) = |σ| := Real.sqrt_mul_self (abs_nonneg σ)
    have hP : P (edgePoint ε t₁ b σ) = ((edgePoint ε t₁ b σ).1, 0) :=
      Prod.ext rfl (by simp [P, edgePoint_sq])
    have ht : |(edgePoint ε t₁ b σ).1 - t₁| ≤ ε / 8 := by
      rw [abs_edgePoint_sub hε]
      exact mul_le_of_le_one_right h8.le h2.2
    refine Prod.ext ?_ ?_
    · show (openPoint ε t₁ (P _)).1 = t₁
      rw [hP, openPoint_of_abs_le hε ht]
    · show (edgePoint ε t₁ b σ).2 / pageRoot θ (P _) * S (P _) = _
      rw [hP, pageRoot_edge, div_one]
      obtain ⟨h5, h6⟩ := hSe _ h2
      rw [h3] at h5 h6
      rcases le_total 0 σ with h7 | h7
      · rw [abs_of_nonneg h7] at h5 h6
        cases b
        · simp only [edgePoint, cond, abs_of_nonneg h7, h6]
          ring
        · simp only [edgePoint, cond, abs_of_nonneg h7, h5]
          ring
      · rw [abs_of_nonpos h7] at h5 h6
        cases b
        · simp only [edgePoint, cond, abs_of_nonpos h7]
          rw [show t₁ + ε / 8 * (σ * -σ) = t₁ - ε / 8 * (-σ * -σ) by ring, h5]
          push_cast
          ring
        · simp only [edgePoint, cond, abs_of_nonpos h7]
          rw [show t₁ - ε / 8 * (σ * -σ) = t₁ + ε / 8 * (-σ * -σ) by ring, h6]
          push_cast
          ring
  have hRf : ∀ p ∈ oldPage θ ε, (R p).1 ∈ Ioo (-ε) ε := fun p hp =>
    abs_lt.1 ((abs_fst_openPoint_lt hε ht₁' (hP0 p)).2 (abs_lt.2 hp.1.1))
  refine ⟨t₁, R, ht₁', hπ, ?_, Subset.antisymm ?_ fun q hq => ?_, hid, hRe, ?_, ?_⟩
  · have hP : Continuous P := by fun_prop
    have h1 : ContinuousOn (fun p => pageRoot θ (P p)) (oldPage θ ε) :=
      continuousOn_pageRoot.comp hP.continuousOn fun p hp => ⟨hP1 p hp, hP0 p⟩
    have h2 : ContinuousOn (fun p => S (P p)) (oldPage θ ε) := hS.comp hP.continuousOn hPm
    exact ((continuous_openPoint ε t₁).comp hP).fst.continuousOn.prodMk
      ((continuous_snd.continuousOn.div h1 hroot).mul h2)
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨hRf p hp, mem_ball_zero_iff.2 ?_⟩, (openPoint ε t₁ (P p)).2, snd_slit_nonneg _,
      hRm p hp⟩
    rcases lt_or_ge (openPoint ε t₁ (P p)).2 14 with h1 | h1
    · have h2 := hnorm (openPoint ε t₁ (P p)).1 _
        (by rwa [abs_of_nonneg (show 0 ≤ (openPoint ε t₁ (P p)).2 from snd_slit_nonneg _)])
      rw [Prod.mk.eta, ← hRsq p hp, norm_pow] at h2
      nlinarith [norm_nonneg (R p).2]
    · rw [eq_of_openPoint hε (hP0 p) (Or.inl (by linarith))] at h1
      rw [hid p hp (Or.inr h1)]
      exact mem_ball_zero_iff.1 hp.1.2
  · obtain ⟨hqb, r, hr, hqr⟩ := hq
    have hq2 : q.2 ^ 2 = D (q.1, r) := (hDe _ _ _).1 hqr
    obtain ⟨p', hp', hpq⟩ := exists_openPoint_eq (t₁ := t₁) hε (p' := (q.1, r)) hr
    have hp1 : p'.1 ∈ Ioo (-ε) ε := abs_lt.1 ((abs_fst_openPoint_lt hε ht₁' hp').1 (by
      rw [hpq]; exact abs_lt.2 hqb.1))
    have hr0 : pageRoot θ p' ≠ 0 := pageRoot_ne_zero (hθt (abs_lt.2 hp1)) hp'
    have hS2 : q.2 ^ 2 = S p' ^ 2 := by rw [hq2, hsq _ hp', hpq]
    obtain ⟨e, he, hqe⟩ : ∃ e : ℂ, e ^ 2 = 1 ∧ q.2 = e * S p' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hS2 with h1 | h1
      · exact ⟨1, by norm_num, by rw [h1, one_mul]⟩
      · exact ⟨-1, by norm_num, by rw [h1, neg_one_mul]⟩
    have he1 : ‖e‖ = 1 := by
      have := congrArg norm he
      rwa [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero] at this
    have h1 : (e * pageRoot θ p') ^ 2 = 1 + p'.2 * Complex.exp ((θ - p'.1) * Complex.I) := by
      rw [mul_pow, he, one_mul, pageRoot_sq]
    have hnr : ‖(p'.2 : ℂ) * Complex.exp ((θ - p'.1) * Complex.I)‖ = p'.2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp', ← Complex.ofReal_sub,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hPp : P (p'.1, e * pageRoot θ p') = p' := by
      refine Prod.ext rfl ?_
      show ‖(e * pageRoot θ p') ^ 2 - 1‖ = p'.2
      rw [h1, add_sub_cancel_left, hnr]
    have hp : (p'.1, e * pageRoot θ p') ∈ oldPage θ ε := by
      refine ⟨⟨hp1, mem_ball_zero_iff.2 ?_⟩, p'.2, hp', exp_mul_eq_iff.2 h1⟩
      rcases lt_or_ge p'.2 14 with h2 | h2
      · have h3 : ‖e * pageRoot θ p'‖ ^ 2 ≤ 1 + p'.2 := by
          rw [← norm_pow, h1]
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, hnr]
        nlinarith [norm_nonneg (e * pageRoot θ p')]
      · have h3 := hSfar p' ⟨hp1, hp'⟩ (Or.inr h2)
        show ‖e * pageRoot θ p'‖ < 4
        rw [← h3, ← hqe]
        exact mem_ball_zero_iff.1 hqb.2
    refine ⟨_, hp, Prod.ext ?_ ?_⟩
    · show (openPoint ε t₁ (P _)).1 = q.1
      rw [hPp, hpq]
    · show e * pageRoot θ p' / pageRoot θ (P _) * S (P _) = q.2
      rw [hPp, mul_div_cancel_right₀ _ hr0, hqe]
  · intro p hp q hq hpq
    have h1 : openPoint ε t₁ (P p) = openPoint ε t₁ (P q) := by
      refine Prod.ext (show (R p).1 = (R q).1 by rw [hpq]) ?_
      have h1 := hRm p hp
      rw [hpq, hRm q hq] at h1
      exact_mod_cast (mul_right_cancel₀ (Complex.exp_ne_zero _) h1).symm
    -- different points of one value lie on the edges
    have key : p = q ∨ ((P p).2 = 0 ∧ |p.1 - t₁| ≤ ε / 8) ∧ (P q).2 = 0 ∧ |q.1 - t₁| ≤ ε / 8 := by
      rcases eq_or_of_openPoint_eq hε (hP0 p) (hP0 q) h1 with h2 | ⟨h2, h3, h4, h5⟩
      · have h3 : p.2 ^ 2 = q.2 ^ 2 := by rw [hrsq p hp, hrsq q hq, h2]
        have h4 : p.1 = q.1 := (Prod.ext_iff.1 h2).1
        refine (sq_eq_sq_iff_eq_or_eq_neg.1 h3).imp (Prod.ext h4) fun h5 => ?_
        have h6 : S (P q) = 0 := by
          have h7 : p.2 / pageRoot θ (P p) * S (P p) = q.2 / pageRoot θ (P q) * S (P q) :=
            congrArg Prod.snd hpq
          rw [h2, h5, neg_div, neg_mul, neg_eq_self, mul_eq_zero] at h7
          refine h7.resolve_left fun h0 => ?_
          rcases hsign q hq with h9 | h9 <;> rw [h9] at h0 <;> norm_num at h0
        have h7 : D (openPoint ε t₁ (P q)) = 0 := by rw [← hsq _ (hP0 q), h6, zero_pow two_ne_zero]
        have hz := hzero (openPoint ε t₁ (P q)).1 (openPoint ε t₁ (P q)).2 h7
        have h9 : (openPoint ε t₁ (P q)).2 = 1 := by
          have := congrArg norm hz
          rwa [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
            Real.norm_of_nonneg (show 0 ≤ (openPoint ε t₁ (P q)).2 from snd_slit_nonneg _),
            ← Complex.ofReal_sub, Complex.norm_exp_ofReal_mul_I, mul_one] at this
        rw [h9, Complex.ofReal_one, one_mul] at hz
        have h10 := hu _ (hRf q hq) hz
        have h11 : openPoint ε t₁ (t₁, 0) = openPoint ε t₁ (P q) := by
          rw [openPoint_of_abs_le hε (by rw [sub_self, abs_zero]; exact h8.le)]
          exact Prod.ext h10.symm (by simp [h9])
        have h12 : (P q).2 = 0 ∧ q.1 = t₁ := by
          rcases eq_or_of_openPoint_eq hε le_rfl (hP0 q) h11 with h12 | ⟨-, h12, h13, -⟩
          · exact ⟨(congrArg Prod.snd h12).symm, (congrArg Prod.fst h12).symm⟩
          · refine ⟨h12, ?_⟩
            dsimp only [P] at h13
            linarith
        rw [h2, h4, h12.2, sub_self, abs_zero]
        exact ⟨⟨h12.1, h8.le⟩, h12.1, h8.le⟩
      · refine Or.inr ⟨⟨h2, h5⟩, h3, ?_⟩
        rw [show q.1 - t₁ = -(p.1 - t₁) from h4, abs_neg]
        exact h5
    rcases key with h2 | ⟨⟨h2, h3⟩, h4, h5⟩
    · exact Or.inl h2
    obtain ⟨b, σ, hσ, rfl⟩ := exists_eq_edgePoint hε (sub_eq_zero.1 (norm_eq_zero.1 h2)) h3
    obtain ⟨b', σ', hσ', rfl⟩ := exists_eq_edgePoint hε (sub_eq_zero.1 (norm_eq_zero.1 h4)) h5
    rw [hRe b σ hσ, hRe b' σ' hσ'] at hpq
    have h6 : σ = σ' := by
      have := mul_left_cancel₀ (Complex.exp_ne_zero _) (Prod.ext_iff.1 hpq).2
      exact_mod_cast this
    subst h6
    rcases Bool.eq_or_eq_not b' b with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨b, σ, hσ, rfl, rfl⟩
  · intro p hp
    have h1 : twistModel χ a (R p) = 0 ↔ (openPoint ε t₁ (P p)).2 = 0 := by
      rw [hRm p hp, mul_eq_zero_iff_right (Complex.exp_ne_zero _), Complex.ofReal_eq_zero]
    have h2 : (P p).2 = 0 ↔ p.2 ^ 2 = 1 := norm_eq_zero.trans sub_eq_zero
    rw [h1, snd_openPoint_eq_zero_iff hε (hP0 p), h2]
    refine and_congr_right fun h3 => ⟨?_, fun h4 => ?_⟩
    · rintro h4 b ⟨σ, hσ, rfl⟩
      refine absurd h4 (not_le.2 ?_)
      show |(edgePoint ε t₁ b σ).1 - t₁| < _
      rw [abs_edgePoint_sub hε]
      have h5 := abs_lt.2 hσ
      exact mul_lt_of_lt_one_right h8 (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg σ) h5 h5.le)
    · by_contra! h5
      obtain ⟨b, σ, hσ, rfl⟩ := exists_eq_edgePoint hε h3 h5.le
      refine h4 b ⟨σ, abs_lt.1 (lt_of_not_ge fun h6 => ?_), rfl⟩
      refine absurd h5 (not_lt.2 ?_)
      show _ ≤ |(edgePoint ε t₁ b σ).1 - t₁|
      rw [abs_edgePoint_sub hε]
      exact le_mul_of_one_le_right h8.le (one_le_mul_of_one_le_of_one_le h6 h6)

end FurtherProofs.ContactClass.HalfTwist
