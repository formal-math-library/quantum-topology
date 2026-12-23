/-
The signed crossings of two pieces of curves in the slit plane.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.RayCrossings
import Canon.Lemmas.GoldmanTuraev.Geometry.UpwardAngle
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Crossings of two pieces

Two pieces of curves between rays cross algebraically as their ends are linked, the ends on one
side of a ray being ordered by their heights.  A common end is resolved by the direction of a map
that is a positive multiple of the difference of the curves.

## Main results

* `GoldmanTuraev.endsAngle_sub`: the half turn at two ends.
* `GoldmanTuraev.two_mul_sum_sign_eq_endLinking`: the crossings of two pieces.
-/

open Set Filter Topology
open scoped Real
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev

open Gap

variable {n : ℕ} {R : Rays n}

theorem endSign_swap (p q : ℤ × ℝ) : endSign q p = -endSign p q := by
  by_cases h : p.1 = q.1
  · have := endCorrection_swap p q
    simpa [endCorrection, h] using this
  · rw [endSign, endSign, if_neg h, if_neg (Ne.symm h), ← neg_sub p.1 q.1, Left.sign_neg]
    cases SignType.sign (p.1 - q.1) <;> simp

/-- The side of a crossing at which the piece before it stops. -/
theorem entry_eq_exit (l : Letter n) : Gap.entry l = Gap.exit (l.1, !l.2) := by
  obtain ⟨k, b⟩ := l
  cases b <;> simp [Gap.entry, Gap.exit]

/-- The half turn at two ends is their order. -/
theorem endsAngle_sub (ka kb : Fin n) (ra rb : Bool) {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a 0 = R.foot ka 0) (hb : b 0 = R.foot kb 0) (hne : a ≠ b) :
    endsAngle ra rb (a - b) =
      π * endSign (Gap.exit (ka, ra), a 1) (Gap.exit (kb, rb), b 1) := by
  rcases eq_or_ne ka kb with rfl | hk
  · have h0 : (a - b) 0 = 0 := by simp [ha, hb]
    have h1 : (a - b) 1 ≠ 0 := fun h => hne (by
      ext i
      fin_cases i
      exacts [ha.trans hb.symm, sub_eq_zero.1 h])
    rw [endsAngle_of_eq ra rb h0 h1]
    have he : ¬Odd (2 * (ka : ℤ)) := Int.not_odd_iff_even.2 (even_two_mul _)
    have ho : Odd (2 * (ka : ℤ) + 1) := odd_two_mul_add_one _
    congr 1
    rcases h1.lt_or_gt with h | h
    · rw [if_neg h.not_gt]
      simp only [PiLp.sub_apply] at h
      cases ra <;> cases rb <;> simp [endSign, Gap.exit, sign_neg h, he, ho]
    · rw [if_pos h]
      simp only [PiLp.sub_apply] at h
      cases ra <;> cases rb <;> simp [endSign, Gap.exit, sign_pos h, he, ho]
  · rcases hk.lt_or_gt with h | h
    · have hlt : (a - b) 0 < 0 := by simpa [ha, hb] using R.strictMono h
      rw [endsAngle_of_ne ra rb hlt.ne, sign_neg hlt]
      have h' : (ka : ℕ) < kb := h
      have hs : Gap.exit (ka, ra) < Gap.exit (kb, rb) := by
        cases ra <;> cases rb <;> simp [Gap.exit] <;> omega
      simp [endSign, hs.ne, sign_neg (sub_neg.2 hs)]
    · have hlt : 0 < (a - b) 0 := by simpa [ha, hb] using R.strictMono h
      rw [endsAngle_of_ne ra rb hlt.ne', sign_pos hlt]
      have h' : (kb : ℕ) < ka := h
      have hs : Gap.exit (kb, rb) < Gap.exit (ka, ra) := by
        cases ra <;> cases rb <;> simp [Gap.exit] <;> omega
      simp [endSign, hs.ne', sign_pos (sub_pos.2 hs)]

/-- After a crossing a curve is on the side at which it goes on. -/
theorem eventually_onSide_right {f : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} {l : Letter n}
    (h : R.CrossesAt f t l) : ∀ᶠ s in 𝓝[>] t, OnSide l.2 (f s 0 - R.foot l.1 0) := by
  filter_upwards [h.2.2.filter_mono (nhdsWithin_mono _ fun x (hx : t < x) => hx.ne'),
    self_mem_nhdsWithin] with s hs (hst : t < s)
  obtain ⟨k, b⟩ := l
  cases b <;> simp only [OnSide, Bool.false_eq_true, if_false, if_true] at hs ⊢ <;> nlinarith

/-- Before a crossing a curve is on the side at which it comes. -/
theorem eventually_onSide_left {f : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} {l : Letter n}
    (h : R.CrossesAt f t l) : ∀ᶠ s in 𝓝[<] t, OnSide (!l.2) (f s 0 - R.foot l.1 0) := by
  filter_upwards [h.2.2.filter_mono (nhdsWithin_mono _ fun x (hx : x < t) => hx.ne),
    self_mem_nhdsWithin] with s hs (hst : s < t)
  obtain ⟨k, b⟩ := l
  cases b <;> simp only [OnSide, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false,
    if_true] at hs ⊢ <;> nlinarith

/-- A point off the rays does not lie straight above a point of a ray. -/
theorem not_isUp_sub {a b : EuclideanSpace ℝ (Fin 2)} {k : Fin n} (ha : a ∈ R.slit)
    (hb : b 0 = R.foot k 0) (hb' : R.foot k 1 < b 1) : ¬IsUp (a - b) := fun h => by
  have h0 := ha k ((sub_eq_zero.1 h.1).trans hb)
  have h1 := h.2
  simp at h1
  linarith

theorem isUp_smul_iff {c : ℝ} (hc : 0 < c) (w : EuclideanSpace ℝ (Fin 2)) :
    IsUp (c • w) ↔ IsUp w := by
  simp [IsUp, hc.ne', mul_pos_iff_of_pos_left hc]

theorem onSide_smul_iff {c : ℝ} (hc : 0 < c) (b : Bool) (x : ℝ) :
    OnSide b (c * x) ↔ OnSide b x := by
  cases b <;> simp [OnSide, mul_nonneg_iff_of_pos_left hc, mul_nonpos_iff, hc.le, hc.not_ge]

/-- A continuous multiple of a map at a zero of the map has the multiple of its derivative. -/
theorem hasFDerivAt_smul_of_eq_zero {c : ℝ × ℝ → ℝ} {D : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {D' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)} {z : ℝ × ℝ} (hc : ContinuousAt c z)
    (hD : HasFDerivAt D D' z) (h0 : D z = 0) :
    HasFDerivAt (fun w => c w • D w) (c z • D') z := by
  have hO : D =O[𝓝 z] fun w => w - z := by simpa [h0] using hD.isBigO_sub
  have h1 : (fun w => c w - c z) =o[𝓝 z] fun _ => (1 : ℝ) :=
    (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using hc.tendsto.sub_const (c z))
  refine .of_isLittleO (((hD.isLittleO.const_smul_left (c z)).add
    ((h1.smul_isBigO hO).congr_right fun w => one_smul ℝ _)).congr_left fun w => ?_)
  simp [h0, smul_sub, sub_smul]

/-- The derivative of the difference of two curves. -/
theorem hasFDerivAt_pos_sub (X Y : RayCurve R) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ => Y.pos w.2 - X.pos w.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (Y.vel z.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) -
        (ContinuousLinearMap.toSpanSingleton ℝ (X.vel z.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      z :=
  ((Y.hasDerivAt z.2).hasFDerivAt.comp z hasFDerivAt_snd).sub
    ((X.hasDerivAt z.1).hasFDerivAt.comp z hasFDerivAt_fst)

/-- The sign of the determinant of the derivative of a multiple of the difference. -/
theorem sign_planeDet_smul_sub (X Y : RayCurve R) (z : ℝ × ℝ) {c : ℝ} (hc : c ≠ 0) :
    let L := c • ((ContinuousLinearMap.toSpanSingleton ℝ (Y.vel z.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ) - (ContinuousLinearMap.toSpanSingleton ℝ (X.vel z.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ))
    SignType.sign (planeDet (L (1, 0)) (L (0, 1))) =
      -SignType.sign (planeDet (X.vel z.1) (Y.vel z.2)) := by
  intro L
  have e : planeDet (L (1, 0)) (L (0, 1)) = -(c * c) * planeDet (X.vel z.1) (Y.vel z.2) := by
    simp [L, planeDet]
    ring
  rw [e, sign_mul, Left.sign_neg, sign_pos (mul_self_pos.2 hc), neg_one_mul]

variable {X Y : RayCurve R} {p₀ p₁ q₀ q₁ : ℝ} {l₀ l₁ m₀ m₁ : Letter n}

/-- **Crossings of two pieces.**  Let `G` be near each point of the rectangle of parameters, a
common end of the pieces excepted, a positive multiple of the difference of the curves, and let it
point at a common end as the sides are ordered.  Then the signed crossings of the pieces are half
the linking of their ends. -/
theorem two_mul_sum_sign_eq_endLinking (hp : p₀ < p₁) (hq : q₀ < q₁)
    (hX₀ : R.CrossesAt X.pos p₀ l₀) (hX₁ : R.CrossesAt X.pos p₁ l₁)
    (hY₀ : R.CrossesAt Y.pos q₀ m₀) (hY₁ : R.CrossesAt Y.pos q₁ m₁)
    (hXgap : ∀ s ∈ Ioo p₀ p₁, X.pos s ∈ R.slit) (hYgap : ∀ t ∈ Ioo q₀ q₁, Y.pos t ∈ R.slit)
    {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hG : Continuous G) {c : ℝ × ℝ → ℝ}
    (hc : ∀ v ∈ Icc p₀ p₁ ×ˢ Icc q₀ q₁, (X.pos v.1 = Y.pos v.2 → X.pos v.1 ∈ R.slit) →
      0 < c v ∧ ContinuousAt c v ∧ ∀ᶠ w in 𝓝 v, G w = c w • (Y.pos w.2 - X.pos w.1))
    (hcorner : ∀ a ∈ [(p₀, Gap.exit l₀), (p₁, Gap.entry l₁)],
      ∀ b ∈ [(q₀, Gap.exit m₀), (q₁, Gap.entry m₁)], X.pos a.1 = Y.pos b.1 →
        0 < ((a.2 - b.2 : ℤ) : ℝ) * -(G (a.1, b.1) 0))
    (Z : Finset (ℝ × ℝ))
    (hZ : ∀ v, v ∈ Z ↔ v ∈ Ioo p₀ p₁ ×ˢ Ioo q₀ q₁ ∧ X.pos v.1 = Y.pos v.2)
    (hdet : ∀ v ∈ Z, planeDet (X.vel v.1) (Y.vel v.2) ≠ 0) :
    2 * ∑ z ∈ Z, (SignType.sign (planeDet (X.vel z.1) (Y.vel z.2)) : ℤ) =
      endLinking (Gap.exit l₀, X.pos p₀ 1) (Gap.entry l₁, X.pos p₁ 1)
        (Gap.exit m₀, Y.pos q₀ 1) (Gap.entry m₁, Y.pos q₁ 1) := by
  have mp := left_mem_Icc.2 hp.le
  have mp' := right_mem_Icc.2 hp.le
  have mq := left_mem_Icc.2 hq.le
  have mq' := right_mem_Icc.2 hq.le
  -- off the ends the map is a multiple of the difference
  have hval : ∀ v ∈ Icc p₀ p₁ ×ˢ Icc q₀ q₁, (X.pos v.1 = Y.pos v.2 → X.pos v.1 ∈ R.slit) →
      0 < c v ∧ G v = c v • (Y.pos v.2 - X.pos v.1) := fun v hv h =>
    ⟨(hc v hv h).1, (hc v hv h).2.2.self_of_nhds⟩
  have hray : ∀ (Z : RayCurve R) (t : ℝ) (l : Letter n), R.CrossesAt Z.pos t l →
      Z.pos t ∉ R.slit := fun Z t l h hs => (hs l.1 h.1).not_gt h.2.1
  -- the angle at a corner
  have key : ∀ (p q : ℝ) (ka kb : Fin n) (ra rb : Bool), p ∈ Icc p₀ p₁ → q ∈ Icc q₀ q₁ →
      X.pos p 0 = R.foot ka 0 → Y.pos q 0 = R.foot kb 0 → (p, Gap.exit (ka, ra)) ∈
        [(p₀, Gap.exit l₀), (p₁, Gap.entry l₁)] → (q, Gap.exit (kb, rb)) ∈
        [(q₀, Gap.exit m₀), (q₁, Gap.entry m₁)] →
      endsAngle ra rb (-G (p, q)) =
        π * endSign (Gap.exit (ka, ra), X.pos p 1) (Gap.exit (kb, rb), Y.pos q 1) := by
    intro p q ka kb ra rb hp' hq' ha hb hma hmb
    by_cases he : X.pos p = Y.pos q
    · have h := hcorner _ hma _ hmb he
      simp only at h
      have hs : Gap.exit (ka, ra) ≠ Gap.exit (kb, rb) := fun e => by simp [e] at h
      have hne : (-G (p, q)) 0 ≠ 0 := fun e => by
        rw [PiLp.neg_apply] at e
        simp [e] at h
      rw [endsAngle_of_ne ra rb hne, endSign, if_neg hs]
      congr 2
      rw [PiLp.neg_apply]
      rcases hs.lt_or_gt with h' | h'
      · have h'' : ((Gap.exit (ka, ra) - Gap.exit (kb, rb) : ℤ) : ℝ) < 0 := by
          exact_mod_cast sub_neg.2 h'
        rw [sign_neg (sub_neg.2 h'), sign_neg (by nlinarith : -(G (p, q) 0) < 0)]
      · have h'' : (0 : ℝ) < ((Gap.exit (ka, ra) - Gap.exit (kb, rb) : ℤ) : ℝ) := by
          exact_mod_cast sub_pos.2 h'
        rw [sign_pos (sub_pos.2 h'), sign_pos (by nlinarith : 0 < -(G (p, q) 0))]
    · obtain ⟨hc0, e⟩ := hval (p, q) ⟨hp', hq'⟩ fun h => absurd h he
      rw [e, ← smul_neg, neg_sub, endsAngle_smul _ _ hc0, endsAngle_sub ka kb ra rb ha hb he]
  have e₀₀ := key p₀ q₀ l₀.1 m₀.1 l₀.2 m₀.2 mp mq hX₀.1 hY₀.1 (by simp) (by simp)
  have e₁₀ := key p₁ q₀ l₁.1 m₀.1 (!l₁.2) m₀.2 mp' mq hX₁.1 hY₀.1 (by simp [entry_eq_exit])
    (by simp)
  have e₀₁ := key p₀ q₁ l₀.1 m₁.1 l₀.2 (!m₁.2) mp mq' hX₀.1 hY₁.1 (by simp)
    (by simp [entry_eq_exit])
  have e₁₁ := key p₁ q₁ l₁.1 m₁.1 (!l₁.2) (!m₁.2) mp' mq' hX₁.1 hY₁.1
    (by simp [entry_eq_exit]) (by simp [entry_eq_exit])
  simp only [← entry_eq_exit] at e₁₀ e₀₁ e₁₁
  -- the zeros
  let G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun z =>
    c z • ((ContinuousLinearMap.toSpanSingleton ℝ (Y.vel z.2)).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ) - (ContinuousLinearMap.toSpanSingleton ℝ (X.vel z.1)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hZmem : ∀ z ∈ Z, z ∈ Icc p₀ p₁ ×ˢ Icc q₀ q₁ ∧ (X.pos z.1 = Y.pos z.2 → X.pos z.1 ∈ R.slit) :=
    fun z hz => ⟨prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self ((hZ z).1 hz).1,
      fun _ => hXgap _ ((hZ z).1 hz).1.1⟩
  have hzero : ∀ v ∈ Icc p₀ p₁ ×ˢ Icc q₀ q₁, G v = 0 ↔ v ∈ Z := by
    intro v hv
    constructor
    · intro h
      by_cases hgood : X.pos v.1 = Y.pos v.2 → X.pos v.1 ∈ R.slit
      · obtain ⟨hc0, e⟩ := hval v hv hgood
        rw [e, smul_eq_zero, or_iff_right hc0.ne', sub_eq_zero] at h
        have hs := hgood h.symm
        refine (hZ v).2 ⟨⟨⟨hv.1.1.lt_of_ne fun e' => hray X p₀ _ hX₀ (e' ▸ hs),
          hv.1.2.lt_of_ne fun e' => hray X p₁ _ hX₁ (e' ▸ hs)⟩,
          ⟨hv.2.1.lt_of_ne fun e' => hray Y q₀ _ hY₀ (e' ▸ h.symm ▸ hs),
          hv.2.2.lt_of_ne fun e' => hray Y q₁ _ hY₁ (e' ▸ h.symm ▸ hs)⟩⟩, h.symm⟩
      · exfalso
        push Not at hgood
        obtain ⟨heq, hs⟩ := hgood
        have h1 : v.1 = p₀ ∨ v.1 = p₁ := by
          by_contra hn
          push Not at hn
          exact hs (hXgap _ ⟨hv.1.1.lt_of_ne' hn.1, hv.1.2.lt_of_ne hn.2⟩)
        have h2 : v.2 = q₀ ∨ v.2 = q₁ := by
          by_contra hn
          push Not at hn
          exact hs (heq ▸ hYgap _ ⟨hv.2.1.lt_of_ne' hn.1, hv.2.2.lt_of_ne hn.2⟩)
        obtain ⟨x, y⟩ := v
        simp only at h h1 h2 heq
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · simpa [h] using hcorner _ List.mem_cons_self _ List.mem_cons_self heq
        · simpa [h] using hcorner _ List.mem_cons_self _
            (List.mem_cons_of_mem _ List.mem_cons_self) heq
        · simpa [h] using hcorner _ (List.mem_cons_of_mem _ List.mem_cons_self) _
            List.mem_cons_self heq
        · simpa [h] using hcorner _ (List.mem_cons_of_mem _ List.mem_cons_self) _
            (List.mem_cons_of_mem _ List.mem_cons_self) heq
    · intro hz
      obtain ⟨hm, hg⟩ := hZmem v hz
      rw [(hval v hm hg).2, ((hZ v).1 hz).2, sub_self, smul_zero]
  -- where the map does not point straight up
  have hup : ∀ v ∈ Icc p₀ p₁ ×ˢ Icc q₀ q₁, X.pos v.1 ≠ Y.pos v.2 →
      (IsUp (-G v) ↔ IsUp (X.pos v.1 - Y.pos v.2)) ∧ (IsUp (G v) ↔ IsUp (Y.pos v.2 - X.pos v.1)) :=
    fun v hv h => by
      obtain ⟨hc0, e⟩ := hval v hv fun h' => absurd h' h
      rw [e, ← smul_neg, neg_sub, isUp_smul_iff hc0, isUp_smul_iff hc0]
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hnear : ∀ v ∈ Icc p₀ p₁ ×ˢ Icc q₀ q₁, X.pos v.1 ≠ Y.pos v.2 →
      ∀ᶠ w in 𝓝 v, 0 < c w ∧ G w = c w • (Y.pos w.2 - X.pos w.1) := fun v hv h => by
    obtain ⟨h1, h2, h3⟩ := hc v hv fun h' => absurd h' h
    exact (h2.eventually_const_lt h1).and h3
  have hcor : ∀ a ∈ [(p₀, Gap.exit l₀), (p₁, Gap.entry l₁)],
      ∀ b ∈ [(q₀, Gap.exit m₀), (q₁, Gap.entry m₁)],
      IsUp (-G (a.1, b.1)) ∨ IsUp (G (a.1, b.1)) → X.pos a.1 ≠ Y.pos b.1 := by
    intro a ha b hb h he
    have h' := hcorner a ha b hb he
    rcases h with h | h
    · have := h.1
      rw [PiLp.neg_apply] at this
      simp [this] at h'
    · simp [h.1] at h'
  have main := sum_sign_eq_endsAngle hp hq hG.continuousOn Z (G' := G')
    (fun z hz => ((hZ z).1 hz).1) hzero (fun z hz => ?_) (fun z hz => ?_) l₀.2 (!l₁.2) m₀.2 (!m₁.2)
    ?_ ?_
  · rw [e₁₀, e₀₀, e₁₁, e₀₁, Finset.sum_congr rfl fun z hz => by
      rw [sign_planeDet_smul_sub X Y z (hval z (hZmem z hz).1 (hZmem z hz).2).1.ne',
        SignType.coe_neg], Finset.sum_neg_distrib] at main
    simp only [endLinking, endSign_swap (Gap.exit l₀, _), endSign_swap (Gap.entry l₁, _)]
    refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.pi_ne_zero ?_)
    push_cast at main ⊢
    linear_combination -main
  · exact (hasFDerivAt_smul_of_eq_zero (hc z (hZmem z hz).1 (hZmem z hz).2).2.1
      (hasFDerivAt_pos_sub X Y z) (sub_eq_zero.2 ((hZ z).1 hz).2.symm)).congr_of_eventuallyEq
      (hc z (hZmem z hz).1 (hZmem z hz).2).2.2
  · have h := sign_planeDet_smul_sub X Y z (hval z (hZmem z hz).1 (hZmem z hz).2).1.ne'
    intro h0
    dsimp only at h
    rw [h0, sign_zero] at h
    refine hdet z hz (sign_eq_zero_iff.1 ?_)
    revert h
    generalize SignType.sign (planeDet (X.vel z.1) (Y.vel z.2)) = a
    revert a
    decide
  · intro t ht
    obtain ⟨m, side, hm, htI, hmem⟩ : ∃ (m : Letter n) (side : ℤ), R.CrossesAt Y.pos t m ∧
        t ∈ Icc q₀ q₁ ∧ (t, side) ∈ [(q₀, Gap.exit m₀), (q₁, Gap.entry m₁)] := by
      rcases ht with rfl | rfl
      exacts [⟨m₀, _, hY₀, mq, List.mem_cons_self⟩,
        ⟨m₁, _, hY₁, mq', List.mem_cons_of_mem _ List.mem_cons_self⟩]
    have hlim : ∀ (p : ℝ) (l : Letter n) (ra : Bool) (F : Filter ℝ), p ∈ Icc p₀ p₁ → F ≤ 𝓝 p →
        (∀ᶠ s in F, OnSide ra (X.pos s 0 - R.foot l.1 0)) → X.pos p 0 = R.foot l.1 0 →
        X.pos p ≠ Y.pos t → IsUp (-G (p, t)) → ∀ᶠ s in F, OnSide ra (-G (s, t) 0) := by
      intro p l ra F hp' hF hside hl hne hu
      have h0 := ((hup (p, t) ⟨hp', htI⟩ hne).1.1 hu).1
      simp only [PiLp.sub_apply, hl] at h0
      have hpt : Tendsto (fun s => (s, t)) F (𝓝 (p, t)) :=
        ((continuous_id.prodMk continuous_const).tendsto p).mono_left hF
      filter_upwards [hside, hpt.eventually (hnear (p, t) ⟨hp', htI⟩ hne)] with s hs ⟨hc0, e⟩
      rw [e]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ← mul_neg, neg_sub,
        onSide_smul_iff hc0]
      rwa [← sub_eq_zero.1 h0]
    refine ⟨fun s hs => ?_, fun h => ?_, fun h => ?_⟩
    · have hne : X.pos s ≠ Y.pos t := fun e => hray Y t m hm (e ▸ hXgap s hs)
      exact fun h => not_isUp_sub (hXgap s hs) hm.1 hm.2.1
        ((hup (s, t) ⟨Ioo_subset_Icc_self hs, htI⟩ hne).1.1 h)
    · exact hlim p₀ l₀ _ _ mp nhdsWithin_le_nhds (eventually_onSide_right hX₀) hX₀.1
        (hcor _ List.mem_cons_self _ hmem (Or.inl h)) h
    · exact hlim p₁ l₁ _ _ mp' nhdsWithin_le_nhds (eventually_onSide_left hX₁) hX₁.1
        (hcor _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hmem (Or.inl h)) h
  · intro s hs
    obtain ⟨l, side, hl, hsI, hmem⟩ : ∃ (l : Letter n) (side : ℤ), R.CrossesAt X.pos s l ∧
        s ∈ Icc p₀ p₁ ∧ (s, side) ∈ [(p₀, Gap.exit l₀), (p₁, Gap.entry l₁)] := by
      rcases hs with rfl | rfl
      exacts [⟨l₀, _, hX₀, mp, List.mem_cons_self⟩,
        ⟨l₁, _, hX₁, mp', List.mem_cons_of_mem _ List.mem_cons_self⟩]
    have hlim : ∀ (q : ℝ) (m : Letter n) (rb : Bool) (F : Filter ℝ), q ∈ Icc q₀ q₁ → F ≤ 𝓝 q →
        (∀ᶠ t in F, OnSide rb (Y.pos t 0 - R.foot m.1 0)) → Y.pos q 0 = R.foot m.1 0 →
        X.pos s ≠ Y.pos q → IsUp (G (s, q)) → ∀ᶠ t in F, OnSide rb (G (s, t) 0) := by
      intro q m rb F hq' hF hside hm hne hu
      have h0 := ((hup (s, q) ⟨hsI, hq'⟩ hne).2.1 hu).1
      simp only [PiLp.sub_apply, hm] at h0
      have hsq : Tendsto (fun t => (s, t)) F (𝓝 (s, q)) :=
        ((continuous_const.prodMk continuous_id).tendsto q).mono_left hF
      filter_upwards [hside, hsq.eventually (hnear (s, q) ⟨hsI, hq'⟩ hne)] with t ht ⟨hc0, e⟩
      rw [e]
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, onSide_smul_iff hc0]
      rwa [← sub_eq_zero.1 h0]
    refine ⟨fun t ht => ?_, fun h => ?_, fun h => ?_⟩
    · have hne : X.pos s ≠ Y.pos t := fun e => hray X s l hl (e.symm ▸ hYgap t ht)
      exact fun h => not_isUp_sub (hYgap t ht) hl.1 hl.2.1
        ((hup (s, t) ⟨hsI, Ioo_subset_Icc_self ht⟩ hne).2.1 h)
    · exact hlim q₀ m₀ _ _ mq nhdsWithin_le_nhds (eventually_onSide_right hY₀) hY₀.1
        (hcor _ hmem _ List.mem_cons_self (Or.inr h)) h
    · exact hlim q₁ m₁ _ _ mq' nhdsWithin_le_nhds (eventually_onSide_left hY₁) hY₁.1
        (hcor _ hmem _ (List.mem_cons_of_mem _ List.mem_cons_self) (Or.inr h)) h

end GoldmanTuraev

end
