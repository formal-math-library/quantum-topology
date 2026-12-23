import Canon.Lemmas.Knot.DiscShrink

/-!
# Pushing the bottom of a box to its other sides

A push of the fibres of `T × ℝ` moves one graph to another one and fixes everything outside a
region about the two graphs.  In `ℝ⁴`, with coordinates `((x, h), (v, w))`, such pushes give a
homeomorphism that carries the bottom `h = 0` of the box `0 ≤ h ≤ 2 √(1 - x ^ 2)`, `|v| ≤ ε`,
`w = 0` to the rest of the boundary of the box.

* `exists_push`, `exists_oddPush`: pushes of fibres;
* `exists_boxPush`: the push of the bottom of the box.
-/

noncomputable section

open Set Filter Topology

namespace FurtherProofs.HaydenSundberg

/-- The piecewise linear function with value `1` at `b` that vanishes outside the interval from `a`
to `c`. -/
def tent (a b c t : ℝ) : ℝ := max 0 (min ((t - a) / (b - a)) ((c - t) / (c - b)))

/-- The function `tent` has the value `1` at its middle point. -/
theorem tent_self {a b c : ℝ} (hab : a < b) (hbc : b < c) : tent a b c b = 1 := by
  rw [tent, div_self (sub_pos.2 hab).ne', div_self (sub_pos.2 hbc).ne', min_self,
    max_eq_right zero_le_one]

/-- The function `tent` vanishes outside the interval. -/
theorem tent_eq_zero {a b c t : ℝ} (hab : a < b) (hbc : b < c) (h : t ≤ a ∨ c ≤ t) :
    tent a b c t = 0 := by
  refine max_eq_left ?_
  rcases h with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The function `tent` has no negative values. -/
theorem tent_nonneg (a b c t : ℝ) : 0 ≤ tent a b c t := le_max_left _ _

/-- The values of `tent` are at most `1`. -/
theorem tent_le_one {a b c : ℝ} (hab : a < b) (hbc : b < c) (t : ℝ) : tent a b c t ≤ 1 := by
  refine max_le zero_le_one ?_
  rcases le_total t b with h | h
  · exact (min_le_left _ _).trans ((div_le_one (sub_pos.2 hab)).2 (by linarith))
  · exact (min_le_right _ _).trans ((div_le_one (sub_pos.2 hbc)).2 (by linarith))

/-- The function `tent` does not grow faster than with slope `1 / (b - a)`. -/
theorem tent_sub_le_left {a b c : ℝ} (hab : a < b) (hbc : b < c) {t t' : ℝ} (h : t ≤ t') :
    tent a b c t' - tent a b c t ≤ (t' - t) / (b - a) := by
  have h0 : 0 ≤ (t' - t) / (b - a) := div_nonneg (by linarith) (by linarith)
  have h1 : (t' - a) / (b - a) = (t - a) / (b - a) + (t' - t) / (b - a) := by ring
  have h2 : (c - t') / (c - b) ≤ (c - t) / (c - b) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  rw [sub_le_iff_le_add, tent, tent]
  refine max_le (add_nonneg h0 (le_max_left _ _)) ?_
  rw [h1, ← sub_le_iff_le_add']
  refine le_trans ?_ (le_max_right _ _)
  rw [le_min_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨(min_le_left _ _).trans (by linarith), (min_le_right _ _).trans (by linarith)⟩

/-- The function `tent` does not fall faster than with slope `1 / (c - b)`. -/
theorem tent_sub_le_right {a b c : ℝ} (hab : a < b) (hbc : b < c) {t t' : ℝ} (h : t ≤ t') :
    tent a b c t - tent a b c t' ≤ (t' - t) / (c - b) := by
  have e : ∀ s, tent a b c s = tent (-c) (-b) (-a) (-s) := fun s => by
    rw [tent, tent, min_comm]
    congr 2 <;> congr 1 <;> ring
  have := tent_sub_le_left (neg_lt_neg hbc) (neg_lt_neg hab) (neg_le_neg h)
  rw [← e, ← e] at this
  convert this using 2 <;> ring

/-- A push of the fibres `T × ℝ`: the graph of `b` is moved to the graph of `b + d`, by a
homeomorphism that fixes the points outside the region between the graphs of `a` and `c`. -/
theorem exists_push {T : Type*} [TopologicalSpace T] {a b c d : T → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) (hab : ∀ τ, a τ < b τ)
    (hbc : ∀ τ, b τ < c τ) (had : ∀ τ, a τ < b τ + d τ) (hdc : ∀ τ, b τ + d τ < c τ) :
    ∃ P : T × ℝ ≃ₜ T × ℝ, (∀ p, (P p).1 = p.1) ∧ (∀ p, (P p).2 = b p.1 + d p.1 ↔ p.2 = b p.1) ∧
      (∀ p, b p.1 + d p.1 ≤ (P p).2 ↔ b p.1 ≤ p.2) ∧
      ∀ p, d p.1 = 0 ∨ p.2 ≤ a p.1 ∨ c p.1 ≤ p.2 → P p = p := by
  set F : T × ℝ → ℝ := fun p => p.2 + d p.1 * tent (a p.1) (b p.1) (c p.1) p.2 with hF
  have hFc : Continuous F := by
    have h1 : ∀ p : T × ℝ, b p.1 - a p.1 ≠ 0 := fun p => (sub_pos.2 (hab _)).ne'
    have h2 : ∀ p : T × ℝ, c p.1 - b p.1 ≠ 0 := fun p => (sub_pos.2 (hbc _)).ne'
    unfold tent at hF
    rw [hF]
    fun_prop (disch := assumption)
  have hmono : ∀ τ, StrictMono fun t => F (τ, t) := fun τ t t' htt => by
    have hl := tent_sub_le_left (hab τ) (hbc τ) htt.le
    have hr := tent_sub_le_right (hab τ) (hbc τ) htt.le
    rw [le_div_iff₀ (sub_pos.2 (hab τ))] at hl
    rw [le_div_iff₀ (sub_pos.2 (hbc τ))] at hr
    have h1 := had τ
    have h2 := hdc τ
    have h3 := hab τ
    have h4 := hbc τ
    simp only [hF]
    set u := tent (a τ) (b τ) (c τ) t
    set u' := tent (a τ) (b τ) (c τ) t'
    rcases le_total u u' with h | h
    · rcases h.eq_or_lt with h | h
      · rw [h]
        linarith
      · nlinarith
    · rcases h.eq_or_lt with h | h
      · rw [h]
        linarith
      · nlinarith
  have hsurj : ∀ τ, Function.Surjective fun t => F (τ, t) := fun τ => by
    have h : ∀ t, |d τ * tent (a τ) (b τ) (c τ) t| ≤ |d τ| := fun t => by
      rw [abs_mul, abs_of_nonneg (tent_nonneg _ _ _ _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (tent_le_one (hab τ) (hbc τ) t)
    refine (hFc.comp (Continuous.prodMk_right τ)).surjective
      (tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-|d τ|) tendsto_id))
      (tendsto_atBot_mono (fun t => ?_) (tendsto_atBot_add_const_right _ |d τ| tendsto_id))
    · have := (abs_le.1 (h t)).1
      simp only [hF, id, Function.comp_apply]
      linarith
    · have := (abs_le.1 (h t)).2
      simp only [hF, id, Function.comp_apply]
      linarith
  refine ⟨Knot.fibreHomeo F hFc hmono hsurj, fun p => rfl, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  · have : F (p.1, b p.1) = b p.1 + d p.1 := by
      simp only [hF, tent_self (hab _) (hbc _), mul_one]
    rw [← this]
    exact (hmono p.1).injective.eq_iff
  · have : F (p.1, b p.1) = b p.1 + d p.1 := by
      simp only [hF, tent_self (hab _) (hbc _), mul_one]
    rw [← this]
    exact (hmono p.1).le_iff_le
  · refine Prod.ext rfl ?_
    change F p = p.2
    rcases hp with h | h
    · simp [hF, h]
    · simp [hF, tent_eq_zero (hab _) (hbc _) h]

/-- A push of the fibres `T × ℝ` over positive heights, repeated below by symmetry: the heights
`ε` and `-ε` are moved to `ε + d` and `-(ε + d)`. -/
theorem exists_oddPush {T : Type*} [TopologicalSpace T] {ε η : ℝ} {d : T → ℝ} (hd : Continuous d)
    (hε : 0 < ε) (hη : ε < η) (h0 : ∀ τ, 0 < ε + d τ) (h1 : ∀ τ, ε + d τ < η) :
    ∃ P : T × ℝ ≃ₜ T × ℝ, (∀ p, (P p).1 = p.1) ∧ (∀ p, |(P p).2| = ε + d p.1 ↔ |p.2| = ε) ∧
      (∀ p, ε + d p.1 ≤ |(P p).2| ↔ ε ≤ |p.2|) ∧ ∀ p, d p.1 = 0 ∨ η ≤ |p.2| → P p = p := by
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := exists_push (a := fun _ => 0) (b := fun _ => ε)
    (c := fun _ => η) continuous_const continuous_const continuous_const hd (fun _ => hε)
    (fun _ => hη) h0 h1
  have hpos : ∀ τ t, 0 ≤ t → 0 ≤ (P (τ, t)).2 := fun τ t ht => by
    by_contra hn
    have h2 := hP4 (P (τ, t)) (Or.inr (Or.inl (not_le.1 hn).le))
    rw [P.injective h2] at hn
    exact hn ht
  have hneg : ∀ p, p.2 ≤ 0 → P p = p := fun p hp => hP4 p (Or.inr (Or.inl hp))
  set N : T × ℝ ≃ₜ T × ℝ := (Homeomorph.refl T).prodCongr (Homeomorph.neg ℝ) with hN
  have hNp : ∀ p, N p = (p.1, -p.2) := fun p => rfl
  set Q := ((P.trans N).trans P).trans N with hQ
  have hQp : ∀ p, Q p = N (P (N (P p))) := fun p => rfl
  have hup : ∀ p : T × ℝ, 0 ≤ p.2 → Q p = P p := fun p hp => by
    rw [hQp, hneg (N (P p)) (neg_nonpos.2 (hpos _ _ hp)), hNp, hNp, neg_neg]
  have hdown : ∀ p : T × ℝ, p.2 ≤ 0 → Q p = (p.1, -(P (p.1, -p.2)).2) := fun p hp => by
    rw [hQp, hneg p hp, hNp, hP1, hNp]
  have habs : ∀ p, |(Q p).2| = (P (p.1, |p.2|)).2 := fun p => by
    rcases le_total 0 p.2 with hp | hp
    · rw [hup p hp, abs_of_nonneg hp, abs_of_nonneg (hpos p.1 p.2 hp)]
    · rw [hdown p hp, abs_of_nonpos hp, abs_neg, abs_of_nonneg (hpos _ _ (neg_nonneg.2 hp))]
  refine ⟨Q, fun p => ?_, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  · rw [hQp, hNp, hP1, hNp, hP1]
  · rw [habs]
    exact hP2 (p.1, |p.2|)
  · rw [habs]
    exact hP3 (p.1, |p.2|)
  · have h2 : P (p.1, |p.2|) = (p.1, |p.2|) := hP4 _ (hp.imp id Or.inr)
    rcases le_total 0 p.2 with h | h
    · rw [hup p h]
      rwa [abs_of_nonneg h] at h2
    · rw [abs_of_nonpos h] at h2
      rw [hdown p h, h2, neg_neg]

/-- The coordinates of the model with the second one at the end. -/
def heightLast : (ℝ × ℝ) × ℝ × ℝ ≃ₜ (ℝ × ℝ × ℝ) × ℝ where
  toFun p := ((p.1.1, p.2.1, p.2.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2.1, p.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The factor by which the model is narrowed at the height `h`. -/
def narrowing (h : ℝ) : ℝ := 1 - max 0 (min h 2) / 4

/-- The factor `narrowing` is at least `1 / 2`. -/
theorem half_le_narrowing (h : ℝ) : 1 / 2 ≤ narrowing h := by
  have : max 0 (min h 2) ≤ 2 := max_le zero_le_two (min_le_right _ _)
  rw [narrowing]
  linarith

/-- The factor `narrowing` is not zero. -/
theorem narrowing_ne_zero (h : ℝ) : narrowing h ≠ 0 := by
  have := half_le_narrowing h
  intro h0
  linarith

/-- The factor `narrowing` depends continuously on the height. -/
theorem continuous_narrowing : Continuous narrowing := by
  unfold narrowing
  fun_prop

/-- The homeomorphism of the model that narrows the third coordinate according to the height. -/
def narrow : (ℝ × ℝ) × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ × ℝ where
  toFun p := (p.1, p.2.1 * narrowing p.1.2, p.2.2)
  invFun p := (p.1, p.2.1 / narrowing p.1.2, p.2.2)
  left_inv p := by simp [narrowing_ne_zero]
  right_inv p := by simp [narrowing_ne_zero]
  continuous_toFun := by
    have := continuous_narrowing
    fun_prop
  continuous_invFun := continuous_fst.prodMk <| ((continuous_fst.comp continuous_snd).div
    (continuous_narrowing.comp (continuous_snd.comp continuous_fst))
    fun _ => narrowing_ne_zero _).prodMk (continuous_snd.comp continuous_snd)

/-- The graph to which the model push moves the bottom: after the narrowing is undone it consists
of the bottom outside the strip, the top inside the strip, and the two sides of the strip. -/
theorem eq_max_iff {ε s h v : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    h = max 0 (min (2 * s) (4 * (1 - |v * narrowing h| / ε))) ↔
      h = 0 ∧ ε ≤ |v| ∨ 0 < s ∧ h = 2 * s ∧ |v| < ε ∨ 0 ≤ h ∧ h ≤ 2 * s ∧ |v| = ε ∨
        s = 0 ∧ h = 0 := by
  have key : 0 ≤ h → h ≤ 2 * s → 4 * (1 - |v * narrowing h| / ε) =
      h + (4 - h) * (1 - |v| / ε) := fun h0 h1 => by
    have e : narrowing h = 1 - h / 4 := by
      rw [narrowing, min_eq_left (by linarith), max_eq_right h0]
    rw [abs_mul, e, abs_of_nonneg (by linarith : 0 ≤ 1 - h / 4)]
    ring
  constructor
  · intro hh
    have h0 : 0 ≤ h := hh ▸ le_max_left _ _
    have h1 : h ≤ 2 * s := hh ▸ max_le (by linarith) (min_le_left _ _)
    rw [key h0 h1] at hh
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0] at hh
      rcases min_le_iff.1 (hh ▸ le_max_right _ _) with h2 | h2
      · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h0.symm⟩))
      · refine Or.inl ⟨h0.symm, ?_⟩
        have : 1 ≤ |v| / ε := by linarith
        rwa [one_le_div hε] at this
    · rw [max_eq_right_of_lt (lt_of_not_ge fun hn => h0.ne' (hh.trans (max_eq_left hn)))] at hh
      rcases min_choice (2 * s) (h + (4 - h) * (1 - |v| / ε)) with h2 | h2
      · have h3 : h = 2 * s := hh.trans h2
        have h4 : h ≤ h + (4 - h) * (1 - |v| / ε) := by
          conv_lhs => rw [hh]
          exact min_le_right _ _
        have h5 : |v| / ε ≤ 1 := by nlinarith
        rw [div_le_one hε] at h5
        rcases h5.eq_or_lt with h5 | h5
        · exact Or.inr (Or.inr (Or.inl ⟨h0.le, h1, h5⟩))
        · exact Or.inr (Or.inl ⟨by linarith, h3, h5⟩)
      · have h3 : (4 - h) * (1 - |v| / ε) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h3 | h3
        · linarith
        · have : |v| / ε = 1 := by linarith
          rw [div_eq_one_iff_eq hε.ne'] at this
          exact Or.inr (Or.inr (Or.inl ⟨h0.le, h1, this⟩))
  · rintro (⟨rfl, hv⟩ | ⟨hs0, rfl, hv⟩ | ⟨h0, h1, hv⟩ | ⟨rfl, rfl⟩)
    · rw [key le_rfl (by linarith), max_eq_left]
      have : 1 ≤ |v| / ε := (one_le_div hε).2 hv
      exact (min_le_right _ _).trans (by linarith)
    · have : |v| / ε ≤ 1 := (div_le_one hε).2 hv.le
      rw [key (by linarith) le_rfl, min_eq_left (by nlinarith), max_eq_right (by linarith)]
    · rw [key h0 h1, hv, div_self hε.ne', sub_self, mul_zero, add_zero, min_eq_right h1,
        max_eq_right h0]
    · rw [mul_zero, max_eq_left (min_le_left _ _)]

/-- The push of the model: the bottom `h = 0` of the box `0 ≤ h ≤ 2 √(1 - x ^ 2)`, `|v| ≤ ε` of the
hyperplane `w = 0` is carried to the rest of the boundary of the box.  The points of `h = 0` beyond
the box and the half planes `|x| = 1`, `h = 0`, `w ≥ 0` are fixed. -/
theorem exists_boxPush {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ g : (ℝ × ℝ) × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ × ℝ,
      (∀ p, g p ≠ p → |p.1.1| < 1 ∧ -η < p.1.2 ∧ p.1.2 < 2 * √(1 - p.1.1 ^ 2) + η ∧
        |p.2.1| < 2 * ε ∧ |p.2.2| < η) ∧
      ∀ p, (|(g p).1.1| ≤ 1 ∧ (g p).1.2 = 0 ∧ ε ≤ |(g p).2.1| ∧ (g p).2.2 = 0 ∨
        |(g p).1.1| < 1 ∧ (g p).1.2 = 2 * √(1 - (g p).1.1 ^ 2) ∧ |(g p).2.1| < ε ∧
          (g p).2.2 = 0 ∨
        |(g p).1.1| ≤ 1 ∧ 0 ≤ (g p).1.2 ∧ (g p).1.2 ≤ 2 * √(1 - (g p).1.1 ^ 2) ∧
          |(g p).2.1| = ε ∧ (g p).2.2 = 0 ∨
        |(g p).1.1| = 1 ∧ (g p).1.2 = 0 ∧ 0 ≤ (g p).2.2) ↔
      (|p.1.1| ≤ 1 ∧ p.1.2 = 0 ∧ p.2.2 = 0 ∨ |p.1.1| = 1 ∧ p.1.2 = 0 ∧ 0 ≤ p.2.2) := by
  have hs0 : ∀ x : ℝ, 0 ≤ √(1 - x ^ 2) := fun x => Real.sqrt_nonneg _
  set d : ℝ × ℝ × ℝ → ℝ := fun τ =>
    max 0 (min (2 * √(1 - τ.1 ^ 2)) (4 * (1 - |τ.2.1| / ε))) * max 0 (1 - |τ.2.2| / η) with hd
  have hdc : Continuous d := by
    rw [hd]
    fun_prop
  have hd0 : ∀ τ, 0 ≤ d τ := fun τ => mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hd1 : ∀ τ, d τ ≤ 2 * √(1 - τ.1 ^ 2) := fun τ => by
    have h1 : max 0 (1 - |τ.2.2| / η) ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ |τ.2.2| / η := by positivity
      linarith)
    refine (mul_le_of_le_one_right (le_max_left _ _) h1).trans (max_le ?_ (min_le_left _ _))
    have := hs0 τ.1
    linarith
  obtain ⟨P, hP1, hP2, -, hP4⟩ := exists_push (T := ℝ × ℝ × ℝ) (a := fun _ => -η) (b := fun _ => 0)
    (c := fun τ => 2 * √(1 - τ.1 ^ 2) + η) (d := d) continuous_const continuous_const (by fun_prop)
    hdc (fun _ => neg_lt_zero.2 hη) (fun τ => by have := hs0 τ.1; linarith)
    (fun τ => by have := hd0 τ; linarith) (fun τ => by have := hd1 τ; linarith)
  set V := (heightLast.trans P).trans heightLast.symm with hV
  have hone : ∀ x : ℝ, √(1 - x ^ 2) ≤ 1 := fun x => Real.sqrt_le_one.2 (by nlinarith)
  have hpos : ∀ x : ℝ, 0 < √(1 - x ^ 2) ↔ |x| < 1 := fun x => by
    rw [Real.sqrt_pos, sub_pos, sq_lt_one_iff_abs_lt_one]
  refine ⟨(narrow.trans V).trans narrow.symm, fun p hp => ?_, fun p => ?_⟩
  · have hne : P (heightLast (narrow p)) ≠ heightLast (narrow p) := fun h => hp (by
      change narrow.symm (heightLast.symm (P (heightLast (narrow p)))) = p
      rw [h, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply])
    have h := mt (hP4 _) hne
    rw [not_or, not_or, not_le, not_le, show (heightLast (narrow p)).1 =
      (p.1.1, p.2.1 * narrowing p.1.2, p.2.2) from rfl] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := mul_ne_zero_iff.1 h1
    have h5 := lt_of_not_ge (mt max_eq_left h4.1)
    have h6 := lt_of_not_ge (mt max_eq_left h4.2)
    rw [lt_min_iff] at h5
    dsimp only at h5 h6
    refine ⟨(hpos _).1 (by linarith [h5.1]), h2, h3, ?_, ?_⟩
    · have h7 : |p.2.1 * narrowing p.1.2| / ε < 1 := by linarith [h5.2]
      rw [div_lt_one hε, abs_mul] at h7
      have h8 := (half_le_narrowing p.1.2).trans (le_abs_self _)
      have h9 := abs_nonneg p.2.1
      nlinarith
    · have h7 : |p.2.2| / η < 1 := by linarith
      rwa [div_lt_one hη] at h7
  · obtain ⟨q, hq⟩ : ∃ q, q = ((narrow.trans V).trans narrow.symm) p := ⟨_, rfl⟩
    rw [← hq]
    have hq' : heightLast (narrow q) = P (heightLast (narrow p)) := by
      rw [hq]
      change heightLast (narrow (narrow.symm (heightLast.symm (P (heightLast (narrow p)))))) = _
      rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    have hτ : (heightLast (narrow q)).1 = (heightLast (narrow p)).1 := by rw [hq', hP1]
    have h1 : q.1.1 = p.1.1 := (congrArg (fun τ : ℝ × ℝ × ℝ => τ.1) hτ :)
    have h2 : q.2.2 = p.2.2 := (congrArg (fun τ : ℝ × ℝ × ℝ => τ.2.2) hτ :)
    have h3 : q.1.2 = d (heightLast (narrow q)).1 ↔ p.1.2 = 0 := by
      have := hP2 (heightLast (narrow p))
      rw [← hq', ← hτ, zero_add] at this
      exact this
    rw [← h1, ← h2, ← h3]
    have h4 : (heightLast (narrow q)).1 = (q.1.1, q.2.1 * narrowing q.1.2, q.2.2) := rfl
    rw [h4]
    obtain ⟨⟨x, h⟩, v, w⟩ := q
    dsimp only
    have h5 : |x| = 1 → √(1 - x ^ 2) = 0 := fun hx => by
      rw [← sq_abs, hx, one_pow, sub_self, Real.sqrt_zero]
    have h6 : |x| = 1 → d (x, v * narrowing h, w) = 0 := fun hx => by
      simp only [hd, h5 hx, mul_zero]
      rw [max_eq_left (min_le_left _ _), zero_mul]
    have h7 : d (x, v * narrowing h, 0) =
        max 0 (min (2 * √(1 - x ^ 2)) (4 * (1 - |v * narrowing h| / ε))) := by
      simp [hd]
    have h8 := eq_max_iff (h := h) (v := v) hε (hs0 x) (hone x)
    rw [← h7, hpos] at h8
    have h9 : √(1 - x ^ 2) = 0 → 1 ≤ |x| := fun hx => le_of_not_gt fun hn => by
      have := (hpos x).2 hn
      rw [hx] at this
      exact this.false
    constructor
    · rintro (⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3⟩)
      · subst a4
        exact Or.inl ⟨a1, h8.2 (Or.inl ⟨a2, a3⟩), rfl⟩
      · subst a4
        exact Or.inl ⟨a1.le, h8.2 (Or.inr (Or.inl ⟨a1, a2, a3⟩)), rfl⟩
      · subst a5
        exact Or.inl ⟨a1, h8.2 (Or.inr (Or.inr (Or.inl ⟨a2, a3, a4⟩))), rfl⟩
      · exact Or.inr ⟨a1, a2.trans (h6 a1).symm, a3⟩
    · rintro (⟨a1, a2, rfl⟩ | ⟨a1, a2, a3⟩)
      · rcases h8.1 a2 with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
        · exact Or.inl ⟨a1, b1, b2, rfl⟩
        · exact Or.inr (Or.inl ⟨b1, b2, b3, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a1, b1, b2, b3, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨le_antisymm a1 (h9 b1), b2, le_rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a1, a2.trans (h6 a1), a3⟩))

end FurtherProofs.HaydenSundberg
