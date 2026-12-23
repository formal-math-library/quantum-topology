/-
The three families of a twist cross one another on the page.
-/
import Canon.Lemmas.FloerAnalysis.BP.SidedFingerStart
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.SlowCircles
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.TripleWindow

/-!
# The windows of a twist

On the surface of a twist the lower circles and the upper circles of the two books cross one
another in the bands over the page: first the upper circles, then the lower ones and those of the
first book, then the lower ones and those of the second.  The page without thick strips of the
bands is connected, so the points above and below the three families are in the region of the
basepoint.

## Main results

* `FurtherProofs.ContactClass.IsTwistSurface.isPreconnected_page_diff`: the page without strips.
* `FurtherProofs.ContactClass.IsTwistSurface.isTripleWindow`: the windows.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.Surgery (graphCircle range_graphCircle)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- An angle with positive sine is in the first half of a turn, up to whole turns. -/
theorem exists_mem_Ioo_of_sin_pos {t : ℝ} (ht : 0 < Real.sin t) :
    ∃ u ∈ Ioo 0 π, ∃ m : ℤ, t = u + m * (2 * π) := by
  set u := toIcoMod Real.two_pi_pos 0 t with hu
  have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  have h2 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
  rw [← hu, zsmul_eq_mul] at h2
  rw [← hu] at h1
  rw [← h2, Real.sin_add_int_mul_two_pi] at ht
  refine ⟨u, ⟨lt_of_le_of_ne h1.1 fun e => ?_, not_le.1 fun hle => ?_⟩, _, h2.symm⟩
  · rw [← e, Real.sin_zero] at ht
    exact lt_irrefl _ ht
  · rw [← Real.sin_sub_two_pi] at ht
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := u - 2 * π) (sub_le_iff_le_add.2 h1.2.le)
      (by linarith)]

/-- The crossing of a lower circle with the slowly climbing circle of its band. -/
theorem crossAngle_spec {κ ε k : ℝ} (hκ : κ ∈ Ioo (1 / 8 : ℝ) (1 / 4))
    (hε : ε ∈ Ico (0 : ℝ) (1 / 16)) (hk : k ∈ Ioo (-(1 / 16) : ℝ) (1 / 16)) :
    crossAngle κ ε k ∈ Ioo 0 π ∧
      (1 - 2 * ε) * Real.cos (crossAngle κ ε k) = -(2 * (κ + ε * k)) := by
  obtain ⟨h1, h2⟩ := hκ
  obtain ⟨h3, h4⟩ := hε
  obtain ⟨h5, h6⟩ := hk
  have h7 : 0 < 1 - 2 * ε := by linarith
  have h8 : |ε * k| ≤ 1 / 16 * (1 / 16) := by
    rw [abs_mul, abs_of_nonneg h3]
    exact mul_le_mul h4.le (abs_lt.2 ⟨h5, h6⟩).le (abs_nonneg k) (by norm_num)
  rw [abs_le] at h8
  have h9 : -(2 * (κ + ε * k)) / (1 - 2 * ε) < 1 := by
    rw [div_lt_one h7]
    linarith [h8.1]
  have h10 : -1 < -(2 * (κ + ε * k)) / (1 - 2 * ε) := by
    rw [lt_div_iff₀ h7]
    linarith [h8.2]
  refine ⟨⟨Real.arccos_pos.2 h9, lt_of_le_of_ne (Real.arccos_le_pi _) fun e => ?_⟩, ?_⟩
  · exact (Real.arccos_eq_pi.1 e).not_gt h10
  · rw [crossAngle, Real.cos_arccos h10.le h9.le, mul_div_cancel₀ _ h7.ne']

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a : Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S} {B : ℝ × ℝ → S} {Q : Set S} {i₀ : Fin d}
  {κ ε k : ℝ} {z : S}

namespace IsTwistSurface

variable (h : IsTwistSurface a G B Q i₀ κ z)
include h

/-- The points of a band that are on the page. -/
theorem exists_eq_of_mem_page {i : Fin d} {p : ℝ × ℝ} (hp : |p.2| < 1) (hm : G i p ∈ Q) :
    ∃ t ∈ Ioo 0 π, G i p = G i (t, p.2) := by
  obtain ⟨t, ht, m, hm⟩ := exists_mem_Ioo_of_sin_pos ((h.mem_page_iff i p hp).1 hm)
  exact ⟨t, ht, by rw [← (h.isBand i).periodic_int m t, ← hm]⟩

/-- **The page without thick strips of the bands is connected.** -/
theorem isPreconnected_page_diff [T2Space S] :
    IsPreconnected (Q \ ⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) := by
  obtain ⟨hκ, hκ'⟩ := h.height_mem
  set K : Set S := ⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  set U : Set S := Q \ ⋃ i, range fun t => G i (t, κ)
  have hUK : U \ K = Q \ K := by
    refine Subset.antisymm (sdiff_subset_sdiff_left sdiff_subset) fun x hx => ⟨⟨hx.1, fun hm => ?_⟩,
      hx.2⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hm
    exact hx.2 (mem_iUnion.2 ⟨i, (t, κ), ⟨trivial, le_trans (by norm_num) hκ.le, by linarith⟩, rfl⟩)
  rw [← hUK]
  set J : Bool → Set ℝ := fun s => if s then Ioo κ 1 else Ioo (-1) κ with hJ
  have hJ1 : ∀ s, ∀ y ∈ J s, |y| < 1 ∧ y ≠ κ := fun s y hy => by
    cases s <;> simp only [hJ, Bool.false_eq_true, if_false, if_true] at hy
    · exact ⟨abs_lt.2 ⟨hy.1, hy.2.trans_le (hκ'.le.trans (by norm_num))⟩, hy.2.ne⟩
    · exact ⟨abs_lt.2 ⟨by linarith [hy.1], hy.2⟩, hy.1.ne'⟩
  have hsin : ∀ t ∈ Ioo 0 π, 0 < Real.sin t := fun t ht => Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  refine h.isPreconnected_page.diff_of_pieces
    (N := fun c : Fin d × Bool => G c.1 '' (Ioo 0 π ×ˢ J c.2))
    (isClosed_iUnion_of_finite fun i => ?_) (fun c => ?_) (fun c => ?_) (fun c c' hne => ?_) ?_
    fun c => ?_
  · have e : G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) =
        G i '' (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
      refine Subset.antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
      rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      obtain ⟨t, ht, he⟩ := Periodic.exists_mem_Ico₀ (f := fun s => G i (s, p.2))
        (fun s => (h.isBand i).periodic s p.2) Real.two_pi_pos p.1
      exact ⟨(t, p.2), ⟨Ico_subset_Icc_self ht, hp⟩, he.symm⟩
    rw [e]
    exact ((isCompact_Icc.prod isCompact_Icc).image (h.isBand i).contMDiff.continuous).isClosed
  · refine (h.isBand c.1).isOpen_image (isOpen_Ioo.prod ?_) fun p hp => (hJ1 c.2 _ hp.2).1
    cases c.2 <;> exact isOpen_Ioo
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(h.mem_page_iff _ p (hJ1 _ _ hp.2).1).2 (hsin _ hp.1), fun hm => ?_⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    obtain rfl := h.eq_of_apply_eq i c.1 (t, κ) p h.abs_level_lt (hJ1 _ _ hp.2).1 ht
    exact (hJ1 _ _ hp.2).2
      ((h.isBand _).injective (t, κ) p h.abs_level_lt (hJ1 _ _ hp.2).1 ht).1.symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have h1 := h.eq_of_apply_eq c'.1 c.1 q p (hJ1 _ _ hq.2).1 (hJ1 _ _ hp.2).1 he
    rw [h1] at he
    have h2 := ((h.isBand c.1).injective q p (hJ1 _ _ hq.2).1 (hJ1 _ _ hp.2).1 he).1
    refine hne (Prod.ext h1.symm ?_)
    have hq' := hq.2
    rw [h2] at hq'
    have hp' := hp.2
    by_contra hb
    cases hc : c.2 <;> cases hc' : c'.2 <;>
      simp only [hc, hc', hJ, Bool.false_eq_true, if_false, if_true, mem_Ioo, not_true,
        reduceCtorEq, not_false_eq_true] at hp' hq' hb <;> linarith [hp'.1, hp'.2, hq'.1, hq'.2]
  · rintro x ⟨hx, hxK⟩
    obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hxK
    have hp1 : |p.2| < 1 := abs_lt.2
        ⟨lt_of_lt_of_le (by norm_num) hp.1, hp.2.trans_lt (by norm_num)⟩
    obtain ⟨t, ht, he⟩ := h.exists_eq_of_mem_page hp1 hx.1
    have hne : p.2 ≠ κ := fun e => hx.2 (mem_iUnion.2 ⟨i, p.1, by rw [← e]⟩)
    refine mem_iUnion.2 ⟨(i, decide (κ < p.2)), (t, p.2), ⟨ht, ?_⟩, he.symm⟩
    rw [abs_lt] at hp1
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simp [hJ, hlt.not_gt, hlt, hp1.1]
    · simp [hJ, hlt, hp1.2]
  · set J' : Set ℝ := if c.2 then Ioo (1 / 2) 1 else Ioo (-1) (-(1 / 2)) with hJ'
    have e : G c.1 '' (Ioo 0 π ×ˢ J c.2) \ K = G c.1 '' (Ioo 0 π ×ˢ J') := by
      ext x
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hxK⟩
        refine ⟨p, ⟨hp.1, ?_⟩, rfl⟩
        have hn : p.2 ∉ Icc (-(1 / 2) : ℝ) (1 / 2) := fun hm =>
          hxK (mem_iUnion.2 ⟨c.1, p, ⟨trivial, hm⟩, rfl⟩)
        rw [mem_Icc, not_and_or, not_le, not_le] at hn
        have hp' := hp.2
        cases hc : c.2 <;>
          simp only [hc, hJ, hJ', Bool.false_eq_true, if_false, if_true, mem_Ioo] at hp' ⊢ <;>
          rcases hn with hn | hn <;> constructor <;> linarith [hp'.1, hp'.2]
      · rintro ⟨p, hp, rfl⟩
        have hp' : p.2 ∈ J c.2 ∧ (p.2 < -(1 / 2) ∨ 1 / 2 < p.2) := by
          have hp' := hp.2
          cases hc : c.2 <;>
            simp only [hc, hJ, hJ', Bool.false_eq_true, if_false, if_true, mem_Ioo] at hp' ⊢
          · exact ⟨⟨hp'.1, by linarith [hp'.2]⟩, Or.inl hp'.2⟩
          · exact ⟨⟨(hκ'.le.trans (by norm_num)).trans_lt hp'.1, hp'.2⟩, Or.inr hp'.1⟩
        refine ⟨⟨p, ⟨hp.1, hp'.1⟩, rfl⟩, fun hm => ?_⟩
        obtain ⟨i, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 hm
        have hq1 : |q.2| < 1 := abs_lt.2
            ⟨lt_of_lt_of_le (by norm_num) hq.1, hq.2.trans_lt (by norm_num)⟩
        obtain rfl := h.eq_of_apply_eq i c.1 q p hq1 (hJ1 _ _ hp'.1).1 he
        rw [((h.isBand _).injective q p hq1 (hJ1 _ _ hp'.1).1 he).1] at hq
        rcases hp'.2 with h1 | h1 <;> linarith [hq.1, hq.2]
    rw [e]
    refine (isPreconnected_Ioo.prod ?_).image _ (h.isBand _).contMDiff.continuous.continuousOn
    rw [hJ']
    split_ifs <;> exact isPreconnected_Ioo

/-- The three families miss the page without the strips. -/
theorem page_diff_subset (hs : IsSlowTwist G B i₀ κ ε k) :
    Q \ ⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ⊆
      (⋃ i, circleSet (![a, levelCircles G κ, slowCircles G B i₀ κ ε k] i))ᶜ := by
  obtain ⟨hκ, hκ'⟩ := h.height_mem
  rintro x ⟨hx, hxK⟩ hm
  obtain ⟨i, hm⟩ := mem_iUnion.1 hm
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  refine hxK (mem_iUnion.2 ⟨j, ?_⟩)
  fin_cases i
  · change a j (Circle.exp s) = x at hu
    have hs0 : 0 < Real.sin s := not_le.1 fun hs => h.lower_notMem j s hs (hu ▸ hx)
    rw [h.lower_apply j s hs0.le] at hu
    exact ⟨_, ⟨trivial, by linarith [Real.cos_le_one s], div_le_div_of_nonneg_right
        (neg_le.2 (Real.neg_one_le_cos s)) zero_le_two⟩, hu⟩
  · change levelCircles G κ j (Circle.exp s) = x at hu
    rw [h.level_exp] at hu
    exact ⟨(s, κ), ⟨trivial, le_trans (by norm_num) hκ.le, hκ'.le.trans (by norm_num)⟩, hu⟩
  · change slowCircles G B i₀ κ ε k j (Circle.exp s) = x at hu
    obtain ⟨h1, h2⟩ := h.slowHeight_mem hs s
    have hj : j ≠ i₀ ∨ 0 ≤ Real.sin s := or_iff_not_imp_left.2 fun hj => by
      obtain rfl := not_not.1 hj
      by_contra hs0
      rw [h.slow_exp, update_self] at hu
      have := h.twisted_notMem (s, slowHeight κ ε k s) (h.abs_slowHeight_lt hs s)
        (not_le.1 hs0).le
      rw [hu] at this
      exact this hx
    rw [h.slow_exp_of_sin j hj] at hu
    exact ⟨_, ⟨trivial, by linarith, h2.le.trans (by norm_num)⟩, hu⟩

/-- **The windows of a twist.** -/
theorem isTripleWindow [T2Space S] (hs : IsSlowTwist G B i₀ κ ε k) :
    IsTripleWindow ![a, levelCircles G κ, slowCircles G B i₀ κ ε k] G
      ![fun _ t => -Real.cos t / 2, fun _ _ => κ, fun _ => slowHeight κ ε k] 0 π
      ![fun _ => Real.arccos k, fun _ => crossAngle κ 0 0, fun _ => crossAngle κ ε k] z := by
  obtain ⟨hκ, hκ'⟩ := h.height_mem
  obtain ⟨hε, hε'⟩ := hs.slope_mem
  obtain ⟨hk, hk'⟩ := hs.shift_mem
  have hsin : ∀ t ∈ Ioo 0 π, 0 < Real.sin t := fun t ht => Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hanti := Real.strictAntiOn_cos
  -- the three crossings
  have h0 : Real.arccos k ∈ Ioo 0 π := ⟨Real.arccos_pos.2 (hk'.trans_le (by norm_num)),
      lt_of_le_of_ne
    (Real.arccos_le_pi k) fun e => by linarith [Real.arccos_eq_pi.1 e]⟩
  have c0 : Real.cos (Real.arccos k) = k := Real.cos_arccos (by linarith)
      (hk'.le.trans (by norm_num))
  obtain ⟨h1, c1⟩ := crossAngle_spec (ε := 0) (k := 0) h.height_mem ⟨le_rfl, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
  obtain ⟨h2, c2⟩ := crossAngle_spec h.height_mem ⟨hε.le, hε'⟩ hs.shift_mem
  set τ₀ := Real.arccos k
  set τ₁ := crossAngle κ 0 0
  set τ₂ := crossAngle κ ε k
  have hlt : ∀ {s t : ℝ}, s ∈ Ioo 0 π → t ∈ Ioo 0 π → (s < t ↔ Real.cos t < Real.cos s) :=
    fun hs ht => (hanti.lt_iff_gt (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hs)).symm
  have h01 : τ₀ < τ₁ := (hlt h0 h1).2 (by rw [c0]; linarith)
  have h12 : τ₁ < τ₂ := (hlt h1 h2).2 (by nlinarith)
  -- the order of the three graphs
  have d2 : ∀ t, slowHeight κ ε k t - -Real.cos t / 2 =
      (1 / 2 - ε) * (Real.cos t - Real.cos τ₂) := fun t => by
    unfold slowHeight
    linarith
  have d0 : ∀ t, slowHeight κ ε k t - κ = ε * (Real.cos τ₀ - Real.cos t) := fun t => by
    rw [c0, slowHeight, add_sub_cancel_left]
  have hlow : ∀ t, |-Real.cos t / 2| < 1 := fun t => by
    rw [abs_div, abs_neg, abs_two]
    linarith [Real.abs_cos_le_one t]
  have hmem : ∀ (i : Fin 3) k', ∀ t ∈ Ioo 0 π, ∀ y, |y| < 1 →
      (G k' (t, y) ∈ circleSet (![a, levelCircles G κ, slowCircles G B i₀ κ ε k] i) ↔
        y = (![fun _ t => -Real.cos t / 2, fun _ _ => κ, fun _ => slowHeight κ ε k] :
          Fin 3 → Fin d → ℝ → ℝ) i k' t) := by
    intro i k' t ht y hy
    fin_cases i
    exacts [h.mem_lower_iff k' (hsin t ht) hy, h.mem_level_iff k' hy,
      h.mem_slow_iff hs k' (Or.inr (hsin t ht)) hy]
  refine ⟨h.isBand, h.isPositiveAt, h.eq_of_apply_eq, fun i k' t ht => ?_, fun i k' t ht => ?_,
    fun i k' t ht => ?_, hmem, by linarith [Real.pi_pos], fun _ => ⟨h0.1, h01, h12, h2.2⟩,
    fun k' t ht => ?_, fun k' t ht => ?_, fun k' t ht he => ?_, fun k' t ht y hy hout => ?_⟩
  · fin_cases i
    exacts [h.lower_apply k' t (hsin t ht).le, h.level_exp k' t,
      h.slow_exp_of_sin k' (Or.inr (hsin t ht).le)]
  · fin_cases i
    exacts [(Real.differentiable_cos t).neg.div_const 2, differentiableAt_const κ,
      contDiff_slowHeight.differentiable (by simp) t]
  · fin_cases i
    exacts [hlow t, h.abs_level_lt, h.abs_slowHeight_lt hs t]
  · have ht' : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans h0.2⟩
    have e0 := (hlt ht' h0).1 ht.2
    have e2 := (hlt ht' h2).1 (ht.2.trans (h01.trans h12))
    show -Real.cos t / 2 < slowHeight κ ε k t ∧ slowHeight κ ε k t < κ
    constructor
    · nlinarith [d2 t]
    · exact sub_neg.1 ((d0 t).trans_lt (mul_neg_of_pos_of_neg hε (sub_neg.2 e0)))
  · have ht' : t ∈ Ioo 0 π := ⟨h2.1.trans ht.1, ht.2⟩
    have e0 := (hlt h0 ht').1 ((h01.trans h12).trans ht.1)
    have e2 := (hlt h2 ht').1 ht.1
    show κ < slowHeight κ ε k t ∧ slowHeight κ ε k t < -Real.cos t / 2
    constructor
    · exact sub_pos.1 ((mul_pos hε (sub_pos.2 e0)).trans_eq (d0 t).symm)
    · nlinarith [d2 t]
  · change -Real.cos t / 2 = slowHeight κ ε k t at he
    have := d2 t
    rw [he, sub_self, eq_comm, mul_eq_zero, or_iff_right (by linarith), sub_eq_zero] at this
    exact hanti.injOn (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self h2) this
  -- the points above and below the graphs
  set w : Fin 3 → Fin d → ℝ → ℝ :=
    ![fun _ t => -Real.cos t / 2, fun _ _ => κ, fun _ => slowHeight κ ε k]
  set X := (⋃ i, circleSet (![a, levelCircles G κ, slowCircles G B i₀ κ ε k] i))ᶜ
  obtain ⟨hy₁, hy₂⟩ := abs_lt.1 hy
  obtain ⟨y', hy', hy'', hseg⟩ : ∃ y' : ℝ, |y'| < 1 ∧ 1 / 2 < |y'| ∧
      ∀ r ∈ uIcc y y', |r| < 1 ∧ ∀ i, r ≠ w i k' t := by
    rcases hout with hout | hout
    · refine ⟨max y (3 / 4), abs_lt.2 ⟨hy₁.trans_le (le_max_left y (3 / 4)),
        max_lt hy₂ (by norm_num)⟩, lt_of_lt_of_le (by norm_num)
        ((le_max_right y (3 / 4)).trans (le_abs_self _)), fun r hr => ?_⟩
      rw [uIcc_of_le (le_max_left _ _)] at hr
      exact ⟨abs_lt.2 ⟨hy₁.trans_le hr.1, hr.2.trans_lt (max_lt hy₂ (by norm_num))⟩,
        fun i => ((hout i).trans_le hr.1).ne'⟩
    · refine ⟨min y (-(3 / 4)), abs_lt.2 ⟨lt_min hy₁ (by norm_num),
        (min_le_left y (-(3 / 4))).trans_lt hy₂⟩, lt_of_lt_of_le (by norm_num)
        ((le_neg.1 (min_le_right y (-(3 / 4)))).trans (neg_le_abs _)), fun r hr => ?_⟩
      rw [uIcc_of_ge (min_le_left _ _)] at hr
      exact ⟨abs_lt.2 ⟨(lt_min hy₁ (by norm_num)).trans_le hr.1, hr.2.trans_lt hy₂⟩,
        fun i => (hr.2.trans_lt (hout i)).ne⟩
  have hsub := h.page_diff_subset hs
  have hz : z ∈ Q \ ⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    ⟨h.basepoint_mem, fun hm => by
      obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 hm
      exact h.basepoint_ne i p (abs_lt.2
          ⟨lt_of_lt_of_le (by norm_num) hp.1, hp.2.trans_lt (by norm_num)⟩) he⟩
  have hend : G k' (t, y') ∈ Q \ ⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    refine ⟨(h.mem_page_iff k' (t, y') hy').2 (hsin t ht), fun hm => ?_⟩
    obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 hm
    have hp1 : |p.2| < 1 := abs_lt.2
        ⟨lt_of_lt_of_le (by norm_num) hp.1, hp.2.trans_lt (by norm_num)⟩
    obtain rfl := h.eq_of_apply_eq i k' p (t, y') hp1 hy' he
    rw [((h.isBand i).injective p (t, y') hp1 hy' he).1] at hp
    exact (abs_le.2 hp).not_gt hy''
  have hmz : G k' (t, y') ∈ connectedComponentIn X z :=
    h.isPreconnected_page_diff.subset_connectedComponentIn hz hsub hend
  rw [connectedComponentIn_eq hmz]
  refine (isPreconnected_uIcc.image (fun r => G k' (t, r)) ((h.isBand k').contMDiff.continuous.comp
    (by fun_prop)).continuousOn).subset_connectedComponentIn ⟨y', right_mem_uIcc, rfl⟩ ?_
    ⟨y, left_mem_uIcc, rfl⟩
  rintro _ ⟨r, hr, rfl⟩ hm
  obtain ⟨i, hm⟩ := mem_iUnion.1 hm
  exact (hseg r hr).2 i ((hmem i k' t ht r (hseg r hr).1).1 hm)

end IsTwistSurface

end FurtherProofs.ContactClass

end
