/-
Shifts separating the pairs of a ball with several bad levels, and changing their orders.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Level

/-!
# Separating all pairs

Shifts at the tangencies move the two of each pair of opposite signs apart by amounts chosen for
each level. With no amount zero the margin and these levels are valid, and changing the sign of
one amount keeps the value, as the shifts with that amount varying split the last pair.

## Main definitions and results

* `HandleCalculus.Gamma4.pairShift`, `HandleCalculus.Gamma4.IsPairShifts`
* `HandleCalculus.Gamma4.IsPairShifts.isValid`
* `HandleCalculus.Gamma4.IsPairShifts.sameValue`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- At a point on one of the levels the amount of the level with the sign of the point, elsewhere
zero. -/
def pairShift {T : Finset (ℂ × ℝ)} (O : Finset ℝ) (sg : T → ℝ) (a : ℝ → ℝ) : T → ℝ :=
  fun i => if (i : ℂ × ℝ).2 ∈ O then a (i : ℂ × ℝ).2 * sg i else 0

/-- The data for separating pairs: margin levels, the levels with a pair, the signs of the
tangencies, and shifts moving exactly these. -/
structure IsPairShifts (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) {T : Finset (ℂ × ℝ)}
    (V : (T → ℝ) → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (G O : Finset ℝ) (η : ℝ) (sg : T → ℝ) (W : ℝ) :
    Prop where
  isPositive : IsPositive φ
  margin : IsMargin G η (φ '' unitBall)
  contDiff : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => V q.1 q.2
  contDiff_symm : ContDiff ℝ ∞ fun q : (T → ℝ) × (ℂ × ℝ) => (V q.1).symm q.2
  zero : ∀ p, V 0 p = p
  pos : 0 < W
  le : 8 * W ≤ η
  abs_sg : ∀ i, |sg i| = 1
  sign : ∀ (i : T) τ, IsTangency (φ '' unitBall) (i : ℂ × ℝ) τ → 0 < sg i * τ
  mem_O : ∀ i τ j υ, IsTangency (φ '' unitBall) i τ → IsTangency (φ '' unitBall) j υ →
    i.2 = j.2 → τ * υ < 0 → i.2 ∈ O
  level : ∀ c ∈ O, ∃ x y : ℂ × ℝ, x.2 = c ∧ y.2 = c ∧
    (∃ τ > 0, IsTangency (φ '' unitBall) x τ) ∧ (∃ τ < 0, IsTangency (φ '' unitBall) y τ) ∧
    (∀ z τ, IsTangency (φ '' unitBall) z τ → z.2 = c → (0 < τ ∧ z = x) ∨ (τ < 0 ∧ z = y)) ∧
    ∀ z, z = x ∨ z = y → ∀ w : ℂ × ℝ, fderiv ℝ (ballFun φ) z w = 0 →
      (∀ v : ℂ, fderiv ℝ (fderiv ℝ (ballFun φ)) z w (v, 0) = 0) → w = 0
  tangency_iff : ∀ s : T → ℝ, ‖s‖ ≤ W → ∀ z τ, IsTangency (φ.trans (V s) '' unitBall) z τ ↔
    ∃ i : T, IsTangency (φ '' unitBall) (i : ℂ × ℝ) τ ∧
      z = ((i : ℂ × ℝ).1, (i : ℂ × ℝ).2 + s i)
  shift : ∀ s : T → ℝ, ‖s‖ ≤ W → ∀ i : T, ∀ᶠ p in 𝓝 (i : ℂ × ℝ), V s p = (p.1, p.2 + s i)

/-- The shifts do not exceed the amounts. -/
theorem norm_pairShift_le {T : Finset (ℂ × ℝ)} {O : Finset ℝ} {sg : T → ℝ}
    (hsg : ∀ i, |sg i| = 1) {a : ℝ → ℝ} {W : ℝ} (hW : 0 ≤ W) (ha : ∀ c ∈ O, |a c| ≤ W) :
    ‖pairShift O sg a‖ ≤ W := (pi_norm_le_iff_of_nonneg hW).2 fun i => by
  rw [Real.norm_eq_abs, pairShift]
  split
  · rw [abs_mul, hsg, mul_one]
    exact ha _ ‹_›
  · simpa using hW

namespace IsPairShifts

variable {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {T : Finset (ℂ × ℝ)}
  {V : (T → ℝ) → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {G O : Finset ℝ} {η W : ℝ} {sg : T → ℝ}

/-- Levels of pairs keep the margin from the others and from the margin levels. -/
theorem gap_mid (h : IsPairShifts φ V G O η sg W) {c : ℝ} (hc : c ∈ O) :
    (∀ a ∈ G, η < |a - c|) ∧
      ∀ i τ, IsTangency (φ '' unitBall) i τ → i.2 ≠ c → 2 * η ≤ |i.2 - c| := by
  obtain ⟨x, -, hx, -, ⟨τ, -, hτ⟩, -⟩ := h.level c hc
  exact ⟨fun a ha => hx ▸ h.margin.gap a ha x τ hτ,
    fun i υ hi hic => hx ▸ h.margin.two_mul_le hi hτ (hx.symm ▸ hic)⟩

/-- **Valid levels with all pairs apart.** -/
theorem isValid (h : IsPairShifts φ V G O η sg W) {a : ℝ → ℝ} (ha : ∀ c ∈ O, |a c| ≤ W)
    (ha0 : ∀ c ∈ O, a c ≠ 0) : IsValid (G ∪ O) (φ.trans (V (pairShift O sg a)) '' unitBall) := by
  classical
  set s := pairShift O sg a
  have hs := norm_pairShift_le h.abs_sg h.pos.le ha
  have hW := h.le
  have hcls : ∀ z τ, IsTangency (φ.trans (V s) '' unitBall) z τ → ∃ i : T,
      IsTangency (φ '' unitBall) (i : ℂ × ℝ) τ ∧ z.2 = (i : ℂ × ℝ).2 + s i ∧
      |z.2 - (i : ℂ × ℝ).2| ≤ W := fun z τ hz => by
    obtain ⟨i, hi, rfl⟩ := (h.tangency_iff s hs z τ).1 hz
    exact ⟨i, hi, rfl, by simpa using (norm_le_pi_norm s i).trans hs⟩
  refine isValid_of_split (η := η) (B := φ '' unitBall) (fun i τi hi j τj hj hle _ => ?_) ?_
    (fun i τi hi j τj hj hij => ?_) (fun z τ hz => ?_) ?_
  · obtain ⟨b, hb, h1, h2⟩ := h.margin.sep i τi j τj hi hj (by linarith [h.margin.pos])
    exact ⟨b, Finset.mem_union_left _ hb, h1, h2⟩
  · intro b hb z τ hz hzb
    obtain ⟨i, hi, hz2, hzi⟩ := hcls z τ hz
    rw [hzb] at hzi hz2
    rcases Finset.mem_union.1 hb with hb | hb
    · linarith [h.margin.gap b hb _ τ hi, h.pos]
    · by_cases hic : (i : ℂ × ℝ).2 = b
      · rw [show s i = a b * sg i by simp [s, pairShift, hic, hb]] at hz2
        rw [hic, left_eq_add] at hz2
        exact mul_ne_zero (ha0 b hb) (fun e => by simpa [e] using h.abs_sg i) hz2
      · rw [abs_sub_comm] at hzi
        linarith [(h.gap_mid hb).2 _ τ hi hic, h.pos]
  · obtain ⟨b, -, h1, h2⟩ := h.margin.sep i τi j τj hi hj hij
    linarith
  · obtain ⟨i, hi, -, hzi⟩ := hcls z τ hz
    exact ⟨i, τ, hi, hi.mul_pos hi, by linarith [h.pos]⟩
  · intro z τ z' τ' i τi j τj hz hz' hi hj hiτ hjτ hneg hzi hzj hij
    obtain ⟨k, hk, hzk, hzk'⟩ := hcls z τ hz
    obtain ⟨l, hl, hzl, hzl'⟩ := hcls z' τ' hz'
    have hki : (k : ℂ × ℝ).2 = i.2 := by_contra fun hne => by
      have := abs_sub_le (k : ℂ × ℝ).2 z.2 i.2
      rw [abs_sub_comm (k : ℂ × ℝ).2 z.2] at this
      linarith [h.margin.two_mul_le hk hi hne, h.pos]
    have hlj : (l : ℂ × ℝ).2 = j.2 := by_contra fun hne => by
      have := abs_sub_le (l : ℂ × ℝ).2 z'.2 j.2
      rw [abs_sub_comm (l : ℂ × ℝ).2 z'.2] at this
      linarith [h.margin.two_mul_le hl hj hne, h.pos]
    have hkl : (k : ℂ × ℝ).2 = (l : ℂ × ℝ).2 := hki.trans (hij.trans hlj.symm)
    have hc := h.mem_O k τ l τ' hk hl hkl hneg
    refine ⟨_, Finset.mem_union_right _ hc, ?_⟩
    rw [show s k = a (k : ℂ × ℝ).2 * sg k by simp [s, pairShift, hc]] at hzk
    rw [show s l = a (k : ℂ × ℝ).2 * sg l by simp [s, pairShift, ← hkl, hc], ← hkl] at hzl
    have hsgn : sg k * sg l < 0 := by
      nlinarith [_root_.mul_pos (h.sign k τ hk) (h.sign l τ' hl)]
    have hprod : a (k : ℂ × ℝ).2 * sg k * (a (k : ℂ × ℝ).2 * sg l) < 0 := by
      rw [mul_mul_mul_comm]
      exact mul_neg_of_pos_of_neg (mul_self_pos.2 (ha0 _ hc)) hsgn
    rw [mem_uIcc, hzk, hzl]
    rcases le_total 0 (a (k : ℂ × ℝ).2 * sg k) with h0 | h0
    · exact .inr ⟨by linarith [neg_of_mul_neg_right hprod h0], by linarith⟩
    · exact .inl ⟨by linarith, by linarith [pos_of_mul_neg_right hprod h0]⟩

/-- Amounts changed at one level give a path of shifts. -/
theorem isDiffeoPath_update (h : IsPairShifts φ V G O η sg W) (a : ℝ → ℝ) (c : ℝ) :
    IsDiffeoPath fun u => φ.trans (V (pairShift O sg (update a c u))) := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => pairShift O sg (update a c q.1) := by
    refine contDiff_pi.2 fun i => ?_
    simp only [pairShift]
    split
    · by_cases hic : (i : ℂ × ℝ).2 = c
      · subst hic
        simpa using contDiff_fst.mul contDiff_const
      · simpa [update_of_ne hic] using contDiff_const
    · exact contDiff_const
  exact IsDiffeoPath.const_trans φ (Φ := fun u => V (pairShift O sg (update a c u)))
    ⟨h.contDiff.comp (hs.prodMk contDiff_snd), h.contDiff_symm.comp (hs.prodMk contDiff_snd)⟩

/-- With the amount of one level zero and the others full, varying it splits the last pair. -/
theorem isSplitting (h : IsPairShifts φ V G O η sg W) {a : ℝ → ℝ} (ha : ∀ c ∈ O, |a c| = W)
    {c : ℝ} (hc : c ∈ O) {x y : ℂ × ℝ}
    (hxy : ∀ z τ, IsTangency (φ '' unitBall) z τ → z.2 = c → (0 < τ ∧ z = x) ∨ (τ < 0 ∧ z = y)) :
    IsSplitting (fun u => φ.trans (V (pairShift O sg (update a c u)))) (G ∪ O.erase c) (W / 2) c
      x y := by
  classical
  set s : ℝ → T → ℝ := fun u => pairShift O sg (update a c u)
  have hW := h.pos
  have hle := h.le
  have hval : ∀ u (i : T), ((i : ℂ × ℝ).2 = c → s u i = u * sg i) ∧
      ((i : ℂ × ℝ).2 ∈ O → (i : ℂ × ℝ).2 ≠ c → |s u i| = W) := fun u i =>
    ⟨fun e => by simp [s, pairShift, e, hc], fun hi hne => by
      simp [s, pairShift, hi, update_of_ne hne, abs_mul, h.abs_sg i, ha _ hi]⟩
  have hnorm : ∀ u, |u| ≤ W → ‖s u‖ ≤ W := fun u hu =>
    norm_pairShift_le h.abs_sg hW.le fun b hb => by
      by_cases e : b = c
      · simpa [e] using hu
      · simpa [update_of_ne e] using (ha b hb).le
  have hcls : ∀ u, |u| ≤ W → ∀ z τ, IsTangency (φ.trans (V (s u)) '' unitBall) z τ →
      ∃ i : T, IsTangency (φ '' unitBall) (i : ℂ × ℝ) τ ∧
        z = ((i : ℂ × ℝ).1, (i : ℂ × ℝ).2 + s u i) ∧ |s u i| ≤ W := fun u hu z τ hz => by
    obtain ⟨i, hi, e⟩ := (h.tangency_iff _ (hnorm u hu) z τ).1 hz
    exact ⟨i, hi, e, (norm_le_pi_norm (s u) i).trans (hnorm u hu)⟩
  have h00 : |(0 : ℝ)| ≤ W := by simpa using hW.le
  -- a tangency within the new margin of the level comes from the level
  have hnearc : ∀ (i : T) (τ e : ℝ), IsTangency (φ '' unitBall) (i : ℂ × ℝ) τ → |e| ≤ W →
      |(i : ℂ × ℝ).2 + e - c| < W → (i : ℂ × ℝ).2 = c := fun i τ e hi he hlt => by
    by_contra hne
    have h1 := (h.gap_mid hc).2 _ τ hi hne
    have h2 := abs_add_le ((i : ℂ × ℝ).2 + e - c) (-e)
    rw [abs_neg, show (i : ℂ × ℝ).2 + e - c + -e = (i : ℂ × ℝ).2 - c by ring] at h2
    linarith
  refine ⟨h.isDiffeoPath_update a c,
    fun u => h.isPositive.trans (isPositive_shift h.contDiff h.contDiff_symm h.zero _), ?_, ?_,
    fun b hb => ?_, fun z τ hz hzc => ?_, fun z τ hz hzc => ?_,
    fun z τ z' τ' hz hz' hzz hneg => ?_, ?_⟩
  · refine (finite_range fun i : T => ((i : ℂ × ℝ).1, (i : ℂ × ℝ).2 + s 0 i)).subset ?_
    rintro z ⟨τ, hz⟩
    obtain ⟨i, -, e, -⟩ := hcls 0 h00 z τ hz
    exact ⟨i, e.symm⟩
  · refine ⟨half_pos hW, fun b hb z τ hz => ?_, fun z τ z' τ' hz hz' hlt => ?_⟩
    · obtain ⟨i, hi, rfl, hsi⟩ := hcls 0 h00 z τ hz
      have key : ∀ d, d < |b - (i : ℂ × ℝ).2| → d - |s 0 i| <
          |b - ((i : ℂ × ℝ).2 + s 0 i)| := fun d hd => by
        have := abs_sub_le b ((i : ℂ × ℝ).2 + s 0 i) (i : ℂ × ℝ).2
        rw [add_sub_cancel_left] at this
        linarith
      rcases Finset.mem_union.1 hb with hb | hb
      · linarith [key η (h.margin.gap b hb _ τ hi)]
      · obtain ⟨hbc, hbO⟩ := Finset.mem_erase.1 hb
        by_cases e : (i : ℂ × ℝ).2 = b
        · show W / 2 < |b - ((i : ℂ × ℝ).2 + s 0 i)|
          rw [e, sub_add_cancel_left, abs_neg, (hval 0 i).2 (e ▸ hbO) (e ▸ hbc)]
          linarith
        · have := (h.gap_mid hbO).2 _ τ hi e
          rw [abs_sub_comm] at this
          linarith [key η (by linarith)]
    · obtain ⟨i, hi, rfl, hsi⟩ := hcls 0 h00 z τ hz
      obtain ⟨j, hj, rfl, hsj⟩ := hcls 0 h00 z' τ' hz'
      have hlt' : (i : ℂ × ℝ).2 + s 0 i < (j : ℂ × ℝ).2 + s 0 j := hlt
      obtain ⟨hi1, hi2⟩ := abs_le.1 hsi
      obtain ⟨hj1, hj2⟩ := abs_le.1 hsj
      rcases lt_trichotomy (i : ℂ × ℝ).2 (j : ℂ × ℝ).2 with hij | hij | hij
      · obtain ⟨b, hb, h1, h2⟩ := h.margin.sep _ τ _ τ' hi hj hij
        refine ⟨b, Finset.mem_union_left _ hb, ?_, ?_⟩
        · show (i : ℂ × ℝ).2 + s 0 i + W / 2 ≤ b
          linarith
        · show b ≤ (j : ℂ × ℝ).2 + s 0 j - W / 2
          linarith
      · have hO : (i : ℂ × ℝ).2 ∈ O := by
          by_contra hn
          simp [s, pairShift, hn, ← hij] at hlt'
        have hne : (i : ℂ × ℝ).2 ≠ c := fun e => by
          simp [(hval 0 i).1 e, (hval 0 j).1 (hij ▸ e), hij] at hlt'
        have e1 := (hval 0 i).2 hO hne
        have e2 := (hval 0 j).2 (hij ▸ hO) (hij ▸ hne)
        refine ⟨_, Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hO⟩), ?_⟩
        show (i : ℂ × ℝ).2 + s 0 i + W / 2 ≤ (i : ℂ × ℝ).2 ∧
          (i : ℂ × ℝ).2 ≤ (j : ℂ × ℝ).2 + s 0 j - W / 2
        rcases (abs_eq hW.le).1 e1 with e1 | e1 <;> rcases (abs_eq hW.le).1 e2 with e2 | e2 <;>
          constructor <;> linarith
      · have := h.margin.two_mul_le hj hi hij.ne
        rw [abs_of_neg (sub_neg.2 hij)] at this
        linarith
  · rcases Finset.mem_union.1 hb with hb | hb
    · linarith [(h.gap_mid hc).1 b hb]
    · obtain ⟨hbc, hbO⟩ := Finset.mem_erase.1 hb
      obtain ⟨x', -, hx', -, ⟨τ', -, hτ'⟩, -⟩ := h.level b hbO
      have := (h.gap_mid hc).2 x' τ' hτ' (hx'.symm ▸ hbc)
      rw [hx'] at this
      linarith
  · obtain ⟨i, hi, rfl, hsi⟩ := hcls 0 h00 z τ hz
    by_cases e : (i : ℂ × ℝ).2 = c
    · exact absurd (by simp [(hval 0 i).1 e, e]) hzc
    · show 2 * (W / 2) ≤ |(i : ℂ × ℝ).2 + s 0 i - c|
      by_contra! hlt
      exact e (hnearc i τ _ hi hsi (by linarith))
  · obtain ⟨i, hi, rfl, hsi⟩ := hcls 0 h00 z τ hz
    have e := hnearc i τ _ hi hsi (by
      rw [show (i : ℂ × ℝ).2 + s 0 i = c from hzc, sub_self, abs_zero]; exact hW)
    have e' : ((i : ℂ × ℝ).1, (i : ℂ × ℝ).2 + s 0 i) = (i : ℂ × ℝ) := by
      simp [(hval 0 i).1 e]
    rw [e']
    exact hxy _ τ hi e
  · obtain ⟨i, hi, rfl, hsi⟩ := hcls 0 h00 z τ hz
    obtain ⟨j, hj, rfl, hsj⟩ := hcls 0 h00 z' τ' hz'
    have hzz' : (i : ℂ × ℝ).2 + s 0 i = (j : ℂ × ℝ).2 + s 0 j := hzz
    have hij : (i : ℂ × ℝ).2 = (j : ℂ × ℝ).2 := by_contra fun hne => by
      have h1 := h.margin.two_mul_le hi hj hne
      rw [show (i : ℂ × ℝ).2 - (j : ℂ × ℝ).2 = s 0 j - s 0 i by linarith] at h1
      linarith [abs_sub (s 0 j) (s 0 i)]
    have hO := h.mem_O _ τ _ τ' hi hj hij hneg
    by_contra hne
    have hne' : (i : ℂ × ℝ).2 ≠ c := fun e => hne (by
      show (i : ℂ × ℝ).2 + s 0 i = c
      simp [(hval 0 i).1 e, e])
    have hss : s 0 i = s 0 j := by linarith
    rw [show s 0 i = a (i : ℂ × ℝ).2 * sg i by simp [s, pairShift, hO, update_of_ne hne'],
      show s 0 j = a (i : ℂ × ℝ).2 * sg j by
        simp [s, pairShift, ← hij, hO, update_of_ne hne']] at hss
    have ha0 : a (i : ℂ × ℝ).2 ≠ 0 := fun e => by simpa [e, hW.ne] using ha _ hO
    have := mul_left_cancel₀ ha0 hss
    have hm := _root_.mul_pos (h.sign i τ hi) (h.sign j τ' hj)
    rw [this, mul_mul_mul_comm] at hm
    nlinarith [mul_self_nonneg (sg j)]
  · filter_upwards [(continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const (half_pos hW)]
      with u hu z τ hz hzc
    obtain ⟨i, hi, rfl, hsi⟩ := hcls u (by linarith) z τ hz
    have e := hnearc i τ _ hi hsi (hzc.trans (by linarith))
    rcases (abs_eq (zero_le_one' ℝ)).1 (h.abs_sg i) with e1 | e1
    · refine .inl ⟨by simpa [e1] using h.sign i τ hi, ?_⟩
      show (i : ℂ × ℝ).2 + s u i = c + u
      simp [(hval u i).1 e, e, e1]
    · refine .inr ⟨by simpa [e1] using h.sign i τ hi, ?_⟩
      show (i : ℂ × ℝ).2 + s u i = c - u
      simp [(hval u i).1 e, e, e1, sub_eq_add_neg]

/-- **Changing one order.** -/
theorem sameValue_update (h : IsPairShifts φ V G O η sg W) {a : ℝ → ℝ}
    (ha : ∀ c ∈ O, |a c| = W) {c : ℝ} (hc : c ∈ O) :
    SameValue (φ.trans (V (pairShift O sg (update a c W))))
      (φ.trans (V (pairShift O sg (update a c (-W))))) := by
  classical
  obtain ⟨x, y, hxc, hyc, hx, hy, hxy, hnd⟩ := h.level c hc
  set Ω : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u => φ.trans (V (pairShift O sg (update a c u)))
  set s₀ := pairShift O sg (update a c 0)
  have hsp := h.isSplitting ha hc hxy
  have hW := h.pos
  have habs : ∀ u, |u| ≤ W → ∀ b ∈ O, |update a c u b| ≤ W := fun u hu b hb => by
    by_cases e : b = c
    · simpa [e] using hu
    · simpa [update_of_ne e] using (ha b hb).le
  have hs₀ : ‖s₀‖ ≤ W :=
    norm_pairShift_le h.abs_sg hW.le (habs 0 (by simpa using hW.le))
  -- at the pair the first ball is the old one
  have hid : ∀ z, z.2 = c → (∃ τ, IsTangency (φ '' unitBall) z τ) →
      ∃ i : T, (i : ℂ × ℝ) = z ∧ ∀ᶠ p in 𝓝 z, V s₀ p = p := fun z hzc ⟨τ, hz⟩ => by
    obtain ⟨i, -, e⟩ := (h.tangency_iff 0 (by simpa using hW.le) z τ).1
      (by rwa [show V 0 = Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞ from Diffeomorph.ext h.zero,
        Diffeomorph.trans_refl])
    have hiz : (i : ℂ × ℝ) = z := by rw [e]; simp
    refine ⟨i, hiz, ?_⟩
    have hs : s₀ i = 0 := by simp [s₀, pairShift, hiz, hzc]
    filter_upwards [hiz ▸ h.shift s₀ hs₀ i] with p hp
    simp [hp, hs]
  have htr : ∀ {z τ}, z.2 = c → IsTangency (φ '' unitBall) z τ →
      IsTangency (Ω 0 '' unitBall) z τ := fun {z τ} hzc hz => by
    obtain ⟨i, -, hV⟩ := hid z hzc ⟨τ, hz⟩
    have := (isTangency_image_translate (φ := φ) (V := V s₀) (v := 0) (τ := τ)
      (hV.mono fun p hp => by rw [hp, add_zero])).2 hz
    rw [add_zero] at this
    show IsTangency (φ.trans (V s₀) '' unitBall) z τ
    rw [image_trans]
    exact this
  obtain ⟨τx, hτx, hxt⟩ := hx
  obtain ⟨τy, hτy, hyt⟩ := hy
  obtain ⟨ε, hε, hflip⟩ := hsp.exists_sameValue_flip hxc hyc ⟨τx, hτx, htr hxc hxt⟩
    ⟨τy, hτy, htr hyc hyt⟩ fun z hz w h1 h2 => by
    have hzc : z.2 = c := by rcases hz with rfl | rfl <;> assumption
    obtain ⟨i, -, hV⟩ := hid z hzc (by rcases hz with rfl | rfl; exacts [⟨_, hxt⟩, ⟨_, hyt⟩])
    have he : ballFun (Ω 0) =ᶠ[𝓝 z] ballFun φ := hV.mono fun p hp => by
      show ballFun (φ.trans (V s₀)) p = _
      show Canon.Alexander.sqNorm (φ.symm ((V s₀).symm p)) - 1 = _
      rw [show (V s₀).symm p = p by
        conv_lhs => rw [← hp]
        exact (V s₀).symm_apply_apply p]
      rfl
    rw [he.fderiv_eq] at h1
    rw [he.fderiv.fderiv_eq] at h2
    exact hnd z hz w h1 h2
  set u₀ := min (ε / 2) W
  have hu₀ : 0 < u₀ := lt_min (half_pos hε) hW
  have hvalid : ∀ u, |u| ≤ W → u ≠ 0 → IsValid (G ∪ O) (Ω u '' unitBall) := fun u hu hu0 =>
    h.isValid (habs u hu) fun b hb => by
      by_cases e : b = c
      · simpa [e] using hu0
      · simpa [update_of_ne e] using fun e' : a b = 0 => by simpa [e', hW.ne] using ha b hb
  have hpath : ∀ k : ℝ, (k = 1 ∨ k = -1) → SameValue (Ω (k * u₀)) (Ω (k * W)) := fun k hk => by
    have := SameValue.of_path (P := fun t => Ω (k * (u₀ + t * (W - u₀)))) (A := G ∪ O)
      (hsp.isDiffeoPath.reparam
        (contDiff_const.mul (contDiff_const.add (contDiff_id.mul contDiff_const))))
      (fun t => hsp.isPositive _) fun t ht => by
        have h1 : 0 < u₀ + t * (W - u₀) := by nlinarith [ht.1, min_le_right (ε / 2) W]
        have h2 : u₀ + t * (W - u₀) ≤ W := by nlinarith [ht.2, min_le_right (ε / 2) W]
        refine hvalid _ ?_ ?_
        · rcases hk with rfl | rfl <;> simp only [one_mul, neg_one_mul, abs_neg] <;>
            rwa [abs_of_pos h1]
        · rcases hk with rfl | rfl <;> simp only [one_mul, neg_one_mul, ne_eq, neg_eq_zero] <;>
            exact h1.ne'
    simpa using this
  have h1 := hpath 1 (.inl rfl)
  have h2 := hpath (-1) (.inr rfl)
  simp only [one_mul, neg_one_mul] at h1 h2
  have hu₀W : |u₀| ≤ W := by rw [abs_of_pos hu₀]; exact min_le_right _ _
  have hmid := hflip u₀ ⟨hu₀, (min_le_left _ _).trans_lt (half_lt_self hε)⟩
  exact ((h1.symm.trans hmid (hsp.isPositive _) (hvalid _ hu₀W hu₀.ne')).trans h2
    (hsp.isPositive _) (hvalid _ (by rwa [abs_neg]) (neg_ne_zero.2 hu₀.ne')))

/-- **All orders correspond.** -/
theorem sameValue (h : IsPairShifts φ V G O η sg W) {a b : ℝ → ℝ}
    (ha : ∀ c ∈ O, |a c| = W) (hb : ∀ c ∈ O, |b c| = W) :
    SameValue (φ.trans (V (pairShift O sg a))) (φ.trans (V (pairShift O sg b))) := by
  classical
  have hpos : ∀ s, Gamma4.IsPositive (φ.trans (V s)) := fun s =>
    h.isPositive.trans (isPositive_shift h.contDiff h.contDiff_symm h.zero s)
  have hW := h.pos
  have hval : ∀ {d : ℝ → ℝ}, (∀ c ∈ O, |d c| = W) →
      IsValid (G ∪ O) (φ.trans (V (pairShift O sg d)) '' unitBall) := fun hd =>
    h.isValid (fun c hc => (hd c hc).le) fun c hc e => by simpa [e, hW.ne] using hd c hc
  have key : ∀ F : Finset ℝ, F ⊆ O → ∀ d : ℝ → ℝ, (∀ c ∈ O, |d c| = W) →
      (∀ c ∈ O, c ∉ F → d c = W) →
      SameValue (φ.trans (V (pairShift O sg d))) (φ.trans (V (pairShift O sg fun _ => W))) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _ d _ hd
      rw [show pairShift O sg d = pairShift O sg fun _ => W from funext fun i => by
        simp only [pairShift]
        split
        · rw [hd _ ‹_› (Finset.notMem_empty _)]
        · rfl]
      exact .of_markingEquiv (hpos _) (.refl _)
    | @insert c F hcF ih =>
      intro hsub d hd hdF
      obtain ⟨hc, hsub'⟩ := Finset.insert_subset_iff.1 hsub
      have hd' : ∀ e ∈ O, |update d c W e| = W := fun e he => by
        by_cases e' : e = c
        · simp [e', hW.le]
        · simp [update_of_ne e', hd e he]
      have hih := ih hsub' _ hd' fun e he heF => by
        by_cases e' : e = c
        · simp [e']
        · rw [update_of_ne e']
          exact hdF e he (by simp [e', heF])
      rcases (abs_eq hW.le).1 (hd c hc) with e | e
      · rwa [show update d c W = d by rw [← e, update_eq_self]] at hih
      · have hfl := (h.sameValue_update hd hc).symm
        rw [show update d c (-W) = d by rw [← e, update_eq_self]] at hfl
        exact hfl.trans hih (hpos _) (hval hd')
  exact (key O subset_rfl a ha fun c hc hn => absurd hc hn).trans
    (key O subset_rfl b hb fun c hc hn => absurd hc hn).symm (hpos _)
    (hval fun _ _ => abs_of_pos hW)

end IsPairShifts

end HandleCalculus.Gamma4

end
