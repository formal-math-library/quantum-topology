/-
The strands of the two upper curves of the twisted surgery triangle in the band of the meridian.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.FractionalBand

/-!
# The profiles of the twisted surgery triangle

The first curve of slope `n / q` makes all of its turns in one short zone on the right of the
band, `5 / 8 < θ < 3 / 4`.  The second one, of slope `(n + q m) / q`, is a translate of it by a
small `c` from which the descent `W θ` is subtracted: `a` and a half turns left of the middle and
the remaining of `m` right of it, before that zone.  Right of the descent it is the translated
first curve, `q m` strands later.  So a level off the slots is crossed by it where the first curve
crosses the translated level and besides once by each strand of a window of `q m` strands, and
the two curves meet only inside the descent, once for each pair of strands whose difference is
in its range.  All these crossings are steep.  The sign of `n` is free.

## Main definitions

* `KnotFloer.SurgeryFormula.turnLevel`: the levels of the first curve, without the base.
* `KnotFloer.SurgeryFormula.twistDescent`: the descent.
* `KnotFloer.SurgeryFormula.twistLevel`: the levels of the second curve.

## Main results

* `KnotFloer.SurgeryFormula.isBandStrands_turnLevel`, `isBandStrands_twistLevel`.
* `KnotFloer.SurgeryFormula.twistLevel_eq_iff`: the crossings with a level off the slots.
* `KnotFloer.SurgeryFormula.twistLevel_eq_turnLevel_iff`: the crossings with the first curve.
* `KnotFloer.SurgeryFormula.existsUnique_twistDescent`: one crossing for each value in the range.
-/

open Set Real
open scoped Real ContDiff

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- The level of the strand `j` of the first curve above its base: from the slot `j` to the slot
`j - n` inside `5 / 8 < θ < 3 / 4`. -/
def turnLevel (q : ℕ) (n : ℤ) (ε : ℝ) (j : ℤ) (θ : ℝ) : ℝ :=
  slotLevel q ε j - (slotLevel q ε j - slotLevel q ε (j - n)) * smoothStep (5 / 8) (3 / 4) θ

/-- The descent of the second curve: `a` and a half turns left of the middle, the rest of `m`
right of it. -/
def twistDescent (m a : ℕ) (θ : ℝ) : ℝ :=
  π * (2 * a + 1) * smoothStep (-(1 / 2)) (-(1 / 4)) θ +
    π * (2 * m - 2 * a - 1) * smoothStep (1 / 4) (1 / 2) θ

/-- The level of the strand `j` of the second curve at the base `b`. -/
def twistLevel (q : ℕ) (n : ℤ) (m a : ℕ) (ε b : ℝ) (j : ℤ) (θ : ℝ) : ℝ :=
  b + turnLevel q n ε j θ - twistDescent m a θ

variable {q : ℕ} {n : ℤ} {m a : ℕ} {ε b : ℝ} {j : ℤ} {θ : ℝ}

/-- The levels of the first curve are smooth. -/
theorem contDiff_turnLevel : ContDiff ℝ ∞ (turnLevel q n ε j) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_smoothStep _ _))

/-- The descent is smooth. -/
theorem contDiff_twistDescent : ContDiff ℝ ∞ (twistDescent m a) :=
  (contDiff_const.mul (contDiff_smoothStep _ _)).add (contDiff_const.mul (contDiff_smoothStep _ _))

/-- The levels of the second curve are smooth. -/
theorem contDiff_twistLevel : ContDiff ℝ ∞ (twistLevel q n m a ε b j) :=
  (contDiff_const.add contDiff_turnLevel).sub contDiff_twistDescent

/-- Before the zone of the turns a strand stays in its first slot. -/
theorem turnLevel_of_le (h : θ ≤ 5 / 8) : turnLevel q n ε j θ = slotLevel q ε j := by
  rw [turnLevel, smoothStep_of_le (by norm_num) h, mul_zero, sub_zero]

/-- After it in its last slot. -/
theorem turnLevel_of_ge (h : 3 / 4 ≤ θ) : turnLevel q n ε j θ = slotLevel q ε (j - n) := by
  rw [turnLevel, smoothStep_of_ge (by norm_num) h]
  ring

/-- Strands of several turns apart. -/
theorem turnLevel_add_mul (hq : 0 < q) (j k : ℤ) (θ : ℝ) :
    turnLevel q n ε (j + k * q) θ = turnLevel q n ε j θ + k * (2 * π) := by
  simp only [turnLevel, show j + k * q - n = j - n + k * q by ring, slotLevel_add_mul hq]
  ring

/-- A strand stays between its two slots. -/
theorem turnLevel_mem_uIcc :
    turnLevel q n ε j θ ∈ uIcc (slotLevel q ε j) (slotLevel q ε (j - n)) := by
  have h0 : 0 ≤ smoothStep (5 / 8) (3 / 4) θ := smoothTransition.nonneg _
  have h1 : smoothStep (5 / 8) (3 / 4) θ ≤ 1 := smoothTransition.le_one _
  rw [turnLevel, mem_uIcc]
  rcases le_total (slotLevel q ε j) (slotLevel q ε (j - n)) with h | h
  · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · exact Or.inr ⟨by nlinarith, by nlinarith⟩

/-- Different slots are at least `ε` apart. -/
theorem slotLevel_add_le (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) {i j : ℤ} (hij : i < j) :
    slotLevel q ε i + ε ≤ slotLevel q ε j := by
  refine le_trans ?_ ((strictMono_slotLevel hq hε hεq).monotone (show i + 1 ≤ j by omega))
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have h0 := Int.emod_nonneg i hqz.ne'
  have h1 := Int.emod_lt_of_pos i hqz
  have e := Int.mul_ediv_add_emod i (q : ℤ)
  rcases (show i % q + 1 < q ∨ i % q + 1 = q by omega) with h | h
  · obtain ⟨hd, hm⟩ := (Int.ediv_emod_unique hqz).2
      ⟨show i % q + 1 + q * (i / q) = i + 1 by omega, by omega, h⟩
    rw [slotLevel, slotLevel, hd, hm]
    push_cast
    linarith
  · rw [show i + 1 = 0 + (i / q + 1) * q by rw [add_mul, mul_comm (i / q)]; omega,
      slotLevel_add_mul hq, slotLevel]
    simp only [slotLevel, Int.zero_ediv, Int.zero_emod, Int.cast_zero, mul_zero, add_zero, zero_add]
    have hq' : ((i % q : ℤ) : ℝ) = q - 1 := by
      have : ((i % q : ℤ) : ℝ) + 1 = q := by exact_mod_cast h
      linarith
    rw [hq']
    push_cast
    linarith

/-- Different strands of the first curve are at least `ε` apart at every height. -/
theorem turnLevel_add_le (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) {i j : ℤ} (hij : i < j) :
    turnLevel q n ε i θ + ε ≤ turnLevel q n ε j θ := by
  have hi := slotLevel_add_le hq hε hεq hij
  have hi' := slotLevel_add_le hq hε hεq (sub_lt_sub_right hij n)
  have h0 : 0 ≤ smoothStep (5 / 8) (3 / 4) θ := smoothTransition.nonneg _
  have h1 : smoothStep (5 / 8) (3 / 4) θ ≤ 1 := smoothTransition.le_one _
  simp only [turnLevel]
  nlinarith

/-- A translate by less than `ε` of a strand is no strand at the same height. -/
theorem turnLevel_add_ne (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) {c : ℝ} (hc : c ≠ 0)
    (hc' : |c| < ε) (i j : ℤ) (θ : ℝ) : turnLevel q n ε j θ + c ≠ turnLevel q n ε i θ := by
  intro e
  obtain ⟨h1, h2⟩ := abs_lt.1 hc'
  rcases lt_trichotomy i j with h | h | h
  · have := turnLevel_add_le (n := n) (θ := θ) hq hε hεq h
    linarith
  · exact hc (by rw [h] at e; linarith)
  · have := turnLevel_add_le (n := n) (θ := θ) hq hε hεq h
    linarith

/-- **The strands of the first curve.** -/
theorem isBandStrands_turnLevel (hq : 0 < q) (hn : IsCoprime (q : ℤ) n) (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) (b : ℝ) :
    IsBandStrands q n ε b fun j θ => b + turnLevel q n ε j θ where
  pos := hq
  coprime := hn
  contDiff _ := contDiff_const.add contDiff_turnLevel
  add_q j θ := by simpa [add_assoc] using turnLevel_add_mul (n := n) (ε := ε) hq j 1 θ
  strictMono θ i j hij := by
    have := turnLevel_add_le (n := n) (θ := θ) hq hε hεq hij
    simp only
    linarith
  left _ _ h := by rw [turnLevel_of_le (h.trans (by norm_num))]
  right _ _ h := by rw [turnLevel_of_ge h]

/-- Left of the band the descent has not begun. -/
theorem twistDescent_of_le (h : θ ≤ -(1 / 2)) : twistDescent m a θ = 0 := by
  rw [twistDescent, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- In the middle it is `a` and a half turns. -/
theorem twistDescent_middle (h : θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    twistDescent m a θ = π * (2 * a + 1) := by
  rw [twistDescent, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  ring

/-- Right of it it is `m` turns. -/
theorem twistDescent_of_ge (h : 1 / 2 ≤ θ) : twistDescent m a θ = m * (2 * π) := by
  rw [twistDescent, smoothStep_of_ge (by norm_num) (by linarith : (-(1 / 4) : ℝ) ≤ θ),
    smoothStep_of_ge (by norm_num) h]
  ring

/-- The second part of the descent is positive. -/
theorem two_mul_sub_pos (ha : a < m) : 0 < π * (2 * m - 2 * a - 1) := by
  have : (a : ℝ) + 1 ≤ m := by exact_mod_cast ha
  exact mul_pos Real.pi_pos (by linarith)

/-- The descent increases. -/
theorem monotone_twistDescent (ha : a < m) : Monotone (twistDescent m a) := fun x y h =>
  add_le_add (mul_le_mul_of_nonneg_left (monotone_smoothStep (by norm_num) h)
    (mul_nonneg Real.pi_pos.le (by positivity)))
    (mul_le_mul_of_nonneg_left (monotone_smoothStep (by norm_num) h) (two_mul_sub_pos ha).le)

/-- In its two zones the descent is steep. -/
theorem deriv_twistDescent_pos (ha : a < m)
    (hθ : θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo (1 / 4 : ℝ) (1 / 2)) :
    0 < deriv (twistDescent m a) θ := by
  have hd : ∀ lo hi : ℝ, HasDerivAt (smoothStep lo hi) (deriv (smoothStep lo hi) θ) θ :=
    fun lo hi => ((contDiff_smoothStep lo hi).differentiable (by simp) θ).hasDerivAt
  have e : deriv (twistDescent m a) θ =
      π * (2 * a + 1) * deriv (smoothStep (-(1 / 2)) (-(1 / 4))) θ +
        π * (2 * m - 2 * a - 1) * deriv (smoothStep (1 / 4) (1 / 2)) θ :=
    (((hd _ _).const_mul _).add ((hd _ _).const_mul _)).deriv
  have hA : 0 < π * (2 * (a : ℝ) + 1) := mul_pos Real.pi_pos (by positivity)
  have hB := two_mul_sub_pos ha
  rw [e]
  rcases hθ with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos hA (deriv_smoothStep_pos h.1 h.2))
      (mul_nonneg hB.le (monotone_smoothStep (by norm_num)).deriv_nonneg)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hA.le (monotone_smoothStep (by norm_num)).deriv_nonneg)
      (mul_pos hB (deriv_smoothStep_pos h.1 h.2))

/-- A value inside the range is taken left of the middle if it is below the middle one and right of
the middle if it is above it. -/
theorem twistDescent_side (ha : a < m) {v : ℝ} (hv : v ∈ Ioo 0 ((m : ℝ) * (2 * π)))
    (h : twistDescent m a θ = v) :
    (v < π * (2 * a + 1) → θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4))) ∧
      (π * (2 * a + 1) < v → θ ∈ Ioo (1 / 4 : ℝ) (1 / 2)) := by
  have hl : -(1 / 2) < θ := not_le.1 fun h' => hv.1.ne' (h ▸ twistDescent_of_le h')
  have hr : θ < 1 / 2 := not_le.1 fun h' => hv.2.ne (h ▸ twistDescent_of_ge h')
  have hmono := monotone_twistDescent ha
  refine ⟨fun hlt => ⟨hl, not_le.1 fun h' => hlt.not_ge ?_⟩,
    fun hlt => ⟨not_le.1 fun h' => hlt.not_ge ?_, hr⟩⟩
  · rw [← h, ← twistDescent_middle (m := m) (a := a) (θ := -(1 / 4)) ⟨le_rfl, by norm_num⟩]
    exact hmono h'
  · rw [← h, ← twistDescent_middle (m := m) (a := a) (θ := 1 / 4) ⟨by norm_num, le_rfl⟩]
    exact hmono h'

/-- **A value inside the range other than the middle one is taken once.** -/
theorem existsUnique_twistDescent (ha : a < m) {v : ℝ} (hv : v ∈ Ioo 0 ((m : ℝ) * (2 * π)))
    (hv' : v ≠ π * (2 * a + 1)) :
    ∃! θ, θ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ twistDescent m a θ = v := by
  have hI := intermediate_value_Ioo (show (-(1 / 2) : ℝ) ≤ 1 / 2 by norm_num)
    (contDiff_twistDescent (m := m) (a := a)).continuous.continuousOn
  rw [twistDescent_of_le le_rfl, twistDescent_of_ge le_rfl] at hI
  obtain ⟨θ, hθ, he⟩ := hI hv
  refine ⟨θ, ⟨hθ, he⟩, fun u hu => ?_⟩
  have hstrict : ∀ lo hi : ℝ, (lo = -(1 / 2) ∧ hi = -(1 / 4)) ∨ (lo = 1 / 4 ∧ hi = 1 / 2) →
      StrictMonoOn (twistDescent m a) (Icc lo hi) := fun lo hi hlh =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_twistDescent.continuous.continuousOn
      fun w hw => by
        rw [interior_Icc] at hw
        refine deriv_twistDescent_pos ha ?_
        rcases hlh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inl hw, Or.inr hw]
  obtain ⟨hu1, hu2⟩ := twistDescent_side ha hv hu.2
  obtain ⟨ht1, ht2⟩ := twistDescent_side ha hv he
  rcases lt_or_gt_of_ne hv' with h | h
  · exact (hstrict _ _ (Or.inl ⟨rfl, rfl⟩)).injOn (Ioo_subset_Icc_self (hu1 h))
      (Ioo_subset_Icc_self (ht1 h)) (hu.2.trans he.symm)
  · exact (hstrict _ _ (Or.inr ⟨rfl, rfl⟩)).injOn (Ioo_subset_Icc_self (hu2 h))
      (Ioo_subset_Icc_self (ht2 h)) (hu.2.trans he.symm)

/-- Right of the descent the second curve is a translate of the first. -/
theorem twistLevel_of_ge (hq : 0 < q) (h : 1 / 2 ≤ θ) :
    twistLevel q n m a ε b j θ = b + turnLevel q n ε (j - m * q) θ := by
  rw [twistLevel, twistDescent_of_ge h, show j - (m : ℤ) * q = j + (-(m : ℤ)) * q by ring,
    turnLevel_add_mul hq]
  push_cast
  ring

/-- At the middle a strand is `a` and a half turns below its slot. -/
theorem twistLevel_middle (h : θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) :
    twistLevel q n m a ε b j θ = b + slotLevel q ε j - π * (2 * a + 1) := by
  rw [twistLevel, twistDescent_middle h, turnLevel_of_le (h.2.trans (by norm_num))]

/-- **The strands of the second curve**, of slope `(n + q m) / q`. -/
theorem isBandStrands_twistLevel (hq : 0 < q) (hn : IsCoprime (q : ℤ) n) (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) (m a : ℕ) (b : ℝ) :
    IsBandStrands q (n + q * m) ε b (twistLevel q n m a ε b) where
  pos := hq
  coprime := hn.add_mul_left_right m
  contDiff _ := contDiff_twistLevel
  add_q j θ := by
    have := turnLevel_add_mul (n := n) (ε := ε) hq j 1 θ
    simp only [one_mul, Int.cast_one] at this
    rw [twistLevel, twistLevel, this]
    ring
  strictMono θ i j hij := by
    have := turnLevel_add_le (n := n) (θ := θ) hq hε hεq hij
    simp only [twistLevel]
    linarith
  left _ _ h := by
    rw [twistLevel, turnLevel_of_le (h.trans (by norm_num)),
      twistDescent_of_le (h.trans (by norm_num)), sub_zero]
  right j θ h := by
    rw [twistLevel_of_ge hq ((by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans h), turnLevel_of_ge h,
      show j - (m : ℤ) * q - n = j - (n + q * m) by ring]

section Crossings

variable {x : ℝ} (hx : ∀ (i k : ℤ), x ≠ b + slotLevel q ε i + k * π)

include hx

/-- A level off the slots is crossed by the first curve inside the zone of the turns. -/
theorem mem_Ioo_of_turnLevel_eq (h : b + turnLevel q n ε j θ = x) :
    θ ∈ Ioo (5 / 8 : ℝ) (3 / 4) := by
  refine ⟨not_le.1 fun h' => hx j 0 ?_, not_le.1 fun h' => hx (j - n) 0 ?_⟩
  · rw [← h, turnLevel_of_le h']
    simp
  · rw [← h, turnLevel_of_ge h']
    simp

/-- **The crossings of the second curve with a level off the slots**: those in the descent and
those of the translated first curve. -/
theorem twistLevel_eq_iff (hq : 0 < q) :
    twistLevel q n m a ε b j θ = x ↔
      (θ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ twistDescent m a θ = b + slotLevel q ε j - x) ∨
        (θ ∈ Ioo (5 / 8 : ℝ) (3 / 4) ∧ b + turnLevel q n ε (j - m * q) θ = x) := by
  constructor
  · intro h
    rcases lt_or_ge θ (1 / 2) with h2 | h2
    · refine Or.inl ⟨⟨not_le.1 fun h' => hx j 0 ?_, h2⟩, ?_⟩
      · rw [← h, twistLevel, twistDescent_of_le h', turnLevel_of_le (by linarith)]
        simp
      · rw [← h, twistLevel, turnLevel_of_le (by linarith)]
        ring
    · rw [twistLevel_of_ge hq h2] at h
      exact Or.inr ⟨mem_Ioo_of_turnLevel_eq hx h, h⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [twistLevel, turnLevel_of_le (by linarith [h1.2]), h2]
      ring
    · rw [twistLevel_of_ge hq (by linarith [h1.1]), h2]

/-- The first curve crosses such a level steeply. -/
theorem deriv_turnLevel_ne_zero (h : b + turnLevel q n ε j θ = x) :
    deriv (turnLevel q n ε j) θ ≠ 0 := by
  have hne : slotLevel q ε j - slotLevel q ε (j - n) ≠ 0 := by
    intro e
    refine hx j 0 ?_
    rw [← h, turnLevel, e]
    simp
  have hθ := mem_Ioo_of_turnLevel_eq hx h
  have e : deriv (turnLevel q n ε j) θ = -((slotLevel q ε j - slotLevel q ε (j - n)) *
      deriv (smoothStep (5 / 8) (3 / 4)) θ) :=
    ((((contDiff_smoothStep _ _).differentiable (by simp) θ).hasDerivAt.const_mul _).const_sub
      _).deriv
  rw [e]
  exact neg_ne_zero.2 (mul_ne_zero hne (deriv_smoothStep_pos hθ.1 hθ.2).ne')

/-- So does the second. -/
theorem deriv_twistLevel_ne_zero (hq : 0 < q) (ha : a < m)
    (h : twistLevel q n m a ε b j θ = x) : deriv (twistLevel q n m a ε b j) θ ≠ 0 := by
  rcases (twistLevel_eq_iff hx hq).1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hz : θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo (1 / 4 : ℝ) (1 / 2) := by
      by_contra hc
      simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hc
      have hmid : θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4) :=
        ⟨hc.1 h1.1, not_lt.1 fun h' => (hc.2 h').not_gt h1.2⟩
      rw [twistDescent_middle hmid] at h2
      refine hx j (-(2 * a + 1)) ?_
      push_cast
      linarith
    have hev : twistLevel q n m a ε b j =ᶠ[nhds θ]
        fun u => b + slotLevel q ε j - twistDescent m a u := by
      filter_upwards [Iio_mem_nhds h1.2] with u hu
      rw [twistLevel, turnLevel_of_le (by linarith [mem_Iio.1 hu])]
    rw [hev.deriv_eq, deriv_const_sub]
    exact neg_ne_zero.2 (deriv_twistDescent_pos ha hz).ne'
  · have hev : twistLevel q n m a ε b j =ᶠ[nhds θ]
        fun u => b + turnLevel q n ε (j - m * q) u := by
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < θ by linarith [h1.1])] with u hu
      rw [twistLevel_of_ge hq (mem_Ioi.1 hu).le]
    rw [hev.deriv_eq, deriv_const_add]
    exact deriv_turnLevel_ne_zero hx h2

end Crossings

/-- Slots differ from whole turns by less than `ε q`, so not by nearly a half turn. -/
theorem slotLevel_sub_ne_odd (hq : 0 < q) (hε : 0 < ε) {c : ℝ} (hc : |c| + ε * q < π) (i j : ℤ)
    (k : ℤ) : c + slotLevel q ε j - slotLevel q ε i ≠ π * (2 * k + 1) := by
  intro e
  obtain ⟨hi1, hi2⟩ := slotLevel_mem hq hε i
  obtain ⟨hj1, hj2⟩ := slotLevel_mem hq hε j
  obtain ⟨hc1, hc2⟩ := abs_lt.1 (show |c| < π - ε * q by linarith)
  have hl : (-1 : ℝ) < ((j / q - i / q - k : ℤ) : ℝ) := by
    push_cast
    nlinarith [Real.pi_pos]
  have hu : ((j / q - i / q - k : ℤ) : ℝ) < 1 := by
    push_cast
    nlinarith [Real.pi_pos]
  have h1 : (-1 : ℤ) < j / q - i / q - k := by exact_mod_cast hl
  have h2 : j / q - i / q - k < 1 := by exact_mod_cast hu
  have h0 : ((j / q - i / q - k : ℤ) : ℝ) = 0 := by
    exact_mod_cast (show j / q - i / q - k = 0 by omega)
  push_cast at h0
  nlinarith [Real.pi_pos]

/-- **The second curve, translated by a small `c`, meets the first only inside the descent.** -/
theorem twistLevel_eq_turnLevel_iff (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) {c : ℝ}
    (hc : c ≠ 0) (hc' : |c| < ε) (i : ℤ) :
    twistLevel q n m a ε (b + c) j θ = b + turnLevel q n ε i θ ↔
      θ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
        twistDescent m a θ = c + slotLevel q ε j - slotLevel q ε i := by
  constructor
  · intro h
    rcases lt_or_ge θ (1 / 2) with h2 | h2
    · refine ⟨⟨not_le.1 fun h' => ?_, h2⟩, ?_⟩
      · rw [twistLevel, twistDescent_of_le h'] at h
        exact turnLevel_add_ne hq hε hεq hc hc' i j θ (by linarith)
      · rw [twistLevel, turnLevel_of_le (by linarith), turnLevel_of_le (by linarith)] at h
        linarith
    · rw [twistLevel_of_ge hq h2] at h
      exact absurd (by linarith) (turnLevel_add_ne (n := n) hq hε hεq hc hc' i (j - m * q) θ)
  · rintro ⟨h1, h2⟩
    rw [twistLevel, turnLevel_of_le (by linarith [h1.2]), turnLevel_of_le (by linarith [h1.2]), h2]
    ring

/-- The two curves are transverse where they meet. -/
theorem deriv_twistLevel_ne_deriv_turnLevel (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)
    (ha : a < m) {c : ℝ} (hc : c ≠ 0) (hc' : |c| < ε) (hcπ : |c| + ε * q < π) (i : ℤ)
    (h : twistLevel q n m a ε (b + c) j θ = b + turnLevel q n ε i θ) :
    deriv (twistLevel q n m a ε (b + c) j) θ ≠ deriv (fun u => b + turnLevel q n ε i u) θ := by
  obtain ⟨h1, h2⟩ := (twistLevel_eq_turnLevel_iff hq hε hεq hc hc' i).1 h
  have hz : θ ∈ Ioo (-(1 / 2) : ℝ) (-(1 / 4)) ∪ Ioo (1 / 4 : ℝ) (1 / 2) := by
    by_contra hn
    simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at hn
    rw [twistDescent_middle ⟨hn.1 h1.1, not_lt.1 fun h' => (hn.2 h').not_gt h1.2⟩] at h2
    exact slotLevel_sub_ne_odd hq hε hcπ i j a (by push_cast; linarith)
  have hev : ∀ k, turnLevel q n ε k =ᶠ[nhds θ] fun _ => slotLevel q ε k := fun k => by
    filter_upwards [Iio_mem_nhds (show θ < 5 / 8 by linarith [h1.2])] with u hu
    exact turnLevel_of_le (le_of_lt hu)
  have e1 : twistLevel q n m a ε (b + c) j =ᶠ[nhds θ]
      fun u => b + c + slotLevel q ε j - twistDescent m a u := by
    filter_upwards [hev j] with u hu
    rw [twistLevel, hu]
  rw [e1.deriv_eq, deriv_const_sub, deriv_const_add, (hev i).deriv_eq, deriv_const]
  exact neg_ne_zero.2 (deriv_twistDescent_pos ha hz).ne'

/-- **The strands of the second curve over a level**: those in a window of `m q`. -/
theorem exists_descent_window (hq : 0 < q) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (m : ℕ) {x : ℝ}
    (hx : ∀ i, x ≠ b + slotLevel q ε i) :
    ∃ j₀ : ℤ, ∀ j, b + slotLevel q ε j - x ∈ Ioo 0 ((m : ℝ) * (2 * π)) ↔
      j ∈ Ico j₀ (j₀ + m * q) := by
  have hm := strictMono_slotLevel hq hε hεq
  have hshift : ∀ j k : ℤ, slotLevel q ε (j + k * q) = slotLevel q ε j + k * (2 * π) :=
    slotLevel_add_mul hq ε
  have hzero : slotLevel q ε 0 = 0 := by simp [slotLevel]
  obtain ⟨k₁, hk₁⟩ := exists_int_gt ((x - b) / (2 * π))
  have hk₁' := (div_lt_iff₀ Real.two_pi_pos).1 hk₁
  obtain ⟨k₀, hk₀⟩ := exists_int_lt ((x - b) / (2 * π))
  have hk₀' := (lt_div_iff₀ Real.two_pi_pos).1 hk₀
  have hex : ∃ j, x < b + slotLevel q ε j :=
    ⟨0 + k₁ * q, by rw [hshift, hzero]; linarith⟩
  obtain ⟨j₀, hj₀, hmin⟩ := Int.exists_least_of_bdd (P := fun j => x < b + slotLevel q ε j)
    ⟨0 + k₀ * q, fun z hz => not_lt.1 fun hlt => by
      have := hm hlt
      rw [hshift, hzero] at this
      linarith⟩ hex
  have hiff : ∀ j, x < b + slotLevel q ε j ↔ j₀ ≤ j := fun j =>
    ⟨hmin j, fun h => hj₀.trans_le (by linarith [hm.monotone h])⟩
  refine ⟨j₀, fun j => ?_⟩
  have e : b + slotLevel q ε j - x < (m : ℝ) * (2 * π) ↔ j < j₀ + m * q := by
    have e1 := hiff (j + (-(m : ℤ)) * q)
    rw [hshift] at e1
    push_cast at e1
    have e2 : x ≠ b + slotLevel q ε (j + (-(m : ℤ)) * q) := hx _
    rw [hshift] at e2
    push_cast at e2
    constructor
    · intro h
      by_contra! hge
      linarith [e1.2 (by linarith)]
    · intro h
      by_contra! hge
      rcases hge.eq_or_lt with h' | h'
      · exact e2 (by linarith)
      · linarith [e1.1 (by linarith)]
  simp only [mem_Ioo, mem_Ico, sub_pos, hiff, e]

end KnotFloer.SurgeryFormula

end
