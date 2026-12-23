/-
Lemmas only: the height and level functions of one square of a rounded surface of squares.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.Profile

/-!
# The model of one square

A square of side three is described by the four distances `y k` from its sides, opposite ones
adding up to three, and by the height `z`.  A side may be inner (`A k`) with a bend `ε k` in
`{-1, 0, 1}`: the square across it lies at the height `ε k` times the distance past the side.

The *sheet height* vanishes on the square bent over with a rounded edge at its inner sides.  The
*sheet level* is positive on the square one step inside its outer sides, with rounded corners, and
both are the same seen from the square across an inner side, where this is used.

## Main results

* `FloerLinks.GrigsbyNi.sheetLevel_eq`: the level near a corner.
* `FloerLinks.GrigsbyNi.sheetLevel_eq_side`, `sheetHeight_eq_side`: the functions near a side.
* `FloerLinks.GrigsbyNi.sheetHeight_across`: the height is the same seen from across.
* `FloerLinks.GrigsbyNi.mem_or_across`: the band where the functions matter is covered.
-/

noncomputable section

open Set
open scoped ContDiff

namespace FloerLinks.GrigsbyNi

/-- The profile of a bend: `-t` for negative `t` and zero for positive, rounded. -/
def bendProfile (δ t : ℝ) : ℝ := (roundAbs δ t - t) / 2

/-- The weight of the near half of a side of length three. -/
def halfWeight (δ a : ℝ) : ℝ := (1 - roundSlope ((a - 3 / 2) / δ)) / 2

/-- The identity near zero, cut off at one quarter. -/
def levelCap (s : ℝ) : ℝ := roundMin (1 / 16) s (1 / 4)

/-- The level at a corner with the sides `A` and `B` inner or not. -/
def cornerValue (δ : ℝ) (A B : Bool) (p q : ℝ) : ℝ :=
  bif A then (bif B then roundMax δ p q else p) else bif B then q else roundMin δ p q

/-- The height of the bent square. -/
def sheetHeight (δ : ℝ) (A : Fin 4 → Bool) (ε y : Fin 4 → ℝ) (z : ℝ) : ℝ :=
  z - ∑ k, bif A k then ε k * bendProfile δ (y k - ε k * z) else 0

/-- The level of the shrunk square. -/
def sheetLevel (δ : ℝ) (A : Fin 4 → Bool) (y : Fin 4 → ℝ) : ℝ :=
  ∑ k, halfWeight δ (y (k + 3)) * halfWeight δ (y k) *
    levelCap (cornerValue δ (A k) (A (k + 3)) (y (k + 3) - 1) (y k - 1))

variable {δ : ℝ}

/-- A bend is flat from the width on. -/
theorem bendProfile_of_le (hδ : 0 < δ) {t : ℝ} (h : δ ≤ t) : bendProfile δ t = 0 := by
  rw [bendProfile, roundAbs_of_le hδ h, sub_self, zero_div]

/-- A bend is straight up to minus the width. -/
theorem bendProfile_of_le_neg (hδ : 0 < δ) {t : ℝ} (h : t ≤ -δ) : bendProfile δ t = -t := by
  rw [bendProfile, roundAbs_of_le_neg hδ h]
  ring

/-- A bend seen backwards. -/
theorem bendProfile_neg (δ t : ℝ) : bendProfile δ (-t) = bendProfile δ t + t := by
  rw [bendProfile, bendProfile, roundAbs_neg]
  ring

/-- The bounds of a bend. -/
theorem bendProfile_bounds (hδ : 0 < δ) (t : ℝ) :
    0 ≤ bendProfile δ t ∧ 0 ≤ bendProfile δ t + t ∧ bendProfile δ t ≤ |t| + δ := by
  have h₁ := abs_le.1 (abs_le_roundAbs hδ t)
  have h₂ := roundAbs_le hδ t
  have h₃ := neg_abs_le t
  rw [bendProfile]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- A bend is smooth. -/
theorem contDiff_bendProfile (δ : ℝ) : ContDiff ℝ ∞ (bendProfile δ) :=
  ((contDiff_roundAbs δ).sub contDiff_id).div_const 2

/-- The weights of the two halves add up to one. -/
theorem halfWeight_add (δ a : ℝ) : halfWeight δ a + halfWeight δ (3 - a) = 1 := by
  rw [halfWeight, halfWeight, show (3 - a - 3 / 2) / δ = -((a - 3 / 2) / δ) by ring,
    roundSlope_neg]
  ring

/-- Well past the middle the weight is zero. -/
theorem halfWeight_of_le (hδ : 0 < δ) {a : ℝ} (h : 3 / 2 + δ ≤ a) : halfWeight δ a = 0 := by
  rw [halfWeight, roundSlope_of_one_le ((one_le_div hδ).2 (by linarith)), sub_self, zero_div]

/-- The weight is smooth. -/
theorem contDiff_halfWeight (δ : ℝ) : ContDiff ℝ ∞ (halfWeight δ) :=
  (contDiff_const.sub (contDiff_roundSlope.comp
    ((contDiff_id.sub contDiff_const).div_const δ))).div_const 2

/-- The cap is smooth. -/
theorem contDiff_levelCap : ContDiff ℝ ∞ levelCap :=
  (contDiff_roundMin _).comp (contDiff_id.prodMk contDiff_const)

/-- Low levels are kept. -/
theorem levelCap_of_le {s : ℝ} (h : s ≤ 3 / 16) : levelCap s = s := by
  rw [levelCap, roundMin_comm, roundMin_of_add_le (by norm_num) (by linarith)]

/-- High levels are capped. -/
theorem levelCap_of_ge {s : ℝ} (h : 5 / 16 ≤ s) : levelCap s = 1 / 4 :=
  roundMin_of_add_le (by norm_num) (by linarith)

/-- The cap is monotone. -/
theorem levelCap_mono {s t : ℝ} (h : s ≤ t) : levelCap s ≤ levelCap t :=
  roundMin_mono (by norm_num) h le_rfl

/-- The cap lowers. -/
theorem levelCap_le (s : ℝ) : levelCap s ≤ s :=
  (roundMin_le (by norm_num) _ _).trans (min_le_left _ _)

/-- A capped value zero comes from zero. -/
theorem eq_zero_of_levelCap_eq_zero {s : ℝ} (h : levelCap s = 0) : s = 0 := by
  rcases le_total s (3 / 16) with hs | hs
  · rwa [levelCap_of_le hs] at h
  · have := levelCap_mono hs
    rw [levelCap_of_le le_rfl, h] at this
    norm_num at this

/-- Exchanging the sides of a corner. -/
theorem cornerValue_comm (δ : ℝ) (A B : Bool) (p q : ℝ) :
    cornerValue δ A B p q = cornerValue δ B A q p := by
  cases A <;> cases B <;> simp [cornerValue, roundMax_comm δ p q, roundMin_comm δ p q]

/-- The level of a corner is monotone. -/
theorem cornerValue_mono (hδ : 0 < δ) (A B : Bool) {p q p' q' : ℝ} (hp : p ≤ p') (hq : q ≤ q') :
    cornerValue δ A B p q ≤ cornerValue δ A B p' q' := by
  cases A <;> cases B <;>
    simp [cornerValue, roundMax_mono hδ hp hq, roundMin_mono hδ hp hq, hp, hq]

/-- The level of a corner moves with its point along the diagonal. -/
theorem cornerValue_add (δ : ℝ) (A B : Bool) (p q s : ℝ) :
    cornerValue δ A B (p + s) (q + s) = cornerValue δ A B p q + s := by
  cases A <;> cases B <;> simp [cornerValue, roundMax_add, roundMin_add]

/-- The bounds of the level of a corner. -/
theorem cornerValue_bounds (hδ : 0 < δ) (A B : Bool) (p q : ℝ) :
    cornerValue δ A B p q ≤ max p q + δ ∧ min p q - δ ≤ cornerValue δ A B p q := by
  have h₁ := roundMax_le hδ p q
  have h₂ := (roundMin_le hδ p q).trans min_le_max
  have h₃ := le_roundMin hδ p q
  have h₄ := (min_le_max (a := p) (b := q)).trans (le_roundMax hδ p q)
  have h₅ := le_max_left p q
  have h₆ := le_max_right p q
  have h₇ := min_le_left p q
  have h₈ := min_le_right p q
  cases A <;> cases B <;> simp only [cornerValue, cond_true, cond_false] <;>
    constructor <;> linarith

/-- Far from one outer side the corner sees only the other. -/
theorem cornerValue_true_of_add_le (hδ : 0 < δ) (B : Bool) {p q : ℝ} (h : q + δ ≤ p) :
    cornerValue δ true B p q = p := by
  cases B <;> simp [cornerValue, roundMax_of_add_le hδ h]

/-- Near an outer side the level is low. -/
theorem cornerValue_false_le (hδ : 0 < δ) (B : Bool) (p q : ℝ) :
    cornerValue δ false B p q ≤ q := by
  cases B <;> simp [cornerValue, (roundMin_le hδ p q).trans (min_le_right _ _)]

/-- In the middle of a side the capped level depends only on whether it is inner and on the
distance from it. -/
theorem levelCap_cornerValue_middle (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (A B : Bool) {p q : ℝ}
    (hp : 15 / 32 ≤ p) :
    levelCap (cornerValue δ A B p q) = bif A then 1 / 4 else levelCap q := by
  cases A <;> cases B <;> simp only [cornerValue, cond_true, cond_false]
  · rcases le_or_gt (q + δ) p with h | h
    · rw [roundMin_of_add_le hδ h]
    · have := le_roundMin hδ p q
      rw [levelCap_of_ge (by rcases min_choice p q with e | e <;> rw [e] at this <;> linarith),
        levelCap_of_ge (by linarith)]
  · exact levelCap_of_ge (by linarith)
  · exact levelCap_of_ge (by linarith [(le_max_left p q).trans (le_roundMax hδ p q)])

/-- The distances from the sides of a square of side three. -/
def IsSideDistances (y : Fin 4 → ℝ) : Prop := ∀ k, y (k + 2) = 3 - y k

/-- The indices of the sides around a corner. -/
theorem fin_four_add (k : Fin 4) : k + 1 + 3 = k ∧ k + 2 + 3 = k + 1 ∧ k + 3 + 3 = k + 2 ∧
    k + 3 + 1 = k ∧ k + 1 + 1 = k + 2 ∧ k + 2 + 2 = k ∧ k + 1 + 2 = k + 3 ∧ k + 3 + 2 = k + 1 := by
  fin_cases k <;> decide

/-- The four indices around one of them. -/
theorem fin_four_cases : ∀ k i : Fin 4, i = k ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 := by decide

/-- The sum over the corners, from one of them. -/
theorem sum_fin_four (f : Fin 4 → ℝ) (k : Fin 4) :
    ∑ i, f i = f k + f (k + 1) + f (k + 2) + f (k + 3) := by
  fin_cases k <;> simp [Fin.sum_univ_four, show (3 : Fin 4) + 1 = 0 from rfl,
    show (3 : Fin 4) + 2 = 1 from rfl, show (3 : Fin 4) + 3 = 2 from rfl,
    show (2 : Fin 4) + 2 = 0 from rfl, show (2 : Fin 4) + 3 = 1 from rfl,
    show (1 : Fin 4) + 3 = 0 from rfl] <;> ring

variable {A : Fin 4 → Bool} {ε y : Fin 4 → ℝ} {z : ℝ}

/-- The other distances from the ones at a corner. -/
theorem IsSideDistances.around (hy : IsSideDistances y) (k : Fin 4) :
    y (k + 1) = 3 - y (k + 3) ∧ y (k + 2) = 3 - y k := by
  refine ⟨?_, hy k⟩
  have := hy (k + 3)
  rwa [(fin_four_add k).2.2.2.2.2.2.2] at this

/-- **The level near a corner.** -/
theorem sheetLevel_eq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hy : IsSideDistances y) {k : Fin 4}
    (ha : y (k + 3) ≤ 3 / 2) (hb : y k ≤ 3 / 2) :
    sheetLevel δ A y = levelCap (cornerValue δ (A k) (A (k + 3)) (y (k + 3) - 1) (y k - 1)) := by
  set a := y (k + 3)
  set b := y k
  set V := levelCap (cornerValue δ (A k) (A (k + 3)) (a - 1) (b - 1))
  obtain ⟨e₁, e₂, e₃, -, -, -, -, -⟩ := fin_four_add k
  obtain ⟨h₁, h₂⟩ := hy.around k
  rw [sheetLevel, sum_fin_four _ k, e₁, e₂, e₃, h₁, h₂]
  have hmid : ∀ {c : ℝ}, halfWeight δ (3 - c) ≠ 0 → 15 / 32 ≤ c - 1 := fun {c} hc => by
    by_contra hlt
    exact hc (halfWeight_of_le hδ (by linarith))
  have hmid' : ∀ {c : ℝ}, c ≤ 3 / 2 → halfWeight δ (3 - c) ≠ 0 → 15 / 32 ≤ 3 - c - 1 :=
    fun {c} hc _ => by linarith
  have c₁ : halfWeight δ b * halfWeight δ (3 - a) *
      levelCap (cornerValue δ (A (k + 1)) (A k) (b - 1) (3 - a - 1)) =
        halfWeight δ b * halfWeight δ (3 - a) * V := by
    by_cases h : halfWeight δ (3 - a) = 0
    · simp [h]
    · rw [cornerValue_comm, levelCap_cornerValue_middle hδ hδ' _ _ (hmid' ha h),
        show V = _ from levelCap_cornerValue_middle hδ hδ' _ _ (hmid h)]
  have c₃ : halfWeight δ (3 - b) * halfWeight δ a *
      levelCap (cornerValue δ (A (k + 3)) (A (k + 2)) (3 - b - 1) (a - 1)) =
        halfWeight δ (3 - b) * halfWeight δ a * V := by
    by_cases h : halfWeight δ (3 - b) = 0
    · simp [h]
    · rw [levelCap_cornerValue_middle hδ hδ' _ _ (hmid' hb h),
        show V = levelCap (cornerValue δ (A (k + 3)) (A k) (b - 1) (a - 1)) by
          rw [cornerValue_comm],
        levelCap_cornerValue_middle hδ hδ' _ _ (hmid h)]
  have c₂ : halfWeight δ (3 - a) * halfWeight δ (3 - b) *
      levelCap (cornerValue δ (A (k + 2)) (A (k + 1)) (3 - a - 1) (3 - b - 1)) =
        halfWeight δ (3 - a) * halfWeight δ (3 - b) * V := by
    by_cases h : halfWeight δ (3 - a) = 0
    · simp [h]
    by_cases h' : halfWeight δ (3 - b) = 0
    · simp [h']
    have big : ∀ {A' B' : Bool} {p q : ℝ}, 15 / 32 ≤ p → 15 / 32 ≤ q →
        levelCap (cornerValue δ A' B' p q) = 1 / 4 := fun {A' B' p q} hp hq => by
      refine levelCap_of_ge ?_
      have := (cornerValue_bounds hδ A' B' p q).2
      rcases min_choice p q with e | e <;> rw [e] at this <;> linarith
    rw [big (hmid' ha h) (hmid' hb h'), show V = _ from big (hmid h) (hmid h')]
  rw [c₁, c₂, c₃]
  have e : (halfWeight δ a + halfWeight δ (3 - a)) *
      (halfWeight δ b + halfWeight δ (3 - b)) = 1 := by
    rw [halfWeight_add, halfWeight_add, one_mul]
  linear_combination V * e

/-- Every point is in the quarter of a corner. -/
theorem IsSideDistances.exists_corner (hy : IsSideDistances y) :
    ∃ k, y (k + 3) ≤ 3 / 2 ∧ y k ≤ 3 / 2 := by
  have h0 := hy 0
  have h1 := hy 1
  rw [show (0 : Fin 4) + 2 = 2 from rfl] at h0
  rw [show (1 : Fin 4) + 2 = 3 from rfl] at h1
  rcases le_total (y 0) (3 / 2) with a | a <;> rcases le_total (y 1) (3 / 2) with b | b
  · exact ⟨1, show y 0 ≤ _ from a, b⟩
  · exact ⟨0, show y 3 ≤ _ by linarith, a⟩
  · exact ⟨2, show y 1 ≤ _ from b, by linarith⟩
  · exact ⟨3, show y 2 ≤ _ by linarith, by linarith⟩

/-- Near an outer side and near a vertex the level is low. -/
theorem sheetLevel_lt (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hy : IsSideDistances y) {k : Fin 4}
    (hk : y k ≤ 1 / 2) (h : A k = false ∨ y (k + 3) ≤ 1 / 2 ∨ y (k + 1) ≤ 1 / 2) :
    sheetLevel δ A y < -(1 / 8) := by
  obtain ⟨e₁, e₂, -, -, -, -, -, -⟩ := fin_four_add k
  obtain ⟨h₁, -⟩ := hy.around k
  rcases le_total (y (k + 3)) (3 / 2) with ha | ha
  · rw [sheetLevel_eq hδ hδ' hy ha (by linarith)]
    refine (levelCap_le _).trans_lt ?_
    rcases h with hA | hn | hn
    · rw [hA]
      linarith [cornerValue_false_le hδ (A (k + 3)) (y (k + 3) - 1) (y k - 1)]
    · have := (cornerValue_bounds hδ (A k) (A (k + 3)) (y (k + 3) - 1) (y k - 1)).1
      rcases max_choice (y (k + 3) - 1) (y k - 1) with e | e <;> rw [e] at this <;> linarith
    · linarith
  · rw [sheetLevel_eq hδ hδ' hy (k := k + 1) (by rw [e₁]; linarith) (by linarith), e₁]
    refine (levelCap_le _).trans_lt ?_
    rcases h with hA | hn | hn
    · rw [cornerValue_comm, hA]
      linarith [cornerValue_false_le hδ (A (k + 1)) (y (k + 1) - 1) (y k - 1)]
    · linarith
    · have := (cornerValue_bounds hδ (A (k + 1)) (A k) (y k - 1) (y (k + 1) - 1)).1
      rcases max_choice (y k - 1) (y (k + 1) - 1) with e | e <;> rw [e] at this <;> linarith

/-- Where the level is not low, a near side is inner and the sides next to it are far. -/
theorem side_of_level (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hy : IsSideDistances y) {k : Fin 4}
    (hg : -(1 / 8) ≤ sheetLevel δ A y) (hk : y k ≤ 1 / 2) :
    A k = true ∧ 1 / 2 < y (k + 3) ∧ y (k + 3) < 5 / 2 := by
  have hnot := fun h => (sheetLevel_lt hδ hδ' hy hk h).not_ge hg
  refine ⟨?_, ?_, ?_⟩
  · by_contra hA
    exact hnot (.inl (by simpa using hA))
  · exact not_le.1 fun h => hnot (.inr (.inl h))
  · have := (hy.around k).1
    exact not_le.1 fun h => hnot (.inr (.inr (by linarith)))

/-- Near an inner side the level depends only on the place along it. -/
theorem sheetLevel_eq_side (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hy : IsSideDistances y) {k : Fin 4}
    (hA : A k = true) (hk : y k ≤ 1 / 2) (h₁ : 1 / 2 + 1 / 16 ≤ y (k + 3))
    (h₂ : y (k + 3) ≤ 5 / 2 - 1 / 16) :
    sheetLevel δ A y = levelCap (min (y (k + 3) - 1) (2 - y (k + 3))) := by
  obtain ⟨e₁, -, -, -, -, -, -, -⟩ := fin_four_add k
  obtain ⟨hq, -⟩ := hy.around k
  rcases le_total (y (k + 3)) (3 / 2) with ha | ha
  · rw [sheetLevel_eq hδ hδ' hy ha (by linarith), hA,
      cornerValue_true_of_add_le hδ _ (by linarith), min_eq_left (by linarith)]
  · rw [sheetLevel_eq hδ hδ' hy (k := k + 1) (by rw [e₁]; linarith) (by linarith), e₁,
      cornerValue_comm, hA, cornerValue_true_of_add_le hδ _ (by linarith),
      min_eq_right (by linarith)]
    congr 1
    linarith

/-- Where the level is not low only one bend is felt. -/
theorem sheetHeight_eq_side (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hy : IsSideDistances y)
    (hε : ∀ i, |ε i| ≤ 1) (hz : |z| ≤ 1 / 3) {k : Fin 4} (hA : A k = true) (hk : y k ≤ 1 / 2)
    (hg : -(1 / 8) ≤ sheetLevel δ A y) :
    sheetHeight δ A ε y z = z - ε k * bendProfile δ (y k - ε k * z) := by
  obtain ⟨-, hl, hr⟩ := side_of_level hδ hδ' hy hg hk
  obtain ⟨h₁, h₂⟩ := hy.around k
  rw [sheetHeight, sum_fin_four _ k]
  have hzero : ∀ i, 1 / 2 < y i →
      (bif A i then ε i * bendProfile δ (y i - ε i * z) else 0) = 0 := fun i hi => by
    cases A i
    · rfl
    · have : |ε i * z| ≤ 1 / 3 := by
        rw [abs_mul]
        exact (mul_le_mul (hε i) hz (abs_nonneg _) zero_le_one).trans (by norm_num)
      simp [bendProfile_of_le hδ (t := y i - ε i * z) (by linarith [(abs_le.1 this).2])]
  rw [hzero (k + 1) (by linarith), hzero (k + 2) (by linarith), hzero (k + 3) hl, hA]
  simp

/-- Away from all bends the height is the height. -/
theorem sheetHeight_eq_self (hδ : 0 < δ) (h : ∀ k, A k = true → δ ≤ y k - ε k * z) :
    sheetHeight δ A ε y z = z := by
  rw [sheetHeight, Finset.sum_eq_zero, sub_zero]
  intro k _
  cases hA : A k
  · rfl
  · simp [bendProfile_of_le hδ (h k hA)]

/-- **The height of a bend seen from across**: from there the distance past the side is
`e * z - (1 - e²) * y` and the height `e * y + (1 - e²) * z`. -/
theorem sheetHeight_across {e : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) (δ y z : ℝ) :
    e * y + (1 - e ^ 2) * z -
        e * bendProfile δ (e * z - (1 - e ^ 2) * y - e * (e * y + (1 - e ^ 2) * z)) =
      z - e * bendProfile δ (y - e * z) := by
  have h0 : e * (1 - e ^ 2) = 0 := by rcases he with rfl | rfl | rfl <;> norm_num
  rw [show e * z - (1 - e ^ 2) * y - e * (e * y + (1 - e ^ 2) * z) = -(y - e * z) by
    linear_combination (-z) * h0, bendProfile_neg]
  ring

/-- **The band where the functions matter is covered** by the square and those across. -/
theorem mem_or_across (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hy : IsSideDistances y)
    (hε : ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) (hbox : ∀ i, -(1 / 3) ≤ y i) (hz : |z| ≤ 1 / 3)
    (hu : |sheetHeight δ A ε y z| ≤ 1 / 4) (hg : -(1 / 8) ≤ sheetLevel δ A y) :
    ((∀ i, -(1 / 3) < y i) ∧ |z| < 1 / 3) ∨ ∃ k, A k = true ∧ y k ≤ 1 / 2 ∧
      -(1 / 3) < ε k * z - (1 - ε k ^ 2) * y k ∧ ε k * z - (1 - ε k ^ 2) * y k < 10 / 3 ∧
      |ε k * y k + (1 - ε k ^ 2) * z| < 1 / 3 := by
  have hε' : ∀ i, |ε i| ≤ 1 := fun i => by rcases hε i with h | h | h <;> simp [h]
  obtain ⟨hz₁, hz₂⟩ := abs_le.1 hz
  obtain ⟨hu₁, hu₂⟩ := abs_le.1 hu
  by_cases hall : ∀ i, A i = true → δ ≤ y i - ε i * z
  · rw [sheetHeight_eq_self hδ hall] at hu₁ hu₂
    refine .inl ⟨fun i => lt_of_le_of_ne (hbox i) fun e => ?_, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    have hA := (side_of_level hδ hδ' hy hg (k := i) (by linarith)).1
    have := hall i hA
    rcases hε i with h | h | h <;> rw [h] at this <;> linarith
  · push Not at hall
    obtain ⟨k, hA, hk⟩ := hall
    have hk' : y k ≤ 1 / 2 := by rcases hε k with h | h | h <;> rw [h] at hk <;> linarith
    rw [sheetHeight_eq_side hδ hδ' hy hε' hz hA hk' hg] at hu₁ hu₂
    obtain ⟨hl, hr⟩ := (side_of_level hδ hδ' hy hg hk').2
    obtain ⟨h₁, h₂⟩ := hy.around k
    have others : -(1 / 3) < y k → ∀ i, -(1 / 3) < y i := fun hkk i => by
      obtain rfl | rfl | rfl | rfl := fin_four_cases k i <;> linarith
    obtain ⟨c₀, c₁, c₂⟩ := bendProfile_bounds hδ (y k - ε k * z)
    rcases eq_or_ne (ε k) 0 with h0 | h0
    · rw [h0, zero_mul, sub_zero] at hu₁ hu₂
      rcases (hbox k).eq_or_lt with hy0 | hy0
      · refine .inr ⟨k, hA, hk', ?_⟩
        rw [h0, ← hy0]
        norm_num
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      · exact .inl ⟨others hy0, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · set e := ε k
      have hcase : e = -1 ∨ e = 0 ∨ e = 1 := hε k
      have he : e ^ 2 = 1 := by rcases hcase with h | h | h <;> simp_all
      have habs : |e| = 1 := by rcases hcase with h | h | h <;> simp_all
      have hw : |e * z| ≤ 1 / 3 := by
        rw [abs_mul]
        exact (mul_le_mul (hε' k) hz (abs_nonneg _) zero_le_one).trans (by norm_num)
      obtain ⟨hw₁, hw₂⟩ := abs_le.1 hw
      have hv : |e * z - bendProfile δ (y k - e * z)| ≤ 1 / 4 := by
        have : e * (z - e * bendProfile δ (y k - e * z)) = e * z - bendProfile δ (y k - e * z) := by
          linear_combination -(bendProfile δ (y k - e * z)) * he
        rw [← this, abs_mul]
        exact (mul_le_mul (hε' k) (abs_le.2 ⟨hu₁, hu₂⟩) (abs_nonneg _) zero_le_one).trans
          (by norm_num)
      obtain ⟨hv₁, hv₂⟩ := abs_le.1 hv
      have hy' : -(1 / 3) < y k := by linarith
      rcases lt_or_ge |z| (1 / 3) with hzlt | hzge
      · exact .inl ⟨others hy', hzlt⟩
      · have heq : e * z = 1 / 3 := by
          rcases le_abs'.1 (show 1 / 3 ≤ |e * z| by
            rw [abs_mul, habs, one_mul]
            exact hzge) with h | h <;> linarith
        have hneg : y k < e * z := by
          by_contra hge
          rw [abs_of_nonneg (by linarith)] at c₂
          linarith
        refine .inr ⟨k, hA, hk', ?_⟩
        rw [he, sub_self, zero_mul, zero_mul, sub_zero, add_zero, heq,
          abs_mul, habs, one_mul]
        exact ⟨by norm_num, by norm_num, abs_lt.2 ⟨hy', by linarith⟩⟩

end FloerLinks.GrigsbyNi

end
