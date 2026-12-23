/-
Heights near the ring of a standard solid torus, along the segments to a parallel of its core.
-/
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Ring

/-!
# Heights near the ring

## Main definitions

* `FurtherNotions.NullClaspers.LoopCut.coreHeight`: the height of the core over the points of the ring.

## Main results

* `FurtherNotions.NullClaspers.LoopCut.vertical_mem'`, `horizontal_mem`: the segments from the points
  over the ring to a parallel of the core stay near the core.
-/

open Set Clasper Clasper.TreeSurgery

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

/-- The height of the core at slot `0` over the point `1 + u + i y` of the ring. -/
def coreHeight (u y : ℝ) : ℝ := -(3 * u ^ 2 * y - y ^ 3) / 32

/-- The height of the core in real coordinates. -/
theorem heightPoly_eq_coreHeight (ζ : ℂ) : heightPoly ζ = coreHeight (ζ.re - 1) ζ.im := by
  simp only [heightPoly, coreHeight, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- The height of the core is odd in the ordinate. -/
theorem coreHeight_neg (u y : ℝ) : coreHeight u (-y) = -coreHeight u y := by
  simp only [coreHeight]; ring

/-- The height of a parallel is odd in the ordinate. -/
theorem ringHeight_neg (ρ y : ℝ) : ringHeight ρ (-y) = -ringHeight ρ y := by
  simp only [ringHeight]; ring

/-- Along a vertical line the height of the core changes slowly. -/
theorem abs_coreHeight_sub_le {u a b : ℝ} (ha : u ^ 2 + a ^ 2 ≤ (208 / 100) ^ 2)
    (hb : u ^ 2 + b ^ 2 ≤ (208 / 100) ^ 2) :
    |coreHeight u a - coreHeight u b| ≤ 41 / 100 * |a - b| := by
  have e : coreHeight u a - coreHeight u b =
      (a ^ 2 + a * b + b ^ 2 - 3 * u ^ 2) / 32 * (a - b) := by simp only [coreHeight]; ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
    nlinarith [sq_nonneg (a - b), sq_nonneg (a + b), sq_nonneg u]

/-- The heights of the core over the ring are bounded. -/
theorem abs_coreHeight_le {u y : ℝ} (h : u ^ 2 + y ^ 2 ≤ (208 / 100) ^ 2) :
    |coreHeight u y| ≤ 3 / 10 := by
  have h1 : (u ^ 2 + y ^ 2) ^ 3 ≤ ((208 / 100) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have e : coreHeight u y ^ 2 = ((u ^ 2 + y ^ 2) ^ 3 - (u ^ 3 - 3 * u * y ^ 2) ^ 2) / 1024 := by
    simp only [coreHeight]; ring
  rw [e]
  linarith [sq_nonneg (u ^ 3 - 3 * u * y ^ 2)]

variable {ρ : ℝ}

/-- The heights of a parallel are bounded. -/
theorem abs_ringHeight_le {y : ℝ} (hρ : 0 < ρ) (hy : |y| ≤ ρ) : |ringHeight ρ y| ≤ 1 / 4 := by
  have h1 : |y / ρ| ≤ 1 := by rwa [abs_div, abs_of_pos hρ, div_le_one hρ]
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  set v := y / ρ with hv
  have e : ringHeight ρ y = -(3 * v - 4 * v ^ 3) / 4 := rfl
  rw [e, abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (2 * v + 1)),
      mul_nonneg (by linarith : 0 ≤ 1 + v) (sq_nonneg (2 * v - 1))]
  · nlinarith [mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (2 * v + 1)),
      mul_nonneg (by linarith : 0 ≤ 1 + v) (sq_nonneg (2 * v - 1))]

/-- The height of the parallel is close to that of the core. -/
theorem abs_ringHeight_sub_le {u y : ℝ} (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000)
    (h : u ^ 2 + y ^ 2 = ρ ^ 2) : |ringHeight ρ y - coreHeight u y| ≤ 1 / 1000 := by
  have h0 : 0 < ρ := by linarith
  have e : ringHeight ρ y - coreHeight u y = ringHeight ρ y * (1 - ρ ^ 3 / 8) := by
    have e1 : u ^ 2 = ρ ^ 2 - y ^ 2 := by linarith
    rw [ringHeight, coreHeight, e1]
    field_simp
    ring
  have h1 : |y| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith) h0.le
  have h2 := abs_ringHeight_le h0 h1
  have h3 : |1 - ρ ^ 3 / 8| ≤ 1 / 500 := by
    have h4 : 2 ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by norm_num) hρ 3
    have h5 : ρ ^ 3 ≤ (2001 / 1000) ^ 3 := pow_le_pow_left₀ h0.le hρ' 3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [e, abs_mul]
  nlinarith [abs_nonneg (ringHeight ρ y), abs_nonneg (1 - ρ ^ 3 / 8)]

/-- The height of the parallel changes slowly. -/
theorem abs_ringHeight_sub_ringHeight_le {a b : ℝ} (hρ : 2 ≤ ρ) (ha : |a| ≤ 21 / 10)
    (hb : |b| ≤ 21 / 10) : |ringHeight ρ a - ringHeight ρ b| ≤ 2 * |a - b| := by
  have h0 : 0 < ρ := by linarith
  have h1 : ∀ {c : ℝ}, |c| ≤ 21 / 10 → |c / ρ| ≤ 105 / 100 := fun {c} h => by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    linarith
  obtain ⟨h2, h3⟩ := abs_le.1 (h1 ha)
  obtain ⟨h4, h5⟩ := abs_le.1 (h1 hb)
  have e : ringHeight ρ a - ringHeight ρ b =
      (4 * ((a / ρ) ^ 2 + a / ρ * (b / ρ) + (b / ρ) ^ 2) - 3) / (4 * ρ) * (a - b) := by
    simp only [ringHeight]
    field_simp
    ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * ρ), div_le_iff₀ (by positivity)]
  refine (abs_le.2 ⟨?_, ?_⟩).trans (show (16 : ℝ) ≤ _ by linarith)
  · nlinarith [sq_nonneg (a / ρ + b / ρ), sq_nonneg (a / ρ - b / ρ)]
  · nlinarith [sq_nonneg (a / ρ - b / ρ)]

/-- The square of a point between two numbers of the same sign. -/
theorem sq_mem_of_segment {a b s : ℝ} {N₀ N₁ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ∈ Icc (0 : ℝ) 1) (ha' : a ^ 2 ∈ Icc N₀ N₁) (hb' : b ^ 2 ∈ Icc N₀ N₁) :
    ((1 - s) * a + s * b) ^ 2 ∈ Icc N₀ N₁ := by
  obtain ⟨hs0, hs1⟩ := hs
  have hz0 : 0 ≤ (1 - s) * a + s * b :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hs1) ha) (mul_nonneg hs0 hb)
  rcases le_total a b with h | h
  · have h1 : a ≤ (1 - s) * a + s * b := by nlinarith
    have h2 : (1 - s) * a + s * b ≤ b := by nlinarith
    exact ⟨ha'.1.trans (pow_le_pow_left₀ ha h1 2), (pow_le_pow_left₀ hz0 h2 2).trans hb'.2⟩
  · have h1 : b ≤ (1 - s) * a + s * b := by nlinarith
    have h2 : (1 - s) * a + s * b ≤ a := by nlinarith
    exact ⟨hb'.1.trans (pow_le_pow_left₀ hb h1 2), (pow_le_pow_left₀ hz0 h2 2).trans ha'.2⟩

/-- A convex combination of two numbers is as close to a third one as they are. -/
theorem abs_combo_sub_le {a b c η s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ha : |a - c| ≤ η)
    (hb : |b - c| ≤ η) : |(1 - s) * a + s * b - c| ≤ η := by
  obtain ⟨hs0, hs1⟩ := hs
  have h := abs_add_le ((1 - s) * (a - c)) (s * (b - c))
  rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (sub_nonneg.2 hs1)] at h
  rw [show (1 - s) * a + s * b - c = (1 - s) * (a - c) + s * (b - c) by ring]
  nlinarith

/-- The ordinates of the ring and of the parallel are close. -/
theorem abs_sub_le_of_ring {u y Y : ℝ} (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000) (hu : u ^ 2 ≤ 64 / 25)
    (h1 : (192 / 100) ^ 2 ≤ u ^ 2 + y ^ 2) (h2 : u ^ 2 + y ^ 2 ≤ (208 / 100) ^ 2) (hy : 0 ≤ y)
    (hY : 0 ≤ Y) (hY' : u ^ 2 + Y ^ 2 = ρ ^ 2) : |Y - y| ≤ 16 / 100 := by
  have h3 : 2 ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hρ 2
  have h4 : ρ ^ 2 ≤ (2001 / 1000) ^ 2 := pow_le_pow_left₀ (by linarith) hρ' 2
  have hy1 : 106 / 100 ≤ y := le_of_pow_le_pow_left₀ two_ne_zero hy (by linarith)
  have hY1 : 12 / 10 ≤ Y := le_of_pow_le_pow_left₀ two_ne_zero hY (by linarith)
  have e : |Y - y| * (Y + y) ≤ 33 / 100 := by
    rw [← abs_of_nonneg (add_nonneg hY hy), ← abs_mul,
      show (Y - y) * (Y + y) = ρ ^ 2 - (u ^ 2 + y ^ 2) by rw [← hY']; ring]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg (Y - y)]

/-- A vertical segment from a point over the ring to the parallel stays over the ring, at heights
near those of the core. -/
theorem vertical_mem {u y Y h s : ℝ} (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000) (hu : u ^ 2 ≤ 64 / 25)
    (h1 : (192 / 100) ^ 2 ≤ u ^ 2 + y ^ 2) (h2 : u ^ 2 + y ^ 2 ≤ (208 / 100) ^ 2) (hy : 0 ≤ y)
    (hh : |h - coreHeight u y| ≤ 1 / 5) (hY : 0 ≤ Y) (hY' : u ^ 2 + Y ^ 2 = ρ ^ 2)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (192 / 100) ^ 2 ≤ u ^ 2 + ((1 - s) * y + s * Y) ^ 2 ∧
    u ^ 2 + ((1 - s) * y + s * Y) ^ 2 ≤ (208 / 100) ^ 2 ∧
    |(1 - s) * h + s * ringHeight ρ Y - coreHeight u ((1 - s) * y + s * Y)| ≤ 27 / 100 := by
  have h3 : 2 ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hρ 2
  have h4 : ρ ^ 2 ≤ (2001 / 1000) ^ 2 := pow_le_pow_left₀ (by linarith) hρ' 2
  have hd := abs_sub_le_of_ring hρ hρ' hu h1 h2 hy hY hY'
  have hz := sq_mem_of_segment (N₀ := (192 / 100) ^ 2 - u ^ 2) (N₁ := (208 / 100) ^ 2 - u ^ 2)
    hy hY hs ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  set z := (1 - s) * y + s * Y with hzdef
  have hzN : u ^ 2 + z ^ 2 ≤ (208 / 100) ^ 2 := by linarith [hz.2]
  refine ⟨by linarith [hz.1], hzN, abs_combo_sub_le hs ?_ ?_⟩
  · have h5 : |y - z| ≤ 16 / 100 := by
      rw [show y - z = s * (y - Y) by rw [hzdef]; ring, abs_mul, abs_of_nonneg hs.1, abs_sub_comm]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans hd
    have h6 := abs_coreHeight_sub_le h2 hzN
    have h7 := abs_add_le (h - coreHeight u y) (coreHeight u y - coreHeight u z)
    rw [sub_add_sub_cancel] at h7
    linarith
  · have h5 : |Y - z| ≤ 16 / 100 := by
      rw [show Y - z = (1 - s) * (Y - y) by rw [hzdef]; ring, abs_mul,
        abs_of_nonneg (sub_nonneg.2 hs.2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])).trans hd
    have h6 := abs_coreHeight_sub_le (u := u) (a := Y) (b := z) (by linarith) hzN
    have h7 := abs_add_le (ringHeight ρ Y - coreHeight u Y) (coreHeight u Y - coreHeight u z)
    rw [sub_add_sub_cancel] at h7
    linarith [abs_ringHeight_sub_le hρ hρ' hY']

/-- A vertical segment from a point over the upper or the lower half of the ring to the parallel. -/
theorem vertical_mem' {ε u y Y h s : ℝ} (hε : ε = 1 ∨ ε = -1) (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000)
    (hu : u ^ 2 ≤ 64 / 25) (h1 : (192 / 100) ^ 2 ≤ u ^ 2 + y ^ 2)
    (h2 : u ^ 2 + y ^ 2 ≤ (208 / 100) ^ 2) (hy : 0 ≤ ε * y) (hh : |h - coreHeight u y| ≤ 1 / 5)
    (hY : 0 ≤ Y) (hY' : u ^ 2 + Y ^ 2 = ρ ^ 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    (192 / 100) ^ 2 ≤ u ^ 2 + ((1 - s) * y + s * (ε * Y)) ^ 2 ∧
    u ^ 2 + ((1 - s) * y + s * (ε * Y)) ^ 2 ≤ (208 / 100) ^ 2 ∧
    |(1 - s) * h + s * ringHeight ρ (ε * Y) - coreHeight u ((1 - s) * y + s * (ε * Y))| ≤
      27 / 100 := by
  rcases hε with rfl | rfl
  · simp only [one_mul] at hy ⊢
    exact vertical_mem hρ hρ' hu h1 h2 hy hh hY hY' hs
  · have h3 := vertical_mem (h := -h) (y := -y) hρ hρ' hu (by rwa [neg_sq]) (by rwa [neg_sq])
      (by linarith) (by rwa [coreHeight_neg, ← neg_sub', abs_neg]) hY hY' hs
    have e : (1 - s) * y + s * (-1 * Y) = -((1 - s) * -y + s * Y) := by ring
    rw [e, neg_sq, neg_one_mul, ringHeight_neg, coreHeight_neg,
      show (1 - s) * h + s * -ringHeight ρ Y - -coreHeight u ((1 - s) * -y + s * Y) =
        -((1 - s) * -h + s * ringHeight ρ Y - coreHeight u ((1 - s) * -y + s * Y)) by ring, abs_neg]
    exact h3

/-- A horizontal segment from a point over the left half of the ring to the parallel stays over the
ring, at heights near those of the core. -/
theorem horizontal_mem {u v y h s : ℝ} (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000) (hu : u ≤ -1)
    (h1 : (192 / 100) ^ 2 ≤ u ^ 2 + y ^ 2) (h2 : u ^ 2 + y ^ 2 ≤ (208 / 100) ^ 2)
    (hy : |y| ≤ 8 / 5) (hh : |h - coreHeight u y| ≤ 27 / 100) (hv : 0 ≤ v)
    (hv' : v ^ 2 + y ^ 2 = ρ ^ 2) (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) * u - s * v ≤ -1 ∧
    (192 / 100) ^ 2 ≤ ((1 - s) * u - s * v) ^ 2 + y ^ 2 ∧
    ((1 - s) * u - s * v) ^ 2 + y ^ 2 ≤ (208 / 100) ^ 2 ∧
    |(1 - s) * h + s * ringHeight ρ y - coreHeight ((1 - s) * u - s * v) y| ≤ 33 / 100 := by
  have hy2 : y ^ 2 ≤ (8 / 5) ^ 2 := sq_le_sq' (by linarith [abs_le.1 hy]) (abs_le.1 hy).2
  have h3 : 2 ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) hρ 2
  have h4 : ρ ^ 2 ≤ (2001 / 1000) ^ 2 := pow_le_pow_left₀ (by linarith) hρ' 2
  have hv1 : 12 / 10 ≤ v := le_of_pow_le_pow_left₀ two_ne_zero hv (by linarith)
  have hz := sq_mem_of_segment (N₀ := (192 / 100) ^ 2 - y ^ 2) (N₁ := (208 / 100) ^ 2 - y ^ 2)
    (a := -u) (by linarith) hv hs ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  set z := (1 - s) * u - s * v with hzdef
  rw [show (1 - s) * -u + s * v = -z by rw [hzdef]; ring, neg_sq] at hz
  have key : ∀ {w : ℝ}, u ^ 2 ∈ Icc (w ^ 2 - 33 / 100) (w ^ 2 + 33 / 100) →
      v ^ 2 ∈ Icc (w ^ 2 - 33 / 100) (w ^ 2 + 33 / 100) →
      |coreHeight w y - coreHeight z y| ≤ 5 / 100 := by
    intro w hu' hv''
    have h5 := sq_mem_of_segment (a := -u) (by linarith) hv hs (by rwa [neg_sq]) hv''
    rw [show (1 - s) * -u + s * v = -z by rw [hzdef]; ring, neg_sq] at h5
    have h6 : |w ^ 2 - z ^ 2| ≤ 33 / 100 := abs_le.2 ⟨by linarith [h5.2], by linarith [h5.1]⟩
    rw [show coreHeight w y - coreHeight z y = -(3 / 32) * (y * (w ^ 2 - z ^ 2)) by
      simp only [coreHeight]; ring, abs_mul, abs_mul, abs_of_neg (by norm_num)]
    nlinarith [abs_nonneg y, abs_nonneg (w ^ 2 - z ^ 2)]
  refine ⟨by nlinarith [hs.1, hs.2], by linarith [hz.1], by linarith [hz.2],
    abs_combo_sub_le hs ?_ ?_⟩
  · have h6 := key (w := u) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have h7 := abs_add_le (h - coreHeight u y) (coreHeight u y - coreHeight z y)
    rw [sub_add_sub_cancel] at h7
    linarith
  · have h6 := key (w := v) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    have h7 := abs_add_le (ringHeight ρ y - coreHeight v y) (coreHeight v y - coreHeight z y)
    rw [sub_add_sub_cancel] at h7
    linarith [abs_ringHeight_sub_le hρ hρ' hv']

end FurtherNotions.NullClaspers.LoopCut

end
