/-
Chords between strands at rest.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordAngles

/-!
# Chords between strands at rest

The covector of a short chord between two strands at rest has the direction of the difference of
their places.  As no three of the places are on one line, the directions of chords with a common
strand differ.

## Main results

* `KnotContact.Thin.exists_direction`: the direction of the covector.
* `KnotContact.Thin.exists_angle_bound`: the directions differ.
-/

open Filter Set Braid Braid.ClosedBraid
open scoped Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

/-- The angles at which three of finitely many points are seen from each other, and the slopes of
their differences, are bounded from below. -/
theorem exists_angle_bound {n : ℕ} {y : Fin n → ℂ} (hy : Function.Injective fun i => (y i).im)
    (hout : ∀ i j l, (y i).im < (y j).im → (y j).im < (y l).im →
      0 < ((y i - y j) * star (y l - y j)).im) {b : ℝ} (hb : 0 < b) :
    ∃ κ ∈ Ioo 0 b, ∀ i j, i ≠ j → ∀ s > (0 : ℝ), ∀ φ : ℝ,
      y i - y j = s * Complex.exp (φ * Complex.I) → 10 * κ ≤ |Real.sin φ| ∧
        ∀ l, j ≠ l → ∀ s' > (0 : ℝ), ∀ φ' : ℝ, y j - y l = s' * Complex.exp (φ' * Complex.I) →
          κ ≤ |φ' - φ| := by
  let u (i j : Fin n) : ℂ := (y i - y j) / ‖y i - y j‖
  have hu {i j} {s : ℝ} (hs : 0 < s) {φ : ℝ} (h : y i - y j = s * Complex.exp (φ * Complex.I)) :
      u i j = Complex.exp (φ * Complex.I) := by
    have : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    simp only [u, h, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, mul_one]
    field_simp
  have h0 {a : ℝ} (ha : 0 < a) : ∀ᶠ κ : ℝ in 𝓝[>] 0, 10 * κ ≤ a :=
    (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_le_const ha
  have h1 (i j) (hij : i ≠ j) : (u i j).im ≠ 0 := by
    have h2 : y i - y j ≠ 0 := fun h => hij (hy (congrArg Complex.im (sub_eq_zero.1 h)))
    simp only [u, Complex.div_ofReal_im, Complex.sub_im]
    exact div_ne_zero (sub_ne_zero.2 fun h => hij (hy h)) (norm_ne_zero_iff.2 h2)
  have hn {i j} (hij : i ≠ j) : 0 < ‖y i - y j‖ :=
    norm_pos_iff.2 fun h => hij (hy (congrArg Complex.im (sub_eq_zero.1 h)))
  have h2 (i j l) (hij : i ≠ j) (hjl : j ≠ l) : u j l - u i j ≠ 0 := fun h => by
    have ha := hn hij
    have hb := hn hjl
    have h3 : ‖y i - y j‖ * (y j - y l) = ‖y j - y l‖ * (y i - y j) := by
      have ha' : (‖y i - y j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      have hb' : (‖y j - y l‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
      have := sub_eq_zero.1 h
      simp only [u] at this
      rw [div_eq_div_iff hb' ha'] at this
      linear_combination this
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
      at h4 h5
    have h6 : ((y i).im - (y j).im) * ((y l).re - (y j).re) =
        ((y i).re - (y j).re) * ((y l).im - (y j).im) := by
      refine mul_left_cancel₀ hb.ne' ?_
      linear_combination ((y l).im - (y j).im) * h4 - ((y l).re - (y j).re) * h5
    obtain h7 | h7 := (show (y i).im ≠ (y j).im from fun h => hij (hy h)).lt_or_gt
    · have h8 : (y j).im < (y l).im := by
        nlinarith
      have h9 := hout i j l h7 h8
      simp at h9
      linarith
    · have h8 : (y l).im < (y j).im := by
        nlinarith
      have h9 := hout l j i h8 h7
      simp at h9
      linarith
  have h3 : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 10 * κ ≤ |(u i j).im| := by
    simp only [eventually_all]
    exact fun i j hij => h0 (abs_pos.2 (h1 i j hij))
  have h4 : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ i j l, i ≠ j → j ≠ l → 10 * κ ≤ ‖u j l - u i j‖ := by
    simp only [eventually_all]
    exact fun i j l hij hjl => h0 (norm_pos_iff.2 (h2 i j l hij hjl))
  obtain ⟨κ, hκ, h5, h6⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT hb)).and (h3.and h4)).exists
  refine ⟨κ, hκ, fun i j hij s hs φ h => ⟨?_, fun l hjl s' hs' φ' h' => ?_⟩⟩
  · have := h5 i j hij
    rwa [hu hs h, Complex.exp_ofReal_mul_I_im] at this
  · have := h6 i j l hij hjl
    rw [hu hs h, hu hs' h'] at this
    have h7 : ‖Complex.exp (φ' * Complex.I) - Complex.exp (φ * Complex.I)‖ ≤ |φ' - φ| := by
      have h8 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := φ' - φ)
      rw [← one_mul ‖_ - _‖, ← Complex.norm_exp_ofReal_mul_I φ, ← norm_mul, mul_sub, mul_one,
        ← Complex.exp_add, show φ * Complex.I + Complex.I * (φ' - φ : ℝ) = φ' * Complex.I by
          push_cast
          ring] at h8
      exact h8
    linarith [hκ.1]

/-- Two slices at most one step apart. -/
theorem sub_mem_of_slices {m : ℕ} (hm : 0 < m) {y y' : ℝ} (hy : Real.sin (2 * m * y) = 0)
    (hy' : Real.sin (2 * m * y') = 0) (h : |y' - y| ≤ Real.pi / (2 * m)) :
    y' - y = -(Real.pi / (2 * m)) ∨ y' - y = 0 ∨ y' - y = Real.pi / (2 * m) := by
  obtain ⟨a, ha⟩ := Real.sin_eq_zero_iff.1 hy
  obtain ⟨b, hb⟩ := Real.sin_eq_zero_iff.1 hy'
  have hm' : (0 : ℝ) < 2 * m := by positivity
  have h1 : y' - y = ((b - a : ℤ) : ℝ) * (Real.pi / (2 * m)) := by
    push_cast
    field_simp
    linear_combination ha - hb
  have hu : 0 < Real.pi / (2 * m) := by positivity
  have h2 : |b - a| ≤ 1 := by
    rw [h1, abs_mul, abs_of_pos hu] at h
    have : |((b - a : ℤ) : ℝ)| ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) hu
    exact_mod_cast this
  rw [h1]
  obtain h3 | h3 | h3 : b - a = -1 ∨ b - a = 0 ∨ b - a = 1 := by
    rw [abs_le] at h2
    omega
  all_goals simp [h3]

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {n : ℕ} {ρ : Equiv.Perm (Fin n)}
  {r z : Fin n → ℝ → ℝ} {ε : ℝ} {Θ : (Fin 3 → ℝ) → ℝ}

/-- The covector of a short chord between two strands at rest has the direction of the difference of
their places. -/
theorem exists_direction (h : IsConfLoop ρ r z) (hε : 0 < ε) {i₀ : Fin n}
    (hK : ∀ a, K 0 a = point r z ε i₀ (n * a))
    (hΘ : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2)
    {c : Chord (conormalCone K)} {f : S.FramedChord} (hf : f.IsOver (stripCylinder (c, false)))
    {θ B s₀ : ℝ} {y : Fin n → ℂ} (hs₀ : 0 < s₀)
    (hy : ∀ i, (r i θ + z i θ * Complex.I : ℂ) = B + s₀ * y i) {i j : Fin n}
    (hl : K 0 (f.left 0) = point r z ε i θ) (hr : K 0 (f.right 0) = point r z ε j θ) :
    i ≠ j ∧ (∃ s > 0, y i - y j = (s : ℝ) * Complex.exp (Θ f.left * Complex.I)) ∧
      ∃ s > 0, c.start.2 2 = s * Real.sin (Θ f.left) := by
  obtain ⟨h1, h2⟩ := torusPoint_ends hf
  obtain ⟨-, q, hq⟩ := eq_of_point_eq h hε ((hK _).symm.trans hl)
  obtain ⟨s, hs, h3, h4⟩ := hΘ f.left
  rw [h2, sub_eq_iff_eq_add'.1 hq, cyl_add_int_mul_two_pi] at h3
  rw [h2] at h4
  have h5 : c.start.1 = point r z ε j θ := (congrArg Prod.fst h1).symm.trans hr
  have h6 : c.start.1 + c.length • c.start.2 = point r z ε i θ :=
    (congrArg Prod.fst h2).symm.trans hl
  have h7 : c.length • c.start.2 = cyl (ε * (r i θ - r j θ), ε * (z i θ - z j θ)) θ := by
    rw [← point_sub_point, ← h5, ← h6, add_sub_cancel_left]
  have h8 : c.length * (s * Real.cos (Θ f.left)) = ε * (r i θ - r j θ) := by
    rw [← h3, reebFlow, ← inner_smul_right, h7, cyl, cyl, inner_vec]
    linear_combination ε * (r i θ - r j θ) * Real.sin_sq_add_cos_sq θ
  have h9 : c.length * (s * Real.sin (Θ f.left)) = ε * (z i θ - z j θ) := by
    rw [← h4]
    exact (congrArg (fun v : Space => v 2) h7).trans (by simp [cyl])
  refine ⟨fun hij => ?_, ⟨c.length * s / (ε * s₀), div_pos (mul_pos c.length_pos hs)
    (mul_pos hε hs₀), ?_⟩, s, hs, h4⟩
  · rw [h5, hij, add_eq_left, smul_eq_zero, or_iff_right c.length_pos.ne'] at h6
    simpa [h6] using c.norm_start
  · have h10 : (ε * s₀ : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hε hs₀).ne'
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff h10, Complex.exp_mul_I]
    have h11 := congrArg ((↑) : ℝ → ℂ) h8
    have h12 := congrArg ((↑) : ℝ → ℂ) h9
    push_cast at h11 h12
    linear_combination -h11 - h12 * Complex.I + ε * hy j - ε * hy i

/-- The two ends of a chord of a knot have different coordinates on the knot. -/
theorem left_ne_right {c : Chord (conormalCone K)} {f : S.FramedChord}
    (hf : f.IsOver (stripCylinder (c, false))) (a : Fin 3 → ℤ) :
    (f.right + turns a) 0 ≠ f.left 0 := fun h => by
  obtain ⟨h1, h2⟩ := torusPoint_ends hf
  have h3 : (f.right + turns a) 0 = f.right 0 + a 0 * (2 * Real.pi) := by
    simp [turns, mul_comm]
  have h4 : c.start.1 + c.length • c.start.2 = c.start.1 := by
    refine (congrArg Prod.fst h2).symm.trans (Eq.trans ?_ (congrArg Prod.fst h1))
    change K 0 _ = K 0 _
    rw [← h, h3]
    exact (K.periodic 0).int_mul (a 0) _
  rw [add_eq_left, smul_eq_zero, or_iff_right c.length_pos.ne'] at h4
  simpa [h4] using c.norm_start

end KnotContact.Thin
