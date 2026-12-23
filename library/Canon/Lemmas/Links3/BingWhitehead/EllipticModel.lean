/-
Bing and Whitehead doubles as tubes of ellipses and as tubes of rectangles.
-/
import Canon.Lemmas.Links3.BingWhitehead.Pattern
import Canon.Lemmas.Links3.BingWhitehead.TubePath
import Canon.TopologicalFour.Skyscraper.BingWhitehead

/-!
# The two models of Bing and Whitehead doubles

The library has two models of the ramified Bing and Whitehead doubles of the solid torus: tubes of
ellipses in `TopologicalFour`, and neighbourhoods of the boundaries of rectangles in
`Published3.BingWhitehead`.  A homeomorphism of the solid torus carries one to the other.
-/

noncomputable section

open Set Metric Topology Real

namespace Published3.BingWhitehead

open TubeIsotopy

/-- The level function on the boundary of a rectangle. -/
theorem level_frame {h r X Y : ℝ} (hh : 0 ≤ h) (hr : 0 < r) (hXY : max |X| |Y| = 1) (c : ℝ) :
    level c h (r * Y) (c + (h + r / 4) * X) = r := by
  have hX : |X| ≤ 1 := (le_max_left _ _).trans hXY.le
  have hY : |Y| ≤ 1 := (le_max_right _ _).trans hXY.le
  have hk : 0 < h + r / 4 := by positivity
  rw [level, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hr, abs_of_pos hk]
  refine le_antisymm (max_le (by nlinarith) (by nlinarith)) ?_
  rcases max_choice |X| |Y| with h1 | h1
  · refine le_max_of_le_right ?_
    rw [← h1, hXY]
    linarith
  · refine le_max_of_le_left ?_
    rw [← h1, hXY, mul_one]

/-- A ring is a tube of rectangles. -/
theorem mem_ring_iff_tube {h : ℝ} (hh : 0 ≤ h) (a c : ℝ) (x : ℂ × ℝ) : x ∈ ring c h ↔
    ∃ p, x = (2 * (tube a (2 * h + 1 / 8) 1 p).2,
      c + (tube a (2 * h + 1 / 8) 1 p).1 / (2 * π)) := by
  have hπ := pi_ne_zero
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hf (q : ℂ) : frameNorm 1 q = max |q.re| |q.im| := by
    rw [frameNorm]
    ring
  have ht (p : Circle × closedBall (0 : ℂ) 1) : ((2 * (tube a (2 * h + 1 / 8) 1 p).2,
      c + (tube a (2 * h + 1 / 8) 1 p).1 / (2 * π)) : ℂ × ℝ) =
      (⟨size p.2 * ((p.1 : ℂ).im / frameNorm 1 p.1), (p.2 : ℂ).im / 16⟩,
        c + (h + size p.2 / 4) * ((p.1 : ℂ).re / frameNorm 1 p.1)) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · simp [tube, halfWidth, size]
      ring
    · simp [tube, halfHeight]
      ring
    · simp only [tube, halfLength, size]
      field_simp
      ring
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := exists_ringMap_eq hh hx
    have hr : 0 < size y.2 := by linarith [(size_mem y.2).1]
    have hk : 0 < h + size y.2 / 4 := by positivity
    set q : ℂ := ⟨(y.1 : ℂ).im / (h + size y.2 / 4), (y.1 : ℂ).re / size y.2⟩ with hq
    have hfq : frameNorm 1 q = shrink h (size y.2) y.1 := by
      rw [hf, shrink, hq, abs_div, abs_div, abs_of_pos hr, abs_of_pos hk, max_comm]
    have hm := shrink_pos hh hr y.1
    have hn : 0 < ‖q‖ := hm.trans_le (hfq ▸ frameNorm_le h1 q)
    set z : Circle := Circle.exp q.arg with hz
    have hzq : (z : ℂ) = (‖q‖⁻¹ : ℝ) * q := by
      rw [hz, Circle.coe_exp, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀
        (Complex.ofReal_ne_zero.2 hn.ne')]
      exact Complex.norm_mul_exp_arg_mul_I q
    refine ⟨(z, y.2), ?_⟩
    rw [ht]
    simp only
    rw [hzq, frameNorm_smul (by positivity), hfq, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      mul_div_mul_left _ _ (inv_ne_zero hn.ne'), mul_div_mul_left _ _ (inv_ne_zero hn.ne')]
    refine Prod.ext (Complex.ext ?_ rfl) ?_
    · simp only [ringMap, hq]
      field_simp
    · simp only [ringMap, hq]
      field_simp
  · rintro ⟨p, rfl⟩
    rw [ht, mem_ring]
    have h2 := frameNorm_div h1 p.1
    rw [hf, Complex.div_ofReal_re, Complex.div_ofReal_im] at h2
    simp only
    rw [level_frame hh (by linarith [(size_mem p.2).1]) h2]
    have hx := mem_closedBall_zero_iff.1 p.2.2
    have h3 : (p.2 : ℂ).re ^ 2 + (p.2 : ℂ).im ^ 2 ≤ 1 := by
      have h := Complex.sq_norm_sub_sq_re (p.2 : ℂ)
      nlinarith [norm_nonneg (p.2 : ℂ)]
    simp only [size]
    nlinarith

/-- The ellipses of the first model. -/
theorem tube_zero (a b : ℝ) (p : Circle × closedBall (0 : ℂ) 1) :
    tube a b 0 p = (TopologicalFour.tubeAngle a p, TopologicalFour.tubeOffset p) := by
  have h1 : frameNorm 0 (p.1 : ℂ) = 1 := by simp [frameNorm, Circle.norm_coe]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [tube, halfLength, TopologicalFour.tubeAngle, h1]
  · simp [tube, halfWidth, TopologicalFour.tubeOffset, h1]
  · simp [tube, halfHeight, TopologicalFour.tubeOffset]
    ring

/-- The centres of the parallel copies. -/
theorem centre_eq {n : ℕ} (i : Fin n) : centre n i = ((2 * (i : ℝ) + 1 - n) / n : ℝ) := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  rw [centre]
  push_cast
  field_simp

/-- A component of the ramified Bing double as a tube of rectangles. -/
theorem mem_ramifiedBing_iff {n : ℕ} (i : Fin n × Fin 2) (x : Circle × closedBall (0 : ℂ) 1) :
    x ∈ ramifiedBing n i ↔ ∃ p,
      x.1 = Circle.exp (π * i.2 + π / 2 + (tube 2 (5 / 8) 1 p).1) ∧
      (x.2 : ℂ) = centre n i.1 + Complex.I ^ (i.2 : ℕ) * (tube 2 (5 / 8) 1 p).2 / n := by
  obtain ⟨i, j⟩ := i
  have hb : (5 / 8 : ℝ) = 2 * (1 / 4) + 1 / 8 := by norm_num
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  have hI : Complex.I ^ (j : ℕ) * (-Complex.I) ^ (j : ℕ) = 1 := by
    rw [← mul_pow, mul_neg, Complex.I_mul_I, neg_neg, one_pow]
  have ht (u : ℝ) : 2 * π * (1 / 4 + j / 2 + u / (2 * π)) = π * j + π / 2 + u := by
    field_simp
    ring
  constructor
  · rintro ⟨y, ⟨t, h1, h2⟩, h3, h4⟩
    obtain ⟨p, hp⟩ := (mem_ring_iff_tube (by norm_num) 2 _ _).1 h2
    rw [← hb, Prod.ext_iff] at hp
    obtain ⟨hp1, hp2⟩ := hp
    simp only at hp1 hp2
    refine ⟨p, ?_, ?_⟩
    · rw [h3, h1, ← ht, ← hp2]
    · have h5 : (y.2 : ℂ) = Complex.I ^ (j : ℕ) * (2 * (tube 2 (5 / 8) 1 p).2) := by
        rw [← hp1, ← mul_assoc, hI, one_mul]
      rw [h4, h5, centre]
      field_simp
  · rintro ⟨p, h1, h2⟩
    have h3 := (mem_ring_iff_tube (by norm_num : (0 : ℝ) ≤ 1 / 4) 2 (1 / 4 + j / 2) _).2 ⟨p, rfl⟩
    rw [← hb] at h3
    have h4 : ‖Complex.I ^ (j : ℕ) * (2 * (tube 2 (5 / 8) 1 p).2)‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact (norm_lt_of_mem_ring h3).le
    refine ⟨(x.1, ⟨_, mem_closedBall_zero_iff.2 h4⟩),
      ⟨1 / 4 + j / 2 + (tube 2 (5 / 8) 1 p).1 / (2 * π), h1.trans (by rw [ht]), ?_⟩, rfl, ?_⟩
    · simp only
      rwa [← mul_assoc, mul_comm ((-Complex.I) ^ (j : ℕ)), hI, one_mul]
    · rw [h2, centre]
      field_simp

/-- A homeomorphism of the solid torus carries the components of the ramified Bing double of
ellipses to those of the ramified Bing double of rectangles. -/
theorem exists_homeomorph_ramifiedBing (n : ℕ) :
    ∃ F : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1, ∀ i b,
      F '' range ((TopologicalFour.parallelCopy n i).comp (TopologicalFour.bingTube b)) =
        ramifiedBing n (i, b) := by
  obtain ⟨F, hF⟩ := exists_homeomorph_bing n
  refine ⟨F, fun i b => ?_⟩
  have key (p) := hF (i, b) p ((TopologicalFour.parallelCopy n i).comp
    (TopologicalFour.bingTube b) p) (by
      rw [tube_zero]
      fin_cases b <;> simp [TopologicalFour.parallelCopy, TopologicalFour.bingTube]) (by
      rw [tube_zero, centre_eq]
      fin_cases b <;> simp [TopologicalFour.parallelCopy, TopologicalFour.bingTube,
        TopologicalFour.turnedOffset])
  ext x
  rw [mem_ramifiedBing_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, key p⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨_, ⟨p, rfl⟩, Prod.ext ((key p).1.trans h1.symm) (Subtype.ext ((key p).2.trans h2.symm))⟩

theorem mirror_mirror (b : Bool) (z : ℂ) : mirror b (mirror b z) = z := by
  cases b
  · exact Complex.conj_conj z
  · rfl

/-- The coordinates in the turned plane of a Whitehead double of either sign. -/
theorem mem_ring_mirror_iff (b : Bool) (c h t : ℝ) (z : ℂ) :
    ((Circle.exp ((if b then -1 else 1) * (π / 2 * t)) : ℂ) * z, t) ∈ ring c h ↔
      ((Circle.exp (-(π / 2 * t)) : ℂ) * mirror b z, t) ∈ ring c h := by
  cases b
  · have h1 : (Circle.exp (-(π / 2 * t)) : ℂ) * mirror false z =
        starRingEnd ℂ ((Circle.exp (π / 2 * t) : ℂ) * z) := by
      rw [map_mul, ← Circle.coe_inv_eq_conj, Circle.exp_neg]
      rfl
    rw [h1, mem_ring, mem_ring]
    simp only [Bool.false_eq_true, if_false, one_mul, Complex.conj_re, Complex.conj_im, neg_sq]
  · simp [mirror]

/-- A component of a ramified Whitehead double as a tube of rectangles. -/
theorem mem_ramifiedWhitehead_iff {n : ℕ} (σ : Fin n → Bool) (i : Fin n)
    (x : Circle × closedBall (0 : ℂ) 1) : x ∈ ramifiedWhitehead σ i ↔ ∃ p,
      x.1 = Circle.exp (π + (tube 4 (9 / 8) 1 p).1) ∧ (x.2 : ℂ) = centre n i + mirror (σ i)
        (Circle.exp ((π + (tube 4 (9 / 8) 1 p).1) * 4⁻¹) * (tube 4 (9 / 8) 1 p).2) / n := by
  have hb : (9 / 8 : ℝ) = 2 * (1 / 2) + 1 / 8 := by norm_num
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  have ht (u : ℝ) : 2 * π * (1 / 2 + u / (2 * π)) = π + u := by
    field_simp
  have ht' (u : ℝ) : (π + u) * 4⁻¹ = π / 2 * (1 / 2 + u / (2 * π)) := by
    field_simp
    ring
  constructor
  · rintro ⟨y, ⟨t, h1, h2⟩, h3, h4⟩
    obtain ⟨p, hp⟩ := (mem_ring_iff_tube (by norm_num) 4 _ _).1 ((mem_ring_mirror_iff ..).1 h2)
    rw [← hb, Prod.ext_iff] at hp
    obtain ⟨hp1, hp2⟩ := hp
    simp only at hp1 hp2
    refine ⟨p, ?_, ?_⟩
    · rw [h3, h1, ← ht, ← hp2]
    · have h5 : (y.2 : ℂ) =
          mirror (σ i) (Circle.exp (π / 2 * t) * (2 * (tube 4 (9 / 8) 1 p).2)) := by
        rw [← hp1, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
          Circle.coe_one, one_mul, mirror_mirror]
      rw [h4, h5, centre, ht', ← hp2, mul_left_comm, map_mul, map_ofNat]
      field_simp
  · rintro ⟨p, h1, h2⟩
    have h3 := (mem_ring_iff_tube (by norm_num : (0 : ℝ) ≤ 1 / 2) 4 (1 / 2) _).2 ⟨p, rfl⟩
    rw [← hb] at h3
    set t := 1 / 2 + (tube 4 (9 / 8) 1 p).1 / (2 * π) with ht0
    have h4 : ‖mirror (σ i) (Circle.exp (π / 2 * t) * (2 * (tube 4 (9 / 8) 1 p).2))‖ ≤ 1 := by
      rw [norm_mirror, norm_mul, Circle.norm_coe, one_mul]
      exact (norm_lt_of_mem_ring h3).le
    refine ⟨(x.1, ⟨_, mem_closedBall_zero_iff.2 h4⟩), ⟨t, h1.trans (by rw [ht]), ?_⟩, rfl, ?_⟩
    · rw [mem_ring_mirror_iff]
      simp only
      rwa [mirror_mirror, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel,
        Circle.exp_zero, Circle.coe_one, one_mul]
    · rw [h2, centre, ht', ← ht0]
      simp only
      rw [mul_left_comm, map_mul _ (2 : ℂ), map_ofNat]
      field_simp

/-- A homeomorphism of the solid torus carries the components of a ramified Whitehead double of
ellipses to those of a ramified Whitehead double of rectangles. -/
theorem exists_homeomorph_ramifiedWhitehead {n : ℕ} (σ : Fin n → Bool) :
    ∃ F : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1, ∀ i,
      F '' range ((TopologicalFour.parallelCopy n i).comp
        ((TopologicalFour.reflection (!σ i)).comp TopologicalFour.whiteheadTube)) =
        ramifiedWhitehead σ i := by
  obtain ⟨F, hF⟩ := exists_homeomorph_whitehead σ
  refine ⟨F, fun i => ?_⟩
  have key (p) := hF i p ((TopologicalFour.parallelCopy n i).comp
    ((TopologicalFour.reflection (!σ i)).comp TopologicalFour.whiteheadTube) p) (by
      rw [tube_zero]
      cases σ i <;> simp [TopologicalFour.parallelCopy, TopologicalFour.whiteheadTube,
        TopologicalFour.reflection]) (by
      rw [tube_zero, centre_eq]
      cases σ i <;> simp [TopologicalFour.parallelCopy, TopologicalFour.whiteheadTube,
        TopologicalFour.turnedOffset, TopologicalFour.reflection, mirror, div_eq_mul_inv])
  ext x
  rw [mem_ramifiedWhitehead_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, key p⟩
  · rintro ⟨p, h1, h2⟩
    exact ⟨_, ⟨p, rfl⟩, Prod.ext ((key p).1.trans h1.symm) (Subtype.ext ((key p).2.trans h2.symm))⟩

/-! ### Doubles in a solid torus -/

variable {X : Type*} [TopologicalSpace X]

/-- The Bing doubles in a solid torus in terms of tubes of rectangles. -/
theorem isBingDouble_iff {T S : Set X} : TopologicalFour.IsBingDouble T S ↔
    ∃ (n : ℕ) (e : Circle × closedBall (0 : ℂ) 1 → X), n ≠ 0 ∧ IsEmbedding e ∧ range e = T ∧
      S = e '' ⋃ i, ramifiedBing n i := by
  have key (n : ℕ) (F : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1)
      (hF : ∀ i b, F '' range ((TopologicalFour.parallelCopy n i).comp
        (TopologicalFour.bingTube b)) = ramifiedBing n (i, b)) :
      F '' ⋃ i, ⋃ b, range ((TopologicalFour.parallelCopy n i).comp (TopologicalFour.bingTube b)) =
        ⋃ i, ramifiedBing n i := by
    simp only [image_iUnion, hF, iUnion_prod']
  constructor
  · rintro ⟨n, f, hn, hf, rfl, rfl⟩
    obtain ⟨F, hF⟩ := exists_homeomorph_ramifiedBing n
    refine ⟨n, f ∘ F.symm, hn.ne', hf.comp F.symm.isEmbedding, ?_, ?_⟩
    · rw [F.symm.surjective.range_comp]
    · rw [← key n F hF, image_comp, ← image_comp F.symm F, F.symm_comp_self, image_id]
  · rintro ⟨n, e, hn, he, rfl, rfl⟩
    obtain ⟨F, hF⟩ := exists_homeomorph_ramifiedBing n
    exact ⟨n, e ∘ F, Nat.pos_of_ne_zero hn, he.comp F.isEmbedding, F.surjective.range_comp e,
      by rw [image_comp, key n F hF]⟩

/-- The Whitehead doubles in a solid torus in terms of tubes of rectangles. -/
theorem isWhiteheadDouble_iff {T S : Set X} : TopologicalFour.IsWhiteheadDouble T S ↔
    ∃ (n : ℕ) (σ : Fin n → Bool) (e : Circle × closedBall (0 : ℂ) 1 → X), n ≠ 0 ∧ IsEmbedding e ∧
      range e = T ∧ S = e '' ⋃ j, ramifiedWhitehead σ j := by
  constructor
  · rintro ⟨n, f, s, hn, hf, rfl, rfl⟩
    obtain ⟨F, hF⟩ := exists_homeomorph_ramifiedWhitehead fun i => !s i
    simp only [Bool.not_not] at hF
    refine ⟨n, fun i => !s i, f ∘ F.symm, hn.ne', hf.comp F.symm.isEmbedding, ?_, ?_⟩
    · rw [F.symm.surjective.range_comp]
    · simp only [← hF]
      rw [← image_iUnion, image_comp, ← image_comp F.symm F, F.symm_comp_self, image_id]
  · rintro ⟨n, σ, e, hn, he, rfl, rfl⟩
    obtain ⟨F, hF⟩ := exists_homeomorph_ramifiedWhitehead σ
    refine ⟨n, e ∘ F, fun i => !σ i, Nat.pos_of_ne_zero hn, he.comp F.isEmbedding,
      F.surjective.range_comp e, ?_⟩
    simp only [← hF]
    rw [← image_iUnion, image_comp]

end Published3.BingWhitehead
