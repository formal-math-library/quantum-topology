/-
The vertices of a domain in a window that a family of circles passes.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Jumps

/-!
# Vertices in a window

Along a family of circles that passes a window a domain has the boundary of an edge.  The numbers of
the points of the two ends of the edge in the window differ by an alternating sum of the values of
the domain at the corners of the window.

## Main definitions

* `FurtherProofs.ContactClass.square Ψ`: the square of a window.

## Main results

* `FurtherProofs.ContactClass.IsGraphOn.sub_eq_of_hasEdgeJumps`: the formula.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open FloerAnalysis.HS
open Complex (I)
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S]

/-- The square about the centre of the window `Ψ`. -/
def square (Ψ : OpenPartialHomeomorph S ℂ) : Set S :=
  Ψ.symm '' {w | |w.re| ≤ 1 / 2 ∧ |w.im| ≤ 1 / 2}

/-- The corner of the square in the direction of `ω (1 + i)`. -/
def corner (Ψ : OpenPartialHomeomorph S ℂ) (ω : ℂ) : S :=
  Ψ.symm (ω * ((1 + I) / 2))

variable {Ψ : OpenPartialHomeomorph S ℂ} {ω : ℂ}

/-- The quarter turns. -/
theorem eq_of_pow_four_eq_one (hω : ω ^ 4 = 1) : ω = 1 ∨ ω = -1 ∨ ω = I ∨ ω = -I := by
  have h : (ω - 1) * (ω + 1) * ((ω - I) * (ω + I)) = 0 := by
    linear_combination hω - (ω ^ 2 - 1) * Complex.I_sq
  simpa [sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc] using h

/-- The square in the coordinates turned by quarter turns. -/
theorem mem_square_iff (hω : ω ^ 4 = 1) {p : S} : p ∈ square Ψ ↔
    ∃ x y : ℝ, |x| ≤ 1 / 2 ∧ |y| ≤ 1 / 2 ∧ Ψ.symm (ω * (x + y * I)) = p := by
  have h1 := eq_of_pow_four_eq_one hω
  constructor
  · rintro ⟨w, ⟨h2, h3⟩, rfl⟩
    rcases h1 with rfl | rfl | rfl | rfl
    · exact ⟨w.re, w.im, h2, h3, by rw [one_mul, Complex.re_add_im]⟩
    · exact ⟨-w.re, -w.im, by rwa [abs_neg], by rwa [abs_neg],
        congrArg _ (Complex.ext (by simp) (by simp))⟩
    · exact ⟨w.im, -w.re, h3, by rwa [abs_neg], congrArg _ (Complex.ext (by simp) (by simp))⟩
    · exact ⟨-w.im, w.re, by rwa [abs_neg], h2, congrArg _ (Complex.ext (by simp) (by simp))⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine mem_image_of_mem _ ?_
    rcases h1 with rfl | rfl | rfl | rfl <;> simp [-one_div, hx, hy]

variable {r : ℝ} {d : ℕ} {c : Fin d → Circle → S} {k : Fin d} {g θ : ℝ → ℝ}

/-- A passage takes less than a turn. -/
theorem IsPassage.lt_add_two_pi (h : IsPassage Ψ ω r c k g θ) (hΨ : Ψ.target = ball 0 1)
    (hω : ‖ω‖ = 1) (hr' : r ≤ 7 / 10) {x y : ℝ} (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) :
    θ y < θ x + 2 * π := by
  by_contra! hle
  have hxy : x ≤ y := (h.strictMonoOn.le_iff_le hx hy).1
      ((le_add_of_nonneg_right Real.two_pi_pos.le).trans hle)
  obtain ⟨z, hz, hzx⟩ := intermediate_value_Icc hxy h.continuous.continuousOn
    ⟨le_add_of_nonneg_right Real.two_pi_pos.le, hle⟩
  have hzr : z ∈ Icc (-r) r := ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
  have hball : ∀ x ∈ Icc (-r) r, ω * (x + g x * I) ∈ Ψ.symm.source := fun x hx =>
    show _ ∈ Ψ.target from hΨ ▸ mem_ball_of_abs_le hω ((abs_le.2 hx).trans hr')
      ((h.abs_lt x hx).le.trans (by norm_num))
  have h1 := h.apply_eq z hzr
  rw [hzx, Circle.exp_add, Circle.exp_two_pi, mul_one, h.apply_eq x hx] at h1
  have h2 := mul_left_cancel₀ (norm_ne_zero_iff.1 (hω.trans_ne one_ne_zero))
    (Ψ.symm.injOn (hball x hx) (hball z hzr) h1)
  have h3 : x = z := by simpa using congrArg Complex.re h2
  rw [← h3] at hzx
  linarith [Real.two_pi_pos]

variable [ChartedSpace ℂ S]

open Classical in
/-- The number of points of a tuple in the square, from the angles of its points. -/
theorem IsPassage.windowCount_eq (h : IsPassage Ψ ω r c k g θ) (hc : IsCurveFamily c)
    (hΨ : Ψ.target = ball 0 1) (hω : ω ^ 4 = 1) (hr : 1 / 2 < r) (hr' : r ≤ 7 / 10)
    {s : Fin d → ℝ} {x : SymmetricProductSpace S d}
    (hs : SymmetricProductSpace.mk (fun i => c i (Circle.exp (s i))) = x)
    (hx : ∀ t y : ℝ, |t| = 1 / 2 → |y| ≤ 1 / 2 →
      Ψ.symm (ω * (t + y * I)) ∉ SymmetricProductSpace.points x) :
    windowCount (θ (-(1 / 2))) (θ (1 / 2)) (s k) =
      if ∃ p ∈ SymmetricProductSpace.points x, p ∈ square Ψ then 1 else 0 := by
  have hω1 : ‖ω‖ = 1 := by
    have := congrArg norm hω
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by norm_num)).1 this
  have hmem : ∀ t : ℝ, |t| ≤ 1 / 2 → t ∈ Icc (-r) r := fun t ht => abs_le.1 (ht.trans hr.le)
  have hlo := hmem (-(1 / 2)) (by norm_num)
  have hhi := hmem (1 / 2) (by norm_num)
  have hlt := h.strictMonoOn hlo hhi (by norm_num)
  have hturn := h.lt_add_two_pi hΨ hω1 hr' hlo hhi
  subst hs
  split_ifs with hp
  · obtain ⟨p, hp, hpsq⟩ := hp
    obtain ⟨t, y, ht, hy, rfl⟩ := (mem_square_iff hω).1 hpsq
    obtain ⟨i, hi⟩ := SymmetricProductSpace.mem_points_mk.1 hp
    have hy' := (h.mem_iff t (hmem t ht) y (hmem y hy)).1 (hi ▸ mem_iUnion.2 ⟨i, mem_range_self _⟩)
    subst hy'
    rw [← h.apply_eq t (hmem t ht)] at hi
    obtain rfl : i = k := by
      by_contra hik
      exact disjoint_left.1 (hc.disjoint hik) ⟨_, hi⟩ (mem_range_self _)
    have ht' : |t| < 1 / 2 := lt_of_le_of_ne ht fun h' => hx t _ h' hy hp
    obtain ⟨h1, h2⟩ := abs_lt.1 ht'
    rw [windowCount_eq_of_exp_eq (hc.injective i hi)]
    exact windowCount_eq_one hturn ⟨(h.strictMonoOn hlo (hmem t ht) h1).le,
      h.strictMonoOn (hmem t ht) hhi h2⟩
  · set y := toIcoMod Real.two_pi_pos (θ (-(1 / 2))) (s k) with hy
    have he : Circle.exp y = Circle.exp (s k) := by
      rw [hy, toIcoMod, Circle.exp_eq_exp]
      exact ⟨-toIcoDiv Real.two_pi_pos (θ (-(1 / 2))) (s k), by simp [sub_eq_add_neg]⟩
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico Real.two_pi_pos (θ (-(1 / 2))) (s k)
    rw [← windowCount_eq_of_exp_eq he]
    refine windowCount_eq_zero hlt.le ⟨?_, h2⟩
    by_contra! hyl
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (by norm_num) h.continuous.continuousOn
      ⟨h1, hyl.le⟩
    have ht' : |t| ≤ 1 / 2 := abs_le.2 ht
    have h3 := h.apply_eq t (hmem t ht')
    rw [hty, he] at h3
    exact hp ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩, (mem_square_iff hω).2
      ⟨t, g t, ht', (h.abs_lt t (hmem t ht')).le.trans (by norm_num), h3.symm⟩⟩

variable [RiemannSurface S] {B : Set S} {f : S → ℤ} {x x' : SymmetricProductSpace S d}

open Classical in
/-- The formula for a passage. -/
private theorem IsPassage.sub_eq (h : IsPassage Ψ ω r c k g θ) (hc : IsCurveFamily c)
    (hΨ : IsWindow Ψ) (hω : ω ^ 4 = 1) (hr : 1 / 2 < r) (hr' : r ≤ 7 / 10) (hB : IsClosed B)
    (hBΨ : ∀ t y : ℝ, |t| = 1 / 2 → |y| ≤ 1 / 2 → Ψ.symm (ω * (t + y * I)) ∉ B)
    (hf : ∀ u ∈ (circleSet c ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet c ∪ B)ᶜ u, f v = f u)
    (hj : HasEdgeJumps f c B x x') (hx : ∀ p ∈ SymmetricProductSpace.points x, p ∈ B)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', p ∈ B) :
    ((if ∃ p ∈ SymmetricProductSpace.points x', p ∈ square Ψ then 1 else 0 : ℤ) -
      if ∃ p ∈ SymmetricProductSpace.points x, p ∈ square Ψ then 1 else 0) =
      f (corner Ψ (I * ω)) + f (corner Ψ (-(I * ω))) - f (corner Ψ ω) - f (corner Ψ (-ω)) := by
  have hω1 : ‖ω‖ = 1 := by
    have := congrArg norm hω
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by norm_num)).1 this
  obtain ⟨s, s', hs, hs', hjump⟩ := hj
  have hside : ∀ t : ℝ, |t| = 1 / 2 → f (Ψ.symm (ω * (t + (1 / 2 : ℝ) * I))) -
      f (Ψ.symm (ω * (t + (-(1 / 2) : ℝ) * I))) = crossCount (θ t) (s k) (s' k) := fun t ht => by
    have htr : t ∈ Ioo (-r) r := abs_lt.1 (ht.trans_lt hr)
    refine h.sub_eq_of_hasJump hc hΨ hω1 hr' htr hB hf (by norm_num) hr.le
      (fun y hy => hBΨ t y ht (abs_le.2 hy)) (hjump k _ ?_)
    rw [h.apply_eq t (Ioo_subset_Icc_self htr)]
    exact hBΨ t _ ht ((h.abs_lt t (Ioo_subset_Icc_self htr)).le.trans (by norm_num))
  have h1 := hside (1 / 2) (by norm_num)
  have h2 := hside (-(1 / 2)) (by norm_num)
  have h3 := crossCount_sub_crossCount (θ (-(1 / 2))) (θ (1 / 2)) (s k) (s' k)
  rw [h.windowCount_eq hc hΨ.target_eq hω hr hr' hs fun t y ht hy hp => hBΨ t y ht hy (hx _ hp),
    h.windowCount_eq hc hΨ.target_eq hω hr hr' hs' fun t y ht hy hp => hBΨ t y ht hy (hx' _ hp)]
    at h3
  have e1 : corner Ψ ω = Ψ.symm (ω * ((1 / 2 : ℝ) + (1 / 2 : ℝ) * I)) := by
    rw [corner]; push_cast; ring_nf
  have e2 : corner Ψ (-ω) = Ψ.symm (ω * ((-(1 / 2) : ℝ) + (-(1 / 2) : ℝ) * I)) := by
    rw [corner]; push_cast; ring_nf
  have e3 : corner Ψ (I * ω) = Ψ.symm (ω * ((-(1 / 2) : ℝ) + (1 / 2 : ℝ) * I)) :=
    congrArg Ψ.symm (by push_cast; linear_combination ω / 2 * Complex.I_sq)
  have e4 : corner Ψ (-(I * ω)) = Ψ.symm (ω * ((1 / 2 : ℝ) + (-(1 / 2) : ℝ) * I)) :=
    congrArg Ψ.symm (by push_cast; linear_combination -ω / 2 * Complex.I_sq)
  rw [e1, e2, e3, e4]
  linarith

open Classical in
/-- **The vertices in a window.**  Along a family that is a graph in the window let the function `f`
on the regions jump by the passages of an edge from `x` to `x'`, off the curves `B`, which stay away
from the two sides of the square that the graph crosses.  The numbers of points of `x'` and of `x`
in the square differ by an alternating sum of the values at the corners. -/
theorem IsGraphOn.sub_eq_of_hasEdgeJumps (h : IsGraphOn Ψ ω r (circleSet c) g)
    (hc : IsCurveFamily c) (hΨ : IsWindow Ψ) (hω : ω ^ 4 = 1) (hr : 1 / 2 < r) (hr' : r ≤ 7 / 10)
    (hB : IsClosed B)
    (hBΨ : ∀ t y : ℝ, |t| = 1 / 2 → |y| ≤ 1 / 2 → Ψ.symm (ω * (t + y * I)) ∉ B)
    (hf : ∀ u ∈ (circleSet c ∪ B)ᶜ, ∀ v ∈ connectedComponentIn (circleSet c ∪ B)ᶜ u, f v = f u)
    (hj : HasEdgeJumps f c B x x') (hx : ∀ p ∈ SymmetricProductSpace.points x, p ∈ B)
    (hx' : ∀ p ∈ SymmetricProductSpace.points x', p ∈ B) :
    ((if ∃ p ∈ SymmetricProductSpace.points x', p ∈ square Ψ then 1 else 0 : ℤ) -
      if ∃ p ∈ SymmetricProductSpace.points x, p ∈ square Ψ then 1 else 0) =
      f (corner Ψ (I * ω)) + f (corner Ψ (-(I * ω))) - f (corner Ψ ω) - f (corner Ψ (-ω)) := by
  have hω1 : ‖ω‖ = 1 := by
    have := congrArg norm hω
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by norm_num)).1 this
  obtain ⟨k, θ, h' | h'⟩ := h.exists_isPassage hc hΨ.target_eq hω1 (by linarith) hr'
  · exact h'.sub_eq hc hΨ hω hr hr' hB hBΨ hf hj hx hx'
  · rw [h'.sub_eq hc hΨ (by rwa [Even.neg_pow (by decide)]) hr hr' hB (fun t y ht hy => ?_) hf hj hx
      hx', neg_neg, mul_neg, neg_neg]
    · ring
    · have := hBΨ (-t) (-y) (by rwa [abs_neg]) (by rwa [abs_neg])
      rwa [show -ω * ((t : ℂ) + y * I) = ω * (((-t : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I) by
        push_cast; ring]

end FurtherProofs.ContactClass

end
