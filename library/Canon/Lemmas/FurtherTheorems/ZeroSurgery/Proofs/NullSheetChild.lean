/-
A sheet of class zero turns with a continuous function.
-/
import Canon.KnotFloer.Proofs.Fibred.CutGermChildren
import Canon.KnotFloer.Proofs.Fibred.TubeFacts
import Canon.Sutured.Floer.Proofs.Product.GermParts

/-!
# The turns of a sheet of class zero

The map of a sheet of class zero turns with a continuous function `t` on the piece, and the sheet is
where `t` is an integer.  A point just above a level is joined downwards across it, and a point off
the sheet to the edge of its child.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_joinedIn_below`
* `FurtherTheorems.ZeroSurgery.exists_joinedIn_of_turns`
* `FurtherTheorems.ZeroSurgery.exists_joinedIn_cutGerm_of_children`
-/

noncomputable section

open Set Filter Function Topology Real Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N}
  {φ : N → ℂ} {t : N → ℝ} {x : N} {k : ℤ} {a : ℝ}

section Turns

variable (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x)
include ht

/-- The parts of the sheet map by its turns from a level. -/
theorem re_im_of_turns (hx : 0 ≤ P.height x) (k : ℤ) :
    (φ x).re = cos (2 * π * (t x - k)) ∧ (φ x).im = sin (2 * π * (t x - k)) := by
  have h : 2 * π * (t x - k) = 2 * π * t x - k * (2 * π) := by ring
  rw [← ht x hx, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h,
    cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- The sheet is where the turns are integers. -/
theorem eq_one_of_turns (hx : 0 ≤ P.height x) (h : t x = k) : φ x = 1 := by
  obtain ⟨h1, h2⟩ := re_im_of_turns ht hx k
  exact Complex.ext (by simp [h1, h]) (by simp [h2, h])

/-- Between two levels the points are off the sheet. -/
theorem mem_cutInterior_of_turns (hx : 0 < P.height x) (h₁ : k < t x) (h₂ : t x < k + 1) :
    x ∈ cutInterior P φ := by
  refine ⟨hx, fun h => ?_⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Subtype.ext ((ht x hx.le).trans h))
  rw [mul_left_cancel₀ two_pi_pos.ne' (hn.trans (mul_comm _ _))] at h₁ h₂
  have h3 : k < n := by exact_mod_cast h₁
  have h4 : n < k + 1 := by exact_mod_cast h₂
  omega

/-- Just above the sheet the turns are just above a level. -/
theorem lt_add_of_mem_collarAbove (ha : a ∈ Ioo (0 : ℝ) (1 / 4))
    (hx : x ∈ collarAbove P φ (sin (2 * π * a))) (hxk : t x ∈ Ioo (k : ℝ) (k + 1)) :
    t x < k + a := by
  obtain ⟨hx0, hre, him⟩ := hx
  obtain ⟨h1, h2⟩ := re_im_of_turns ht hx0.le k
  rw [h1] at hre
  rw [h2] at him
  have hπ := pi_pos
  set s := t x - k
  have hs : 0 < s ∧ s < 1 := ⟨by linarith [hxk.1], by linarith [hxk.2]⟩
  by_contra! hle
  have has : a ≤ s := by linarith
  rcases le_total s (1 / 4) with h | h
  · exact him.2.not_ge (sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [ha.1]) (by nlinarith)
      (by nlinarith))
  · rcases le_total s (3 / 4) with h' | h'
    · exact hre.not_ge (cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
    · have h3 : sin (2 * π * s) = sin (2 * π * s - 2 * π) := (sin_sub_two_pi _).symm
      exact him.1.not_ge (h3 ▸ sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith))

end Turns

/-- A path off the sheet stays between two levels. -/
theorem mem_Ioo_of_path_cutInterior (htc : Continuous t)
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x) {y : N} (p : Path x y)
    (hp : ∀ u, p u ∈ cutInterior P φ) (hx : t x ∈ Ioo (k : ℝ) (k + 1)) (u : I) :
    t (p u) ∈ Ioo (k : ℝ) (k + 1) := by
  have hne (j : ℤ) : (j : ℝ) ∉ range (t ∘ p) := by
    rintro ⟨v, hv⟩
    exact (hp v).2 (eq_one_of_turns ht (hp v).1.le hv)
  have hc := (isPreconnected_range (htc.comp p.continuous)).ordConnected
  have h0 : t x ∈ range (t ∘ p) := ⟨0, by simp⟩
  refine ⟨not_le.1 fun h => hne k (hc.out (mem_range_self u) h0 ⟨h, hx.1.le⟩),
    not_le.1 fun h => hne (k + 1) (hc.out h0 (mem_range_self u) ?_)⟩
  push_cast
  exact ⟨hx.2.le, h⟩

/-- **Down the levels.**  If each point on a level or just above it is joined to a point below the
level, and each point between two levels to a point of `U` or to one just above the lower level,
then each point below a level is joined to `U` below the level. -/
theorem exists_joinedIn_of_turns {U : Set N} (htc : Continuous t) (ha : 0 < a) (ha' : a ≤ 1)
    (hbelow : ∀ (k : ℤ) (x : N), 0 < P.height x → (k : ℝ) ≤ t x → t x < k + a →
      ∃ y, t y < k ∧ JoinedIn {z | 0 < P.height z ∧ t z < k + a} x y)
    (hstep : ∀ (k : ℤ) (x : N), 0 < P.height x → (k : ℝ) < t x → t x < k + 1 →
      ∃ z, (z ∈ U ∨ t z < k + a) ∧ JoinedIn {w | 0 < P.height w ∧ t w < k + 1} x z)
    (k : ℤ) (x : N) (hx : 0 < P.height x) (hxk : t x < k) :
    ∃ z ∈ U, JoinedIn {w | 0 < P.height w ∧ t w < k} x z := by
  obtain ⟨b, hb⟩ := P.isCompact_side.bddBelow_image htc.continuousOn
  suffices key : ∀ (n : ℕ) (k : ℤ) (x : N), 0 < P.height x → t x < k → k ≤ ⌊b⌋ + n →
      ∃ z ∈ U, JoinedIn {w | 0 < P.height w ∧ t w < k} x z from
    key (k - ⌊b⌋).toNat k x hx hxk (by omega)
  intro n
  induction n with
  | zero =>
    intro k x hx hxk hn
    have h1 : b ≤ t x := hb (mem_image_of_mem t (show x ∈ P.side from hx.le))
    have h2 : (k : ℝ) ≤ ⌊b⌋ := by exact_mod_cast hn.trans (by simp)
    linarith [Int.floor_le b]
  | succ n ih =>
    intro k x hx hxk hn
    -- a point just above the lower level, or below it
    have hlow (x) (hx : 0 < P.height x) (hxa : t x < (k - 1 : ℤ) + a) :
        ∃ z ∈ U, JoinedIn {w | 0 < P.height w ∧ t w < k} x z := by
      have h1 : ((k - 1 : ℤ) : ℝ) + a ≤ k := by push_cast; linarith
      rcases lt_or_ge (t x) (k - 1 : ℤ) with h | h
      · obtain ⟨z, hz, hxz⟩ := ih (k - 1) x hx h (by push_cast at hn ⊢; linarith)
        exact ⟨z, hz, hxz.mono fun w hw => ⟨hw.1, by linarith [hw.2]⟩⟩
      · obtain ⟨y, hy, hxy⟩ := hbelow (k - 1) x hx h hxa
        obtain ⟨z, hz, hyz⟩ := ih (k - 1) y hxy.target_mem.1 hy (by push_cast at hn ⊢; linarith)
        exact ⟨z, hz, JoinedIn.trans (hxy.mono fun w hw => ⟨hw.1, by linarith [hw.2]⟩)
          (hyz.mono fun w hw => ⟨hw.1, by linarith [hw.2]⟩)⟩
    rcases lt_or_ge (t x) ((k - 1 : ℤ) + a) with h | h
    · exact hlow x hx h
    have h1 : ((k - 1 : ℤ) : ℝ) + 1 = k := by push_cast; ring
    obtain ⟨z, hz, hxz⟩ := hstep (k - 1) x hx (by linarith) (by linarith)
    rw [h1] at hxz
    rcases hz with hz | hz
    · exact ⟨z, hz, hxz⟩
    · obtain ⟨y, hy, hzy⟩ := hlow z hxz.target_mem.1 hz
      exact ⟨y, hy, hxz.trans hzy⟩

variable [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- **Across a level.**  A point on a level of the turns or just above it is joined to a point below
the level without rising further. -/
theorem exists_joinedIn_below (hφ : P.IsSheet φ) (htc : Continuous t)
    (ht : ∀ x, 0 ≤ P.height x → Circle.exp (2 * π * t x) = φ x) :
    ∃ e > (0 : ℝ), ∀ a ∈ Ioo (0 : ℝ) (1 / 4), sin (2 * π * a) ≤ e →
      ∀ (k : ℤ) (x : N), 0 < P.height x → (k : ℝ) ≤ t x → t x < k + a →
        ∃ y, t y < k ∧ JoinedIn {z | 0 < P.height z ∧ t z < k + a} x y := by
  have hπ := pi_pos
  obtain ⟨e, he, h⟩ := exists_collarPush hφ
  refine ⟨e, he, fun a ha hae k x hx hk hka => ?_⟩
  have hs : 0 < sin (2 * π * a) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith [ha.1]) (by nlinarith [ha.2])
  set s := sin (2 * π * a)
  obtain ⟨F, hF, hF0, -, hFT⟩ := h s ⟨hs, hae⟩ (fun x => max 0 ((φ x).im + s / 2))
    (continuous_const.max ((Complex.continuous_im.comp hφ.contMDiff.continuous).add
      continuous_const)) fun x hx => by
        obtain ⟨h1, h2⟩ := abs_lt.1 hx.2.2
        exact ⟨le_max_left _ _, max_lt (by linarith) (by linarith)⟩
  obtain ⟨h1, h2⟩ := re_im_of_turns ht hx.le k
  have hxT : x ∈ openTube P φ s := by
    refine ⟨hx, h1 ▸ cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith [ha.2]⟩, ?_⟩
    rw [h2, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [ha.2]))]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) (by nlinarith [ha.2]) (by nlinarith)
  -- the turns do not rise to the top
  have hlt (u : I) : t (F (u, x)) < k + a := by
    by_contra! hle
    obtain ⟨v, hv⟩ : ∃ v : I, t (F (v, x)) = k + a := by
      refine mem_range_of_exists_le_of_exists_ge (f := fun v : I => t (F (v, x)))
        (htc.comp (hF.comp (by fun_prop))) ⟨0, ?_⟩ ⟨u, hle⟩
      rw [hF0]
      exact hka.le
    obtain ⟨hT, -⟩ := hFT v x hxT
    have h3 := (re_im_of_turns ht hT.1.le k).2
    rw [hv, add_sub_cancel_left] at h3
    exact (lt_of_abs_lt hT.2.2).ne h3
  obtain ⟨hT, him, -⟩ := hFT 1 x hxT
  refine ⟨F (1, x), not_le.1 fun hle => ?_, ⟨⟨⟨fun u => F (u, x), hF.comp (by fun_prop)⟩, hF0 x,
    rfl⟩, fun u => ⟨(hFT u x hxT).1.1, hlt u⟩⟩⟩
  have h3 := (re_im_of_turns ht hT.1.le k).2
  have h4 : 0 ≤ (φ (F (1, x))).im := h3 ▸ sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg (by positivity) (by linarith)) (by nlinarith [hlt 1, ha.2])
  rw [him, Icc.coe_one, one_mul] at h4
  linarith [le_max_right 0 ((φ x).im + s / 2)]

/-- **Down to the edge of the child.**  If the children have points of `R₋` off the sutures, each
point off the sheet is joined to the germ of the rounded cuts off the sheet. -/
theorem exists_joinedIn_cutGerm_of_children (hφ : P.IsSheet φ)
    (hne : ∀ P', P.IsChild φ P' → ∃ y ∈ P'.edge, P'.sign y < 0) {δ : ℝ} (hδ : 0 < δ)
    (hx : x ∈ cutInterior P φ) : ∃ y ∈ cutGerm P φ δ, JoinedIn (cutInterior P φ) x y := by
  have h0 : 0 < cutGauge φ x * P.height x := mul_pos (cutGauge_pos_of_ne hx.2) hx.1
  obtain ⟨ε, hεη, hε⟩ := hφ.exists_isAdmissibleWidth
    (η := min (δ / 2) (cutGauge φ x * P.height x)) (by positivity)
  obtain ⟨h1, h2⟩ := le_min_iff.1 hεη
  obtain ⟨P', hP', hside⟩ := hφ.exists_isChildOfWidth hε (x := x) (sub_nonneg.2 h2)
  obtain ⟨y, hy, hys⟩ := hne P' ⟨ε, hP'⟩
  have hsub : P'.side ⊆ cutInterior P φ := fun z hz =>
    ⟨(hP'.side_subset hz).1, fun h => (hP'.side_subset hz).2 ⟨(hP'.side_subset hz).1.le, h⟩⟩
  have hy' : y ∈ P'.side := (show P'.height y = 0 from hy).ge
  have hyc : cutGauge φ y * P.height y = ε :=
    sub_eq_zero.1 ((hP'.height_eq hy').symm.trans hy)
  obtain ⟨h3, h4⟩ := hP'.2.2.2.1 y hy
  exact ⟨y, ⟨hyc ▸ ⟨hε.1, by linarith⟩, (not_lt.1 fun h => hys.not_gt (h3.2 h)).lt_of_ne fun h =>
    hys.ne (h4.2 h)⟩, ((isPathConnected_side P').joinedIn x
      (hside ▸ mem_connectedComponentIn (sub_nonneg.2 h2)) y hy').mono hsub⟩

end FurtherTheorems.ZeroSurgery
