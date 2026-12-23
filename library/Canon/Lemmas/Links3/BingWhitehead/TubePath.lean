/-
The solid tori of Bing and Whitehead doubles: from ellipses to rectangles.
-/
import Canon.Lemmas.Links3.Topology.TubeIsotopy
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# From the tubes of ellipses to the tubes of rectangles

The components of a Bing double and the Whitehead doubles can be described as tubes of ellipses or
as neighbourhoods of the boundaries of rectangles.  On the way from the first to the second the
frames of the tubes are unit spheres of norms between the round one and that of a square, with half
axes that change their lengths.  The tubes stay embedded and disjoint, so by Lipschitz isotopy
extension a homeomorphism of the solid torus carries the first to the second.
-/

noncomputable section

open Set Metric Filter Topology Real

namespace Published3.TubeIsotopy

/-! ### Frames between a circle and a square -/

/-- A norm of the plane that goes from the round one to that of the square. -/
def frameNorm (s : ℝ) (q : ℂ) : ℝ := (1 - s) * ‖q‖ + s * max |q.re| |q.im|

variable {s : ℝ}

theorem frameNorm_mono (hs : s ∈ Icc (0 : ℝ) 1) {q p : ℂ} (h1 : |q.re| ≤ |p.re|)
    (h2 : |q.im| ≤ |p.im|) : frameNorm s q ≤ frameNorm s p := by
  have h3 : ‖q‖ ≤ ‖p‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    exact add_le_add (abs_le_iff_mul_self_le.1 h1) (abs_le_iff_mul_self_le.1 h2)
  exact add_le_add (mul_le_mul_of_nonneg_left h3 (by linarith [hs.2]))
    (mul_le_mul_of_nonneg_left (max_le_max h1 h2) hs.1)

theorem frameNorm_smul {k : ℝ} (hk : 0 ≤ k) (q : ℂ) : frameNorm s (k * q) = k * frameNorm s q := by
  rw [frameNorm, frameNorm, norm_mul, Complex.norm_real, norm_of_nonneg hk, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_nonneg hk, ← mul_max_of_nonneg _ _ hk]
  ring

theorem frameNorm_add_le (hs : s ∈ Icc (0 : ℝ) 1) (q p : ℂ) :
    frameNorm s (q + p) ≤ frameNorm s q + frameNorm s p := by
  have h1 : max |(q + p).re| |(q + p).im| ≤ max |q.re| |q.im| + max |p.re| |p.im| :=
    max_le ((abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((abs_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  have h2 := mul_le_mul_of_nonneg_left (norm_add_le q p) (by linarith [hs.2] : 0 ≤ 1 - s)
  have h3 := mul_le_mul_of_nonneg_left h1 hs.1
  simp only [frameNorm]
  linarith

theorem frameNorm_le (hs : s ∈ Icc (0 : ℝ) 1) (q : ℂ) : frameNorm s q ≤ ‖q‖ := by
  have h1 : max |q.re| |q.im| ≤ ‖q‖ := max_le (Complex.abs_re_le_norm q) (Complex.abs_im_le_norm q)
  have h3 := mul_le_mul_of_nonneg_left h1 hs.1
  simp only [frameNorm]
  linarith

theorem max_le_frameNorm (hs : s ∈ Icc (0 : ℝ) 1) (q : ℂ) : max |q.re| |q.im| ≤ frameNorm s q := by
  have h1 : max |q.re| |q.im| ≤ ‖q‖ := max_le (Complex.abs_re_le_norm q) (Complex.abs_im_le_norm q)
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith [hs.2] : 0 ≤ 1 - s)
  simp only [frameNorm]
  linarith

/-- Two points on frames of different sizes have a positive distance. -/
theorem sub_one_le_of_frameNorm_eq (hs : s ∈ Icc (0 : ℝ) 1) {q p : ℂ} (hq : frameNorm s q = 1)
    (hp : frameNorm s p = 1) {L M B D k : ℝ} (hL : 0 < L) (hB : 0 < B) (hk : 1 ≤ k)
    (h1 : k * L ≤ M) (h2 : k * B ≤ D) :
    k - 1 ≤ |M * p.re - L * q.re| / L + |D * p.im - B * q.im| / B := by
  have hM : 0 < M := by nlinarith
  have hD : 0 < D := by nlinarith
  have e1 : frameNorm s (k * p) ≤ frameNorm s ⟨M / L * p.re, D / B * p.im⟩ := by
    refine frameNorm_mono hs ?_ ?_
    · rw [Complex.re_ofReal_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ k),
        abs_of_pos (div_pos hM hL)]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hL).2 h1) (abs_nonneg _)
    · rw [Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ k),
        abs_of_pos (div_pos hD hB)]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hB).2 h2) (abs_nonneg _)
  have e2 : (⟨M / L * p.re, D / B * p.im⟩ : ℂ) =
      q + ⟨(M * p.re - L * q.re) / L, (D * p.im - B * q.im) / B⟩ := by
    refine Complex.ext ?_ ?_
    · simp only [Complex.add_re]
      field_simp
      ring
    · simp only [Complex.add_im]
      field_simp
      ring
  rw [e2, frameNorm_smul (by linarith : 0 ≤ k), hp, mul_one] at e1
  have e3 := (frameNorm_le hs _).trans (Complex.norm_le_abs_re_add_abs_im
    (⟨(M * p.re - L * q.re) / L, (D * p.im - B * q.im) / B⟩ : ℂ))
  simp only [abs_div, abs_of_pos hL, abs_of_pos hB] at e3
  linarith [frameNorm_add_le hs q ⟨(M * p.re - L * q.re) / L, (D * p.im - B * q.im) / B⟩]

/-! ### The tubes -/

/-- The half length of the frames of a tube. -/
def halfLength (a b s ρ : ℝ) : ℝ := (1 - s) * (a + ρ / 16) + s * (π * (b + ρ / 32))

/-- The half width of the frames of a tube. -/
def halfWidth (s ρ : ℝ) : ℝ := (1 - s) * (1 / 2 + ρ / 16) + s * (1 / 8 + ρ / 32)

/-- The half thickness of a tube. -/
def halfHeight (s : ℝ) : ℝ := (1 - s) / 16 + s / 32

/-- The tubes between the tube of an ellipse and that of the boundary of a rectangle. -/
def tube (a b s : ℝ) (p : Circle × closedBall (0 : ℂ) 1) : ℝ × ℂ :=
  (halfLength a b s (p.2 : ℂ).re * ((p.1 : ℂ).re / frameNorm s p.1),
    ⟨halfWidth s (p.2 : ℂ).re * ((p.1 : ℂ).im / frameNorm s p.1), halfHeight s * (p.2 : ℂ).im⟩)

theorem abs_re_le_one (v : closedBall (0 : ℂ) 1) : |(v : ℂ).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 v.2)

theorem abs_im_le_one (v : closedBall (0 : ℂ) 1) : |(v : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 v.2)

theorem half_le_frameNorm (hs : s ∈ Icc (0 : ℝ) 1) (z : Circle) : 1 / 2 ≤ frameNorm s z := by
  refine le_trans ?_ (max_le_frameNorm hs z)
  by_contra! h
  have h1 := (le_max_left _ _).trans_lt h
  have h2 := (le_max_right _ _).trans_lt h
  have h3 := Complex.norm_le_abs_re_add_abs_im (z : ℂ)
  rw [Circle.norm_coe] at h3
  linarith

theorem frameNorm_div (hs : s ∈ Icc (0 : ℝ) 1) (z : Circle) :
    frameNorm s (z / (frameNorm s z : ℝ)) = 1 := by
  have h := half_le_frameNorm hs z
  rw [div_eq_inv_mul, ← Complex.ofReal_inv, frameNorm_smul (by positivity),
    inv_mul_cancel₀ (by linarith)]

variable {a b : ℝ}

theorem halfLength_mem (hs : s ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (2 : ℝ) 4)
    (hb : b ∈ Icc (5 / 8 : ℝ) (9 / 8)) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    halfLength a b s ρ ∈ Icc (1 : ℝ) 5 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hρ
  have h3 := pi_gt_three
  have h4 := pi_le_four
  have e1 : π * (b + ρ / 32) ∈ Icc (1 : ℝ) 5 := by
    constructor
    · nlinarith [hb.1]
    · nlinarith [hb.2, hb.1]
  have e2 : a + ρ / 16 ∈ Icc (1 : ℝ) 5 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have h5 : 0 ≤ 1 - s := by linarith [hs.2]
  constructor
  · have := add_le_add (mul_le_mul_of_nonneg_left e2.1 h5) (mul_le_mul_of_nonneg_left e1.1 hs.1)
    simp only [halfLength]
    linarith
  · have := add_le_add (mul_le_mul_of_nonneg_left e2.2 h5) (mul_le_mul_of_nonneg_left e1.2 hs.1)
    simp only [halfLength]
    linarith

theorem halfWidth_mem (hs : s ∈ Icc (0 : ℝ) 1) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    halfWidth s ρ ∈ Icc (3 / 32 : ℝ) (9 / 16) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hρ
  obtain ⟨h3, h4⟩ := hs
  simp only [halfWidth]
  constructor <;> nlinarith

theorem halfLength_sub (s ρ ρ' : ℝ) : halfLength a b s ρ' - halfLength a b s ρ =
    ((1 - s) / 16 + s * π / 32) * (ρ' - ρ) := by
  simp only [halfLength]
  ring

theorem halfWidth_sub (s ρ ρ' : ℝ) : halfWidth s ρ' - halfWidth s ρ =
    ((1 - s) / 16 + s / 32) * (ρ' - ρ) := by
  simp only [halfWidth]
  ring

/-- The position of a point of a tube determines the coordinate across the frames. -/
theorem sub_re_le_tube (hs : s ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (2 : ℝ) 4)
    (hb : b ∈ Icc (5 / 8 : ℝ) (9 / 8)) {p q : Circle × closedBall (0 : ℂ) 1}
    (h : (p.2 : ℂ).re ≤ (q.2 : ℂ).re) :
    (q.2 : ℂ).re - (p.2 : ℂ).re ≤ 1200 * dist (tube a b s p) (tube a b s q) := by
  set L := halfLength a b s (p.2 : ℂ).re
  set M := halfLength a b s (q.2 : ℂ).re
  set B := halfWidth s (p.2 : ℂ).re
  set D := halfWidth s (q.2 : ℂ).re
  set r := (q.2 : ℂ).re - (p.2 : ℂ).re
  have hr : 0 ≤ r := sub_nonneg.2 h
  obtain ⟨hL1, hL2⟩ := halfLength_mem hs ha hb (abs_re_le_one p.2)
  obtain ⟨hB1, hB2⟩ := halfWidth_mem hs (abs_re_le_one p.2)
  have e1 : M - L = ((1 - s) / 16 + s * π / 32) * r := halfLength_sub ..
  have e2 : D - B = ((1 - s) / 16 + s / 32) * r := halfWidth_sub ..
  have h3 : 1 / 16 ≤ (1 - s) / 16 + s * π / 32 := by nlinarith [pi_gt_three, hs.1]
  have h4 : 1 / 32 ≤ (1 - s) / 16 + s / 32 := by linarith [hs.2]
  have h5 := sub_one_le_of_frameNorm_eq (k := 1 + r / 100) (L := L) (M := M) (B := B) (D := D) hs
    (frameNorm_div hs p.1) (frameNorm_div hs q.1) (by linarith) (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  have h6 : |M * ((q.1 : ℂ) / (frameNorm s q.1 : ℝ)).re - L * ((p.1 : ℂ) /
      (frameNorm s p.1 : ℝ)).re| ≤ dist (tube a b s p) (tube a b s q) := by
    rw [dist_comm, Complex.div_ofReal_re, Complex.div_ofReal_re, ← Real.dist_eq]
    exact le_max_left _ _
  have h7 : |D * ((q.1 : ℂ) / (frameNorm s q.1 : ℝ)).im - B * ((p.1 : ℂ) /
      (frameNorm s p.1 : ℝ)).im| ≤ dist (tube a b s p) (tube a b s q) := by
    rw [dist_comm, Complex.div_ofReal_im, Complex.div_ofReal_im]
    refine le_trans ?_ (le_max_right _ _)
    rw [dist_eq_norm]
    exact Complex.abs_re_le_norm ((tube a b s q).2 - (tube a b s p).2)
  set d := dist (tube a b s p) (tube a b s q)
  have hd : 0 ≤ d := dist_nonneg
  have h8 := (div_le_self (abs_nonneg _) hL1).trans h6
  have h9 := (div_le_div_of_nonneg_right h7 (by linarith : 0 ≤ B)).trans
    (div_le_div_of_nonneg_left hd (by norm_num) hB1)
  rw [div_div_eq_mul_div] at h9
  linarith

/-- A tube is determined by its positions in a Lipschitz way. -/
theorem dist_le_tube (hs : s ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (2 : ℝ) 4)
    (hb : b ∈ Icc (5 / 8 : ℝ) (9 / 8)) (p q : Circle × closedBall (0 : ℂ) 1) :
    dist p q ≤ 100000 * dist (tube a b s p) (tube a b s q) := by
  have hd : 0 ≤ dist (tube a b s p) (tube a b s q) := dist_nonneg
  have e1 : |(q.2 : ℂ).re - (p.2 : ℂ).re| ≤ 1200 * dist (tube a b s p) (tube a b s q) := by
    rcases le_total (p.2 : ℂ).re (q.2 : ℂ).re with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact sub_re_le_tube hs ha hb h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), dist_comm]
      exact sub_re_le_tube hs ha hb h
  obtain ⟨hL1, hL2⟩ := halfLength_mem hs ha hb (abs_re_le_one p.2)
  obtain ⟨hB1, hB2⟩ := halfWidth_mem hs (abs_re_le_one p.2)
  have e2 := halfLength_sub (a := a) (b := b) s (p.2 : ℂ).re (q.2 : ℂ).re
  have e3 := halfWidth_sub s (p.2 : ℂ).re (q.2 : ℂ).re
  have h6 : |halfLength a b s (p.2 : ℂ).re * ((p.1 : ℂ).re / frameNorm s p.1) -
      halfLength a b s (q.2 : ℂ).re * ((q.1 : ℂ).re / frameNorm s q.1)| ≤
      dist (tube a b s p) (tube a b s q) := by
    rw [← Real.dist_eq]
    exact le_max_left _ _
  have h7 : |halfWidth s (p.2 : ℂ).re * ((p.1 : ℂ).im / frameNorm s p.1) -
      halfWidth s (q.2 : ℂ).re * ((q.1 : ℂ).im / frameNorm s q.1)| ≤
      dist (tube a b s p) (tube a b s q) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [dist_eq_norm]
    exact Complex.abs_re_le_norm ((tube a b s p).2 - (tube a b s q).2)
  have h8 : |halfHeight s * (p.2 : ℂ).im - halfHeight s * (q.2 : ℂ).im| ≤
      dist (tube a b s p) (tube a b s q) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [dist_eq_norm]
    exact Complex.abs_im_le_norm ((tube a b s p).2 - (tube a b s q).2)
  set d := dist (tube a b s p) (tube a b s q)
  set L := halfLength a b s (p.2 : ℂ).re
  set M := halfLength a b s (q.2 : ℂ).re
  set B := halfWidth s (p.2 : ℂ).re
  set D := halfWidth s (q.2 : ℂ).re
  have hn (z : Circle) : |(z : ℂ).re / frameNorm s z| ≤ 1 ∧ |(z : ℂ).im / frameNorm s z| ≤ 1 := by
    have h1 := half_le_frameNorm hs z
    have h2 := max_le_frameNorm hs z
    rw [abs_div, abs_div, abs_of_nonneg (by linarith : 0 ≤ frameNorm s z),
      div_le_one (by linarith), div_le_one (by linarith)]
    exact ⟨(le_max_left _ _).trans h2, (le_max_right _ _).trans h2⟩
  have hML : |M - L| ≤ |(q.2 : ℂ).re - (p.2 : ℂ).re| := by
    rw [e2, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
    · nlinarith [pi_pos, hs.1, hs.2]
    · nlinarith [pi_le_four, hs.1, hs.2]
  have hDB : |D - B| ≤ |(q.2 : ℂ).re - (p.2 : ℂ).re| := by
    rw [e3, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩)
  have key {L M x y : ℝ} (h0 : 0 < L) (hy : |y| ≤ 1) (h1 : |L * x - M * y| ≤ d)
      (h2 : |M - L| ≤ 1200 * d) : L * |x - y| ≤ 1201 * d := by
    have h3 : L * |x - y| = |L * (x - y)| := by rw [abs_mul, abs_of_pos h0]
    rw [h3, show L * (x - y) = (L * x - M * y) + (M - L) * y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [abs_nonneg (M - L), abs_nonneg y]
  have hX := key (by linarith) (hn q.1).1 h6 (hML.trans e1)
  have hY := key (by linarith) (hn q.1).2 h7 (hDB.trans e1)
  refine max_le ?_ ?_
  · have h1 (z : Circle) : ‖(z : ℂ) / (frameNorm s z : ℝ)‖ = (frameNorm s z)⁻¹ ∧
        1 ≤ (frameNorm s z)⁻¹ := by
      have h1 := half_le_frameNorm hs z
      have h2 := frameNorm_le hs z
      rw [Circle.norm_coe] at h2
      rw [norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (by linarith), one_div]
      exact ⟨rfl, (one_le_inv₀ (by linarith)).2 h2⟩
    set u : ℂ := (p.1 : ℂ) / (frameNorm s p.1 : ℝ) with hu
    set w : ℂ := (q.1 : ℂ) / (frameNorm s q.1 : ℝ) with hw
    have h2 : ‖u - w‖ ≤ 20000 * d := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, hu, hw, Complex.div_ofReal_re, Complex.div_ofReal_re,
        Complex.div_ofReal_im, Complex.div_ofReal_im]
      nlinarith [abs_nonneg ((p.1 : ℂ).re / frameNorm s p.1 - (q.1 : ℂ).re / frameNorm s q.1),
        abs_nonneg ((p.1 : ℂ).im / frameNorm s p.1 - (q.1 : ℂ).im / frameNorm s q.1)]
    have h3 (z : Circle) : (z : ℂ) / (frameNorm s z : ℝ) =
        (‖(z : ℂ) / (frameNorm s z : ℝ)‖ : ℝ) * z := by
      rw [(h1 z).1, div_eq_inv_mul, Complex.ofReal_inv]
    have h4 : (‖u‖ : ℂ) * (p.1 - q.1) = (u - w) + ((‖w‖ - ‖u‖ : ℝ) : ℂ) * q.1 := by
      have h5 : u = (‖u‖ : ℝ) * p.1 := h3 p.1
      have h6 : w = (‖w‖ : ℝ) * q.1 := h3 q.1
      push_cast
      linear_combination -h5 + h6
    have h5 := congrArg norm h4
    rw [norm_mul, Complex.norm_real, norm_norm] at h5
    have h6 := norm_add_le (u - w) (((‖w‖ - ‖u‖ : ℝ) : ℂ) * q.1)
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h6
    have h7 := abs_norm_sub_norm_le u w
    have h8 : 1 ≤ ‖u‖ := (h1 p.1).2.trans_eq (h1 p.1).1.symm
    rw [dist_circle]
    nlinarith [norm_nonneg ((p.1 : ℂ) - q.1)]
  · rw [Subtype.dist_eq, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im, abs_sub_comm]
    rw [← mul_sub, abs_mul] at h8
    have h9 : 1 / 32 ≤ |halfHeight s| := by
      refine le_trans ?_ (le_abs_self _)
      simp only [halfHeight]
      linarith [hs.2]
    nlinarith [abs_nonneg ((p.2 : ℂ).im - (q.2 : ℂ).im)]

/-! ### The tubes as Lipschitz paths -/

namespace IsLipschitzPath

theorem time {P : Type*} [PseudoMetricSpace P] : IsLipschitzPath fun s (_ : P) => s :=
  of_time (C := 1) (fun s hs => by rw [norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2)
    fun s _ t _ => by rw [one_mul, norm_eq_abs]

theorem one_sub_time {P : Type*} [PseudoMetricSpace P] : IsLipschitzPath fun s (_ : P) => 1 - s :=
  of_time (C := 1) (fun s hs => by
      rw [norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
      linarith [hs.1]) fun s _ t _ => by
    rw [one_mul, norm_eq_abs, sub_sub_sub_cancel_left, abs_sub_comm]

theorem const {P A : Type*} [PseudoMetricSpace P] [NormedRing A] (c : A) :
    IsLipschitzPath fun _ (_ : P) => c :=
  of_lipschitz (C := ‖c‖) (fun _ => le_rfl) fun p q => by
    rw [sub_self, norm_zero]
    positivity

theorem disc_re : IsLipschitzPath fun _ (p : Circle × closedBall (0 : ℂ) 1) => (p.2 : ℂ).re :=
  of_lipschitz (C := 1) (fun p => abs_re_le_one p.2) fun p q => by
    rw [one_mul, norm_eq_abs, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((dist_eq_norm _ _).symm.trans_le (le_max_right _ _))

theorem disc_im : IsLipschitzPath fun _ (p : Circle × closedBall (0 : ℂ) 1) => (p.2 : ℂ).im :=
  of_lipschitz (C := 1) (fun p => abs_im_le_one p.2) fun p q => by
    rw [one_mul, norm_eq_abs, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((dist_eq_norm _ _).symm.trans_le (le_max_right _ _))

theorem circle_re : IsLipschitzPath fun _ (p : Circle × closedBall (0 : ℂ) 1) => (p.1 : ℂ).re :=
  of_lipschitz (C := 1) (fun p => (Complex.abs_re_le_norm _).trans p.1.norm_coe.le) fun p q => by
    rw [one_mul, norm_eq_abs, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((dist_circle _ _).symm.trans_le (le_max_left _ _))

theorem circle_im : IsLipschitzPath fun _ (p : Circle × closedBall (0 : ℂ) 1) => (p.1 : ℂ).im :=
  of_lipschitz (C := 1) (fun p => (Complex.abs_im_le_norm _).trans p.1.norm_coe.le) fun p q => by
    rw [one_mul, norm_eq_abs, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((dist_circle _ _).symm.trans_le (le_max_left _ _))

theorem frame : IsLipschitzPath fun s (p : Circle × closedBall (0 : ℂ) 1) =>
    (frameNorm s p.1)⁻¹ := by
  have h1 : IsLipschitzPath fun _ (p : Circle × closedBall (0 : ℂ) 1) =>
      max |(p.1 : ℂ).re| |(p.1 : ℂ).im| := by
    refine of_lipschitz (C := 1) (fun p => ?_) fun p q => ?_
    · rw [norm_eq_abs, abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
      exact (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans p.1.norm_coe.le
    · rw [one_mul]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · refine (abs_abs_sub_abs_le _ _).trans ?_
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans ((dist_circle _ _).symm.trans_le (le_max_left _ _))
      · refine (abs_abs_sub_abs_le _ _).trans ?_
        rw [← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans ((dist_circle _ _).symm.trans_le (le_max_left _ _))
  have h2 : IsLipschitzPath fun s (p : Circle × closedBall (0 : ℂ) 1) => frameNorm s p.1 := by
    simpa only [frameNorm, Circle.norm_coe, mul_one] using one_sub_time.add (time.mul h1)
  exact h2.inv (c := 1 / 2) (by norm_num) fun s hs p => half_le_frameNorm hs p.1

theorem tube_fst (a b : ℝ) : IsLipschitzPath fun s p => (tube a b s p).1 :=
  ((one_sub_time.mul ((const a).add (disc_re.mul (const 16⁻¹)))).add
    (time.mul ((const π).mul ((const b).add (disc_re.mul (const 32⁻¹)))))).mul (circle_re.mul frame)

theorem tube_snd (a b : ℝ) : IsLipschitzPath fun s p => (tube a b s p).2 := by
  have h1 : IsLipschitzPath fun s p => (tube a b s p).2.re :=
    ((one_sub_time.mul ((const (1 / 2)).add (disc_re.mul (const 16⁻¹)))).add
      (time.mul ((const (1 / 8)).add (disc_re.mul (const 32⁻¹))))).mul (circle_im.mul frame)
  have h2 : IsLipschitzPath fun s p => (tube a b s p).2.im :=
    ((one_sub_time.mul (const 16⁻¹)).add (time.mul (const 32⁻¹))).mul disc_im
  simpa only [Complex.re_add_im] using h1.ofReal.add (h2.ofReal.mul (const Complex.I))

end IsLipschitzPath

/-! ### Positions of the points of a tube -/

theorem abs_tube_snd_im_le (hs : s ∈ Icc (0 : ℝ) 1) (p : Circle × closedBall (0 : ℂ) 1) :
    |(tube a b s p).2.im| ≤ halfHeight s := by
  have h1 : 0 ≤ halfHeight s := by
    simp only [halfHeight]
    linarith [hs.1, hs.2]
  change |halfHeight s * (p.2 : ℂ).im| ≤ _
  rw [abs_mul, abs_of_nonneg h1]
  exact mul_le_of_le_one_right h1 (abs_im_le_one p.2)

theorem abs_div_frameNorm_le (hs : s ∈ Icc (0 : ℝ) 1) (z : Circle) :
    |(z : ℂ).re / frameNorm s z| ≤ 1 ∧ |(z : ℂ).im / frameNorm s z| ≤ 1 := by
  have h1 := half_le_frameNorm hs z
  have h2 := max_le_frameNorm hs z
  rw [abs_div, abs_div, abs_of_nonneg (by linarith : 0 ≤ frameNorm s z),
    div_le_one (by linarith), div_le_one (by linarith)]
  exact ⟨(le_max_left _ _).trans h2, (le_max_right _ _).trans h2⟩

theorem norm_tube_snd_le (hs : s ∈ Icc (0 : ℝ) 1) (p : Circle × closedBall (0 : ℂ) 1) :
    ‖(tube a b s p).2‖ ≤ 5 / 8 := by
  have h1 : |(tube a b s p).2.re| ≤ 9 / 16 := by
    have h2 := halfWidth_mem hs (abs_re_le_one p.2)
    change |halfWidth s (p.2 : ℂ).re * ((p.1 : ℂ).im / frameNorm s p.1)| ≤ _
    rw [abs_mul, abs_of_nonneg (by linarith [h2.1])]
    exact (mul_le_of_le_one_right (by linarith [h2.1]) (abs_div_frameNorm_le hs p.1).2).trans h2.2
  have h2 := abs_tube_snd_im_le (a := a) (b := b) hs p
  have h3 : halfHeight s ≤ 1 / 16 := by
    simp only [halfHeight]
    linarith [hs.1]
  linarith [Complex.norm_le_abs_re_add_abs_im (tube a b s p).2]

/-- The points of a tube near its middle plane are close to the ends. -/
theorem le_tube_fst_sq (hs : s ∈ Icc (0 : ℝ) 1) {p : Circle × closedBall (0 : ℂ) 1}
    (h : |(tube a b s p).2.re| ≤ halfHeight s) :
    8 * halfLength a b s (p.2 : ℂ).re ^ 2 ≤ 9 * (tube a b s p).1 ^ 2 := by
  have h1 : 3 * halfHeight s ≤ halfWidth s (p.2 : ℂ).re := by
    have h2 := abs_le.1 (abs_re_le_one p.2)
    simp only [halfHeight, halfWidth]
    nlinarith [hs.1, hs.2]
  have h2 := halfWidth_mem hs (abs_re_le_one p.2)
  have h3 := half_le_frameNorm hs p.1
  have h4 := frameNorm_le hs (p.1 : ℂ)
  rw [Circle.norm_coe] at h4
  set X := (p.1 : ℂ).re / frameNorm s p.1 with hX
  set Y := (p.1 : ℂ).im / frameNorm s p.1 with hY
  have h5 : 1 ≤ X ^ 2 + Y ^ 2 := by
    have h6 := Complex.sq_norm (p.1 : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h6
    rw [hX, hY, div_pow, div_pow, ← add_div, le_div_iff₀ (by positivity)]
    nlinarith
  have h6 : |Y| ≤ 1 / 3 := by
    change |halfWidth s (p.2 : ℂ).re * Y| ≤ _ at h
    rw [abs_mul, abs_of_nonneg (by linarith [h2.1])] at h
    nlinarith [abs_nonneg Y, h2.1]
  have h7 : Y ^ 2 ≤ 1 / 9 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg Y]
  change _ ≤ 9 * (halfLength a b s (p.2 : ℂ).re * X) ^ 2
  rw [mul_pow]
  nlinarith [sq_nonneg (halfLength a b s (p.2 : ℂ).re)]

/-! ### Several tubes -/

/-- The centre of the `i`-th of `n` parallel copies of the disc. -/
def centre (n : ℕ) (i : Fin n) : ℂ := (2 * i + 1) / n - 1

theorem eq_of_centre_add_eq {n : ℕ} {i j : Fin n} {v w : ℂ} (hv : ‖v‖ ≤ 5 / 8) (hw : ‖w‖ ≤ 5 / 8)
    (h : centre n i + v / n = centre n j + w / n) : i = j ∧ v = w := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  have h1 : (2 * ((i : ℤ) - j : ℤ) : ℂ) = w - v := by
    simp only [centre] at h
    field_simp at h
    push_cast
    linear_combination h
  have h2 : ‖(2 * ((i : ℤ) - j : ℤ) : ℂ)‖ < 2 := by
    rw [h1]
    linarith [norm_sub_le w v]
  rw [norm_mul, Complex.norm_two, Complex.norm_intCast] at h2
  have h3 : |((i : ℤ) - j : ℤ)| < 1 := by
    have : (|((i : ℤ) - j : ℤ)| : ℝ) < 1 := by linarith
    exact_mod_cast this
  have h4 : i = j := Fin.ext (by have := Int.abs_lt_one_iff.1 h3; omega)
  subst h4
  exact ⟨rfl, by simpa [sub_eq_zero, eq_comm] using h1⟩

theorem norm_centre_add_lt {n : ℕ} (i : Fin n) {v : ℂ} (hv : ‖v‖ ≤ 5 / 8) :
    ‖centre n i + v / n‖ < 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have h1 : centre n i = ((2 * i + 1 - n) / n : ℝ) := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
    rw [centre]
    push_cast
    field_simp
  have h2 : |(2 * i + 1 - n : ℝ)| ≤ n - 1 := abs_le.2 ⟨by linarith, by linarith⟩
  refine (norm_add_le _ _).trans_lt ?_
  rw [h1, Complex.norm_real, norm_div, norm_div, Complex.norm_natCast, Real.norm_natCast,
    Real.norm_eq_abs, ← add_div, div_lt_one (by linarith)]
  linarith

theorem abs_tube_fst_le (hs : s ∈ Icc (0 : ℝ) 1) {ρ c : ℝ} {p : Circle × closedBall (0 : ℂ) 1}
    (hp : (p.2 : ℂ).re = ρ) (h0 : 0 ≤ halfLength a b s ρ) (h : halfLength a b s ρ ≤ c) :
    |(tube a b s p).1| ≤ c := by
  change |halfLength a b s (p.2 : ℂ).re * ((p.1 : ℂ).re / frameNorm s p.1)| ≤ c
  rw [hp, abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_right h0 (abs_div_frameNorm_le hs p.1).1).trans h

theorem halfLength_bing (hs : s ∈ Icc (0 : ℝ) 1) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    halfLength 2 (5 / 8) s ρ ∈ Icc (17 / 10 : ℝ) 3 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hρ
  have h3 := pi_gt_three
  have h4 := pi_le_four
  have e1 : π * (5 / 8 + ρ / 32) ∈ Icc (17 / 10 : ℝ) 3 := by constructor <;> nlinarith
  have h5 : 0 ≤ 1 - s := by linarith [hs.2]
  constructor
  · have := add_le_add (mul_le_mul_of_nonneg_left (by linarith : 17 / 10 ≤ 2 + ρ / 16) h5)
      (mul_le_mul_of_nonneg_left e1.1 hs.1)
    simp only [halfLength]
    linarith
  · have := add_le_add (mul_le_mul_of_nonneg_left (by linarith : 2 + ρ / 16 ≤ 3) h5)
      (mul_le_mul_of_nonneg_left e1.2 hs.1)
    simp only [halfLength]
    linarith

/-- The two tubes of a Bing double do not meet. -/
theorem tube_ne_of_odd (hs : s ∈ Icc (0 : ℝ) 1) {p q : Circle × closedBall (0 : ℂ) 1}
    (hp : |(tube 2 (5 / 8) s p).2.re| ≤ halfHeight s)
    (hq : |(tube 2 (5 / 8) s q).2.re| ≤ halfHeight s) (k : ℤ) :
    (tube 2 (5 / 8) s p).1 ≠ (tube 2 (5 / 8) s q).1 + (2 * k + 1) * π := by
  have far {p : Circle × closedBall (0 : ℂ) 1} (hp : |(tube 2 (5 / 8) s p).2.re| ≤ halfHeight s) :
      π / 2 < |(tube 2 (5 / 8) s p).1| ∧ |(tube 2 (5 / 8) s p).1| ≤ 3 := by
    obtain ⟨h1, h2⟩ := halfLength_bing hs (abs_re_le_one p.2)
    refine ⟨?_, abs_tube_fst_le hs rfl (by linarith) h2⟩
    have h3 := le_tube_fst_sq hs hp
    rw [← sq_abs (tube 2 (5 / 8) s p).1] at h3
    have h4 := pi_lt_d2
    have h5 := pi_pos
    by_contra! h6
    have h7 : |(tube 2 (5 / 8) s p).1| ^ 2 ≤ (π / 2) ^ 2 := by gcongr
    nlinarith
  obtain ⟨h1, h2⟩ := far hp
  obtain ⟨h3, h4⟩ := far hq
  intro h
  have h5 := pi_gt_three
  have h6 (m : ℤ) (h7 : (m : ℝ) * π < (2 * k + 1) * π) : m < 2 * k + 1 := by
    have := lt_of_mul_lt_mul_right h7 pi_pos.le
    exact_mod_cast this
  have h7 (m : ℤ) (h7 : (2 * k + 1) * π < (m : ℝ) * π) : 2 * k + 1 < m := by
    have := lt_of_mul_lt_mul_right h7 pi_pos.le
    exact_mod_cast this
  rcases le_total 0 (tube 2 (5 / 8) s p).1 with h8 | h8 <;>
    rcases le_total 0 (tube 2 (5 / 8) s q).1 with h9 | h9 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h8, h9] at h1 h2 h3 h4
  · have := h6 (-1) (by push_cast; linarith)
    have := h7 1 (by push_cast; linarith)
    omega
  · have := h6 1 (by push_cast; linarith)
    have := h7 3 (by push_cast; linarith)
    omega
  · have := h6 (-3) (by push_cast; linarith)
    have := h7 (-1) (by push_cast; linarith)
    omega
  · have := h6 (-1) (by push_cast; linarith)
    have := h7 1 (by push_cast; linarith)
    omega

/-- The components of the Bing doubles in `n` parallel copies of the solid torus move from tubes of
ellipses to tubes of rectangles. -/
theorem exists_homeomorph_bing (n : ℕ) :
    ∃ F : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1,
      ∀ (i : Fin n × Fin 2) (p x : Circle × closedBall (0 : ℂ) 1),
        x.1 = Circle.exp (π * i.2 + (tube 2 (5 / 8) 0 p).1) →
        (x.2 : ℂ) = centre n i.1 + Complex.I ^ (i.2 : ℕ) * (tube 2 (5 / 8) 0 p).2 / n →
        (F x).1 = Circle.exp (π * i.2 + π / 2 + (tube 2 (5 / 8) 1 p).1) ∧
        ((F x).2 : ℂ) = centre n i.1 + Complex.I ^ (i.2 : ℕ) * (tube 2 (5 / 8) 1 p).2 / n := by
  have ha : (2 : ℝ) ∈ Icc (2 : ℝ) 4 := by norm_num
  have hb : (5 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (9 / 8) := by norm_num
  have hI (j : ℕ) : ‖Complex.I ^ j‖ = 1 := by rw [norm_pow, Complex.norm_I, one_pow]
  have hW (j : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p) :
      ‖Complex.I ^ j * (tube 2 (5 / 8) s p).2‖ ≤ 5 / 8 := by
    rw [norm_mul, hI, one_mul]
    exact norm_tube_snd_le hs p
  have hanti (i : Fin n × Fin 2) (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ K, ∀ p q : Circle × closedBall (0 : ℂ) 1, dist p q ≤ K * dist
        ((π * i.2 + s * (π / 2) + (tube 2 (5 / 8) s p).1,
          centre n i.1 + Complex.I ^ (i.2 : ℕ) * (tube 2 (5 / 8) s p).2 / n) : ℝ × ℂ)
        (π * i.2 + s * (π / 2) + (tube 2 (5 / 8) s q).1,
          centre n i.1 + Complex.I ^ (i.2 : ℕ) * (tube 2 (5 / 8) s q).2 / n) := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos i.1
    refine ⟨100000 * n, fun p q => (dist_le_tube hs ha hb p q).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine max_le ?_ ?_
    · rw [Prod.dist_eq]
      simp only [dist_add_left]
      exact (le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) hn)
    · rw [Prod.dist_eq]
      simp only [dist_add_left]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      rw [dist_eq_norm, dist_eq_norm, ← sub_div, ← mul_sub, norm_div, norm_mul, hI, one_mul,
        Complex.norm_natCast, mul_div_cancel₀ _ (by linarith)]
  have hinj (s) (hs : s ∈ Icc (0 : ℝ) 1) (i j : Fin n × Fin 2)
      (p q : Circle × closedBall (0 : ℂ) 1)
      (h1 : Circle.exp (π * i.2 + s * (π / 2) + (tube 2 (5 / 8) s p).1) =
        Circle.exp (π * j.2 + s * (π / 2) + (tube 2 (5 / 8) s q).1))
      (h2 : centre n i.1 + Complex.I ^ (i.2 : ℕ) * (tube 2 (5 / 8) s p).2 / n =
        centre n j.1 + Complex.I ^ (j.2 : ℕ) * (tube 2 (5 / 8) s q).2 / n) : i = j ∧
      π * i.2 + s * (π / 2) + (tube 2 (5 / 8) s p).1 =
        π * j.2 + s * (π / 2) + (tube 2 (5 / 8) s q).1 := by
    obtain ⟨h3, h4⟩ := eq_of_centre_add_eq (hW _ hs p) (hW _ hs q) h2
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    obtain ⟨i, i'⟩ := i
    obtain ⟨j, j'⟩ := j
    obtain rfl : i = j := h3
    have hp := abs_tube_snd_im_le (a := 2) (b := 5 / 8) hs p
    have hq := abs_tube_snd_im_le (a := 2) (b := 5 / 8) hs q
    simp only at hk h4 ⊢
    by_cases hij : i' = j'
    · subst hij
      refine ⟨rfl, ?_⟩
      have h5 := abs_le.1 (abs_tube_fst_le (a := 2) (b := 5 / 8) hs (p := p) rfl
        (by linarith [(halfLength_bing hs (abs_re_le_one p.2)).1])
        (halfLength_bing hs (abs_re_le_one p.2)).2)
      have h6 := abs_le.1 (abs_tube_fst_le (a := 2) (b := 5 / 8) hs (p := q) rfl
        (by linarith [(halfLength_bing hs (abs_re_le_one q.2)).1])
        (halfLength_bing hs (abs_re_le_one q.2)).2)
      have h7 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [pi_gt_three]
      have h8 : (-1 : ℝ) * (2 * π) < k * (2 * π) := by linarith [pi_gt_three]
      have h9 := lt_of_mul_lt_mul_right h7 (by positivity)
      have h10 := lt_of_mul_lt_mul_right h8 (by positivity)
      have h11 : k = 0 := by
        norm_cast at h9 h10
        omega
      rw [hk, h11, Int.cast_zero, zero_mul, add_zero]
    · exfalso
      have h5 : (i' = 0 ∧ j' = 1) ∨ (i' = 1 ∧ j' = 0) := by omega
      rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul] at h4
        have h6 := congrArg Complex.re h4
        have h7 := congrArg Complex.im h4
        simp only [Complex.I_mul_re, Complex.I_mul_im] at h6 h7
        refine tube_ne_of_odd hs (p := p) (q := q) (by rwa [h6, abs_neg]) (by rwa [← h7]) k ?_
        simp at hk
        linarith
      · simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul] at h4
        have h6 := congrArg Complex.re h4
        have h7 := congrArg Complex.im h4
        simp only [Complex.I_mul_re, Complex.I_mul_im] at h6 h7
        refine tube_ne_of_odd hs (p := p) (q := q) (by rwa [h7]) (by rwa [← h6, abs_neg]) (k - 1) ?_
        simp at hk
        push_cast
        linarith
  obtain ⟨F, hF⟩ := exists_homeomorph_of_isLipschitzPath (ι := Fin n × Fin 2)
    (θ := fun i s p => π * i.2 + s * (π / 2) + (tube 2 (5 / 8) s p).1)
    (w := fun i s p => centre n i.1 + Complex.I ^ (i.2 : ℕ) * (tube 2 (5 / 8) s p).2 / n)
    (fun i => ((IsLipschitzPath.const _).add (IsLipschitzPath.time.mul
      (IsLipschitzPath.const _))).add (IsLipschitzPath.tube_fst _ _))
    (fun i => (IsLipschitzPath.const _).add (((IsLipschitzPath.const _).mul
      (IsLipschitzPath.tube_snd _ _)).mul (IsLipschitzPath.const _)))
    (fun i s hs p => norm_centre_add_lt i.1 (hW _ hs p)) hanti hinj
  refine ⟨F, fun i p x hx hx' => ?_⟩
  simpa using hF i p x (by simpa using hx) hx'

/-! ### Whitehead doubles -/

theorem halfLength_whitehead (hs : s ∈ Icc (0 : ℝ) 1) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    35 / 32 * π ≤ halfLength 4 (9 / 8) s ρ := by
  obtain ⟨h1, h2⟩ := abs_le.1 hρ
  have h4 := pi_lt_d2
  have h5 := pi_pos
  have h6 : 0 ≤ 1 - s := by linarith [hs.2]
  have e1 : 35 / 32 * π ≤ π * (9 / 8 + ρ / 32) := by nlinarith
  have := add_le_add (mul_le_mul_of_nonneg_left (by linarith : 35 / 32 * π ≤ 4 + ρ / 16) h6)
    (mul_le_mul_of_nonneg_left e1 hs.1)
  simp only [halfLength]
  linarith

theorem abs_tube_whitehead_le (hs : s ∈ Icc (0 : ℝ) 1) (p : Circle × closedBall (0 : ℂ) 1) :
    |(tube 4 (9 / 8) s p).1| ≤ 5 := by
  have h := halfLength_mem (a := 4) (b := 9 / 8) hs (by norm_num) (by norm_num) (abs_re_le_one p.2)
  exact abs_tube_fst_le hs rfl (by linarith [h.1]) h.2

/-- The tube of a Whitehead double does not meet itself. -/
theorem tube_ne_add_two_pi (hs : s ∈ Icc (0 : ℝ) 1) {p q : Circle × closedBall (0 : ℂ) 1}
    (hp : |(tube 4 (9 / 8) s p).2.re| ≤ halfHeight s)
    (hq : |(tube 4 (9 / 8) s q).2.re| ≤ halfHeight s) :
    (tube 4 (9 / 8) s p).1 ≠ (tube 4 (9 / 8) s q).1 + 2 * π := by
  have far {p : Circle × closedBall (0 : ℂ) 1} (hp : |(tube 4 (9 / 8) s p).2.re| ≤ halfHeight s) :
      π < |(tube 4 (9 / 8) s p).1| := by
    have h1 := halfLength_whitehead hs (abs_re_le_one p.2)
    have h3 := le_tube_fst_sq hs hp
    rw [← sq_abs (tube 4 (9 / 8) s p).1] at h3
    have h5 := pi_pos
    by_contra! h6
    have h7 : |(tube 4 (9 / 8) s p).1| ^ 2 ≤ π ^ 2 := by gcongr
    nlinarith
  have h1 := far hp
  have h2 := abs_tube_whitehead_le hs p
  have h3 := far hq
  have h4 := abs_tube_whitehead_le hs q
  have h5 := pi_gt_three
  intro h
  rcases le_total 0 (tube 4 (9 / 8) s p).1 with h8 | h8 <;>
    rcases le_total 0 (tube 4 (9 / 8) s q).1 with h9 | h9 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h8, h9] at h1 h2 h3 h4 <;> linarith

/-- The identity of the disc for `true` and the reflection for `false`. -/
def mirror : Bool → ℂ →+* ℂ
  | true => RingHom.id ℂ
  | false => starRingEnd ℂ

theorem norm_mirror (b : Bool) (z : ℂ) : ‖mirror b z‖ = ‖z‖ := by
  cases b
  · exact Complex.norm_conj z
  · rfl

theorem IsLipschitzPath.mirror {P : Type*} [PseudoMetricSpace P] {h : ℝ → P → ℂ}
    (hh : IsLipschitzPath h) (b : Bool) : IsLipschitzPath fun s p => mirror b (h s p) := by
  obtain ⟨C, hC⟩ := hh
  refine ⟨C, fun s hs t ht p q => ?_⟩
  simpa only [← map_sub, norm_mirror] using hC s hs t ht p q

/-- The coordinates in a turned plane are Lipschitz functions of the positions. -/
theorem dist_le_turned {n : ℕ} (hn : (1 : ℝ) ≤ n) (b : Bool) (c : ℂ) (t : ℝ) {x y : ℝ} {v w : ℂ}
    (hw : ‖w‖ ≤ 1) : dist (x, v) (y, w) ≤ (n + 1) *
      dist (t + x, c + mirror b (Circle.exp ((t + x) * 4⁻¹) * v) / n)
        (t + y, c + mirror b (Circle.exp ((t + y) * 4⁻¹) * w) / n) := by
  set D := dist (t + x, c + mirror b (Circle.exp ((t + x) * 4⁻¹) * v) / n)
    (t + y, c + mirror b (Circle.exp ((t + y) * 4⁻¹) * w) / n)
  have hD0 : 0 ≤ D := dist_nonneg
  have h1 : dist x y ≤ D := (dist_add_left t x y).symm.trans_le (le_max_left _ _)
  refine max_le (h1.trans (by nlinarith)) ?_
  have h2 : ‖Circle.exp ((t + x) * 4⁻¹) * v - Circle.exp ((t + y) * 4⁻¹) * w‖ ≤ n * D := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    simp only [dist_add_left]
    rw [dist_eq_norm, ← sub_div, ← map_sub, norm_div, norm_mirror, Complex.norm_natCast,
      mul_div_cancel₀ _ (by linarith)]
  have h3 : ‖((Circle.exp ((t + x) * 4⁻¹) : ℂ) - Circle.exp ((t + y) * 4⁻¹)) * w‖ ≤ D := by
    rw [norm_mul, ← dist_circle]
    refine (mul_le_of_le_one_right dist_nonneg hw).trans ((dist_exp_le _ _).trans ?_)
    rw [← sub_mul, add_sub_add_left_eq_sub, abs_mul, ← Real.dist_eq]
    refine (mul_le_of_le_one_right dist_nonneg ?_).trans h1
    norm_num [abs_of_pos]
  have h4 : ‖v - w‖ = ‖Circle.exp ((t + x) * 4⁻¹) * (v - w)‖ := by
    rw [norm_mul, Circle.norm_coe, one_mul]
  change dist v w ≤ _
  rw [dist_eq_norm, h4, show ∀ a b c d : ℂ, a * (b - d) = (a * b - c * d) - (a - c) * d by
    intros; ring]
  refine (norm_sub_le _ _).trans ((add_le_add h2 h3).trans_eq ?_)
  ring

/-- The components of the Whitehead doubles in `n` parallel copies of the solid torus move from
tubes of ellipses to tubes of rectangles. -/
theorem exists_homeomorph_whitehead {n : ℕ} (σ : Fin n → Bool) :
    ∃ F : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1,
      ∀ (i : Fin n) (p x : Circle × closedBall (0 : ℂ) 1),
        x.1 = Circle.exp (tube 4 (9 / 8) 0 p).1 →
        (x.2 : ℂ) = centre n i + mirror (σ i) (Circle.exp ((tube 4 (9 / 8) 0 p).1 * 4⁻¹) *
          (tube 4 (9 / 8) 0 p).2) / n →
        (F x).1 = Circle.exp (π + (tube 4 (9 / 8) 1 p).1) ∧
        ((F x).2 : ℂ) = centre n i + mirror (σ i) (Circle.exp ((π + (tube 4 (9 / 8) 1 p).1) * 4⁻¹) *
          (tube 4 (9 / 8) 1 p).2) / n := by
  have ha : (4 : ℝ) ∈ Icc (2 : ℝ) 4 := by norm_num
  have hb : (9 / 8 : ℝ) ∈ Icc (5 / 8 : ℝ) (9 / 8) := by norm_num
  have hW (b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (p) :
      ‖mirror b (Circle.exp t * (tube 4 (9 / 8) s p).2)‖ ≤ 5 / 8 := by
    rw [norm_mirror, norm_mul, Circle.norm_coe, one_mul]
    exact norm_tube_snd_le hs p
  have hθ : IsLipschitzPath fun s p => s * π + (tube 4 (9 / 8) s p).1 :=
    (IsLipschitzPath.time.mul (IsLipschitzPath.const _)).add (IsLipschitzPath.tube_fst _ _)
  have hanti (i : Fin n) (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∃ K, ∀ p q : Circle × closedBall (0 : ℂ) 1, dist p q ≤ K * dist
        ((s * π + (tube 4 (9 / 8) s p).1, centre n i + mirror (σ i) (Circle.exp
          ((s * π + (tube 4 (9 / 8) s p).1) * 4⁻¹) * (tube 4 (9 / 8) s p).2) / n) : ℝ × ℂ)
        (s * π + (tube 4 (9 / 8) s q).1, centre n i + mirror (σ i) (Circle.exp
          ((s * π + (tube 4 (9 / 8) s q).1) * 4⁻¹) * (tube 4 (9 / 8) s q).2) / n) := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos i
    refine ⟨100000 * (n + 1), fun p q => (dist_le_tube hs ha hb p q).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact dist_le_turned hn _ _ _
      ((norm_tube_snd_le (a := 4) (b := 9 / 8) hs q).trans (by norm_num))
  have hinj (s) (hs : s ∈ Icc (0 : ℝ) 1) (i j : Fin n) (p q : Circle × closedBall (0 : ℂ) 1)
      (h1 : Circle.exp (s * π + (tube 4 (9 / 8) s p).1) =
        Circle.exp (s * π + (tube 4 (9 / 8) s q).1))
      (h2 : centre n i + mirror (σ i) (Circle.exp ((s * π + (tube 4 (9 / 8) s p).1) * 4⁻¹) *
          (tube 4 (9 / 8) s p).2) / n =
        centre n j + mirror (σ j) (Circle.exp ((s * π + (tube 4 (9 / 8) s q).1) * 4⁻¹) *
          (tube 4 (9 / 8) s q).2) / n) : i = j ∧
      s * π + (tube 4 (9 / 8) s p).1 = s * π + (tube 4 (9 / 8) s q).1 := by
    obtain ⟨rfl, h4⟩ := eq_of_centre_add_eq (hW _ hs _ p) (hW _ hs _ q) h2
    replace h4 := (mirror (σ i)).injective h4
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    have hp := abs_tube_snd_im_le (a := 4) (b := 9 / 8) hs p
    have hq := abs_tube_snd_im_le (a := 4) (b := 9 / 8) hs q
    have h5 := abs_le.1 (abs_tube_whitehead_le hs p)
    have h6 := abs_le.1 (abs_tube_whitehead_le hs q)
    have h7 : (k : ℝ) * (2 * π) < 2 * (2 * π) := by linarith [pi_gt_three]
    have h8 : (-2 : ℝ) * (2 * π) < k * (2 * π) := by linarith [pi_gt_three]
    have h9 := lt_of_mul_lt_mul_right h7 (by positivity)
    have h10 := lt_of_mul_lt_mul_right h8 (by positivity)
    have h11 : k = 0 ∨ k = 1 ∨ k = -1 := by
      norm_cast at h9 h10
      omega
    have hI : (Circle.exp (π / 2) : ℂ) = Complex.I := by
      rw [Circle.coe_exp]
      push_cast
      exact Complex.exp_pi_div_two_mul_I
    rcases h11 with rfl | rfl | rfl
    · simpa using hk
    · exfalso
      rw [hk, show (s * π + (tube 4 (9 / 8) s q).1 + (1 : ℤ) * (2 * π)) * 4⁻¹ =
        (s * π + (tube 4 (9 / 8) s q).1) * 4⁻¹ + π / 2 by push_cast; ring, Circle.exp_add,
        Circle.coe_mul, hI, mul_assoc] at h4
      have h12 := mul_left_cancel₀ (Circle.coe_ne_zero _) h4
      have h13 := congrArg Complex.re h12
      have h14 := congrArg Complex.im h12
      simp only [Complex.I_mul_re, Complex.I_mul_im] at h13 h14
      refine tube_ne_add_two_pi hs (p := p) (q := q) (by rwa [h14]) (by rwa [← h13, abs_neg]) ?_
      push_cast at hk
      linarith
    · exfalso
      have hk' : s * π + (tube 4 (9 / 8) s q).1 =
          s * π + (tube 4 (9 / 8) s p).1 + 2 * π := by
        push_cast at hk
        linarith
      rw [hk', show (s * π + (tube 4 (9 / 8) s p).1 + 2 * π) * 4⁻¹ =
        (s * π + (tube 4 (9 / 8) s p).1) * 4⁻¹ + π / 2 by ring, Circle.exp_add,
        Circle.coe_mul, hI, mul_assoc] at h4
      have h12 := mul_left_cancel₀ (Circle.coe_ne_zero _) h4
      have h13 := congrArg Complex.re h12
      have h14 := congrArg Complex.im h12
      simp only [Complex.I_mul_re, Complex.I_mul_im] at h13 h14
      refine tube_ne_add_two_pi hs (p := q) (q := p) (by rwa [← h14]) (by rwa [h13, abs_neg]) ?_
      linarith
  obtain ⟨F, hF⟩ := exists_homeomorph_of_isLipschitzPath (ι := Fin n)
    (θ := fun i s p => s * π + (tube 4 (9 / 8) s p).1)
    (w := fun i s p => centre n i + mirror (σ i) (Circle.exp
      ((s * π + (tube 4 (9 / 8) s p).1) * 4⁻¹) * (tube 4 (9 / 8) s p).2) / n)
    (fun i => hθ)
    (fun i => (IsLipschitzPath.const _).add (((((hθ.mul (IsLipschitzPath.const _)).exp).mul
      (IsLipschitzPath.tube_snd _ _)).mirror (σ i)).mul (IsLipschitzPath.const _)))
    (fun i s hs p => norm_centre_add_lt i (hW _ hs _ p)) hanti hinj
  refine ⟨F, fun i p x hx hx' => ?_⟩
  simpa using hF i p x (by simpa using hx) (by simpa using hx')

end Published3.TubeIsotopy
