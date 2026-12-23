/-
The model saddle, squeezed into the ball, with a link outside the ball, is a smooth surface.
-/
import Canon.Lemmas.Knot.SaddleCobordism.SaddleSqueeze
import Canon.Lemmas.Knot.SaddleCobordism.SlabSurface

/-!
# The smooth model saddle

Over the twisted rectangle without its corners the model is parametrised by the two parameters of
the rectangle, as the graph of the height.  Near the segment over a corner it is parametrised by
the parameter of the link through the corner and by the height: the squeeze turns the rays into
the corner into curves that touch the link to infinite order.

## Main results

* `Knot.cornerPoint`, `Knot.cornerMove`: the directions of the levels near a corner and the
  displacement of the link that gives them.
* `Knot.isSlabSurface_saddle`: the squeezed saddle from the picture `2`, with the product of the
  part of a link outside the ball, is a smooth surface in the slab.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The differential of a map into `ℝ³ × ℝ` is injective when no non-zero vector is killed by the
differentials of both components. -/
theorem injective_mfderiv_prod_of_fderiv {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {g :
    ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q)
    (h : ∀ v, fderiv ℝ f q v = 0 → fderiv ℝ g q v = 0 → v = 0) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) (fun q => (f q, g q)) q) := by
  rw [mfderiv_prodMk hf.mdifferentiableAt hg.mdifferentiableAt, mfderiv_eq_fderiv,
    mfderiv_eq_fderiv]
  show Function.Injective ((fderiv ℝ f q).prod (fderiv ℝ g q))
  rw [injective_iff_map_eq_zero]
  intro v hv
  exact h v (congrArg Prod.fst hv) (congrArg Prod.snd hv)

/-! ### The rectangle and the height -/

/-- The coordinates of a point of the twisted rectangle. -/
theorem twistedRectangle_coords (a b : ℝ) :
    twistedRectangle a b 0 = (√3)⁻¹ * a ∧ twistedRectangle a b 1 = (√3)⁻¹ * (a * b) ∧
      twistedRectangle a b 2 = (√3)⁻¹ * b := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [twistedRectangle]

/-- The squared distance of a point of the twisted rectangle from the origin. -/
theorem norm_sq_twistedRectangle (a b : ℝ) :
    ‖twistedRectangle a b‖ ^ 2 = (a ^ 2 + b ^ 2 + a ^ 2 * b ^ 2) / 3 := by
  have h : ((√3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨h0, h1, h2⟩ := twistedRectangle_coords a b
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h0, h1, h2]
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, h]
  ring

/-- The twisted rectangle depends smoothly on its parameters. -/
theorem contDiff_twistedRectangle :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => twistedRectangle q.1 q.2 := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k <;> simp [twistedRectangle] <;> fun_prop

/-- The parameters are determined by the point of the twisted rectangle. -/
theorem twistedRectangle_inj {a b a' b' : ℝ}
    (h : twistedRectangle a b = twistedRectangle a' b') : a = a' ∧ b = b' := by
  have h0 := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 0) h
  have h2 := congrArg (fun x : (EuclideanSpace ℝ (Fin 3)) => x 2) h
  simp only [twistedRectangle_coords a b, twistedRectangle_coords a' b'] at h0 h2
  have h3 : (√3)⁻¹ ≠ (0 : ℝ) := by positivity
  exact ⟨mul_left_cancel₀ h3 h0, mul_left_cancel₀ h3 h2⟩

/-- The model from the picture `2` is the graph over the rectangle without its corners with the
four segments over the corners. -/
theorem saddlePicture_two_eq :
    saddlePicture 2 =
      {p | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ¬(|a| = 1 ∧ |b| = 1) ∧
          p = (twistedRectangle a b, saddleHeight a b)} ∪
        range tetraVertex ×ˢ Icc (0 : ℝ) 1 := image_id _

/-- A number with square `1` has absolute value `1`. -/
theorem abs_eq_one_of_sq {a : ℝ} (h : a ^ 2 = 1) : |a| = 1 := by
  rw [← pow_left_inj₀ (abs_nonneg a) zero_le_one two_ne_zero, sq_abs, h, one_pow]

/-- Off the corners of the square the sum of `1 - a²` and `1 - b²` is positive. -/
theorem rectWidth_pos {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : ¬(|a| = 1 ∧ |b| = 1)) :
    0 < 2 - a ^ 2 - b ^ 2 := by
  by_contra h
  have hA : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).2 ha
  have hB : b ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one b).2 hb
  exact hc ⟨abs_eq_one_of_sq (by linarith),
    abs_eq_one_of_sq (by linarith)⟩

/-- The height times the width is `1 - a²`. -/
theorem saddleHeight_mul {a b : ℝ} (h : 2 - a ^ 2 - b ^ 2 ≠ 0) :
    saddleHeight a b * (2 - a ^ 2 - b ^ 2) = 1 - a ^ 2 := by
  rw [saddleHeight, show 1 - a ^ 2 + (1 - b ^ 2) = 2 - a ^ 2 - b ^ 2 by ring, div_mul_cancel₀ _ h]

/-- The model lies between the heights `0` and `1` and in the closed unit ball. -/
theorem saddlePicture_two_subset :
    saddlePicture 2 ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ Icc (0 : ℝ) 1 := by
  rw [saddlePicture_two_eq]
  rintro _ (⟨a, b, ha, hb, hc, rfl⟩ | hp)
  · have hA : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).2 ha
    have hB : b ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one b).2 hb
    have hw := rectWidth_pos ha hb hc
    have e := saddleHeight_mul hw.ne'
    refine mk_mem_prod ?_ ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_twistedRectangle]
      nlinarith [mul_le_one₀ hA (sq_nonneg b) hB]
    · by_contra hn
      nlinarith [mul_neg_of_neg_of_pos (not_le.1 hn) hw]
    · by_contra hn
      nlinarith [mul_lt_mul_of_pos_right (not_le.1 hn) hw]
  · obtain ⟨⟨k, hk⟩, ht⟩ := hp
    refine ⟨?_, ht⟩
    rw [mem_closedBall_zero_iff, ← hk]
    refine le_of_eq ?_
    fin_cases k <;> simp [tetraVertex, EuclideanSpace.norm_eq, Fin.sum_univ_three] <;> norm_num

/-- The four vertices are the corners of the rectangle. -/
theorem exists_sign_tetraVertex (k : Fin 4) :
    ∃ a b : ℝ, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ tetraVertex k = twistedRectangle a b := by
  fin_cases k
  · exact ⟨1, 1, by norm_num, by norm_num, by simp [tetraVertex, twistedRectangle]⟩
  · exact ⟨1, -1, by norm_num, by norm_num, by simp [tetraVertex, twistedRectangle]⟩
  · exact ⟨-1, -1, by norm_num, by norm_num, by simp [tetraVertex, twistedRectangle]⟩
  · exact ⟨-1, 1, by norm_num, by norm_num, by simp [tetraVertex, twistedRectangle]⟩

/-- Every point of the two edges is on a side `a = ±1` of the rectangle. -/
theorem exists_side_of_mem_tetraEdgePair {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ tetraEdgePair) :
    ∃ a b : ℝ, a ^ 2 = 1 ∧ |b| ≤ 1 ∧ y = twistedRectangle a b := by
  rw [tetraEdgePair, segment_eq_image, segment_eq_image] at hy
  rcases hy with ⟨θ, ⟨h0, h1⟩, rfl⟩ | ⟨θ, ⟨h0, h1⟩, rfl⟩
  · refine ⟨1, 1 - 2 * θ, by norm_num, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring
  · refine ⟨-1, 2 * θ - 1, by norm_num, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    ext k
    fin_cases k <;> simp [twistedRectangle, tetraVertex] <;> ring

/-- The two edges are further than `1/2` from the origin. -/
theorem half_le_norm_of_mem_tetraEdgePair {y : EuclideanSpace ℝ (Fin 3)} (hy :
    y ∈ tetraEdgePair) : 1 / 2 ≤ ‖y‖ := by
  obtain ⟨a, b, ha, -, rfl⟩ := exists_side_of_mem_tetraEdgePair hy
  rw [← pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero, norm_sq_twistedRectangle,
    ha]
  nlinarith [sq_nonneg b]

/-! ### Near a corner -/

/-- The sum of `1 - a²` and `1 - b²` at the point of the rectangle with `1 - ‖y‖² = δ` and the
height `t`, near a corner. -/
def cornerWidth (δ t : ℝ) : ℝ := 3 * δ / (1 + √(1 - 3 * δ * (t * (1 - t))))

/-- The direction of the point of the rectangle near the corner with the signs `sa`, `sb` at
which `1 - ‖y‖² = δ` and the height is `t`. -/
def cornerPoint (sa sb δ t : ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  (√(1 - δ))⁻¹ • twistedRectangle (sa * √(1 - t * cornerWidth δ t))
    (sb * √(1 - (1 - t) * cornerWidth δ t))

/-- The displacement at the distance `r` from the origin and the height `t` that carries the
squeezed side `a = ±1` into the level `t`. -/
def cornerMove (sa sb r t : ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  r • (cornerPoint sa sb (saddleDefect r) t - cornerPoint sa sb (saddleDefect r) 0)

section Corner

variable {sa sb δ t r : ℝ}

/-- Bounds for the width near a corner. -/
theorem cornerWidth_spec (hδ : 0 ≤ δ) (hδ' : δ < 1 / 8) (ht : t ∈ Ioo (-(1 : ℝ) / 2) (3 / 2)) :
    0 < 1 - 3 * δ * (t * (1 - t)) ∧ 0 ≤ cornerWidth δ t ∧ 0 < 1 - t * cornerWidth δ t ∧
      0 < 1 - (1 - t) * cornerWidth δ t ∧
      t * (1 - t) * cornerWidth δ t ^ 2 - 2 * cornerWidth δ t + 3 * δ = 0 := by
  have hc1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hu : 0 < 1 - 3 * δ * (t * (1 - t)) := by
    nlinarith [mul_le_mul_of_nonneg_left hc1 (by linarith : 0 ≤ 3 * δ)]
  set u := √(1 - 3 * δ * (t * (1 - t))) with hudef
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 - 3 * δ * (t * (1 - t)) := Real.sq_sqrt hu.le
  have hX : cornerWidth δ t * (1 + u) = 3 * δ := by
    rw [cornerWidth, ← hudef, div_mul_cancel₀]
    linarith
  have hX0 : 0 ≤ cornerWidth δ t := div_nonneg (by linarith) (by linarith)
  have hX1 : cornerWidth δ t ≤ 3 / 8 := by nlinarith
  refine ⟨hu, hX0, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right ht.2.le hX0]
  · nlinarith [mul_le_mul_of_nonneg_right (by linarith [ht.1] : 1 - t ≤ 3 / 2) hX0]
  · have hk : t * (1 - t) * cornerWidth δ t * (1 + u) = 1 - u ^ 2 := by
      rw [mul_assoc _ (cornerWidth δ t), hX, hu2]
      ring
    have hk2 : t * (1 - t) * cornerWidth δ t = 1 - u := by
      have : (1 + u) * (t * (1 - t) * cornerWidth δ t - (1 - u)) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    nlinarith

/-- The squared distance of the point of the rectangle near a corner. -/
theorem norm_sq_cornerRect (hsa : sa ^ 2 = 1) (hsb : sb ^ 2 = 1) (hδ : 0 ≤ δ) (hδ' : δ < 1 / 8)
    (ht : t ∈ Ioo (-(1 : ℝ) / 2) (3 / 2)) :
    ‖twistedRectangle (sa * √(1 - t * cornerWidth δ t))
      (sb * √(1 - (1 - t) * cornerWidth δ t))‖ ^ 2 = 1 - δ := by
  obtain ⟨-, -, h1, h2, h3⟩ := cornerWidth_spec hδ hδ' ht
  rw [norm_sq_twistedRectangle, mul_pow, mul_pow, hsa, hsb, Real.sq_sqrt h1.le,
    Real.sq_sqrt h2.le]
  linear_combination h3 / 3

/-- The corner points are unit vectors. -/
theorem norm_cornerPoint (hsa : sa ^ 2 = 1) (hsb : sb ^ 2 = 1) (hδ : 0 ≤ δ) (hδ' : δ < 1 / 8)
    (ht : t ∈ Ioo (-(1 : ℝ) / 2) (3 / 2)) : ‖cornerPoint sa sb δ t‖ = 1 := by
  have h := norm_sq_cornerRect hsa hsb hδ hδ' ht
  rw [cornerPoint, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← h,
    Real.sqrt_sq (norm_nonneg _), inv_mul_cancel₀]
  intro h0
  rw [h0] at h
  linarith

/-- At the defect `0` the corner point is the corner. -/
theorem cornerPoint_zero : cornerPoint sa sb 0 t = twistedRectangle sa sb := by
  simp [cornerPoint, cornerWidth]

/-- From the radius `1` on there is no displacement. -/
theorem cornerMove_of_one_le (h : 1 ≤ r) : cornerMove sa sb r t = 0 := by
  rw [cornerMove, saddleDefect_of_one_le h, cornerPoint_zero, cornerPoint_zero, sub_self,
    smul_zero]

/-- The domain of the displacement. -/
theorem isOpen_cornerDomain : IsOpen (Ioi (3 / 4 : ℝ) ×ˢ Ioo (-(1 : ℝ) / 2) (3 / 2)) :=
  isOpen_Ioi.prod isOpen_Ioo

/-- The displacement is smooth. -/
theorem contDiffOn_cornerMove (sa sb : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => cornerMove sa sb q.1 q.2)
      (Ioi (3 / 4 : ℝ) ×ˢ Ioo (-(1 : ℝ) / 2) (3 / 2)) := by
  intro q hq
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => saddleDefect q.1) q :=
    (contDiff_saddleDefect.comp contDiff_fst).contDiffAt
  have key : ∀ (τ : ℝ × ℝ → ℝ), ContDiffAt ℝ ∞ τ q → τ q ∈ Ioo (-(1 : ℝ) / 2) (3 / 2) →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => cornerPoint sa sb (saddleDefect q.1) (τ q)) q := by
    intro τ hτ hmem
    obtain ⟨hu, -, h1, h2, -⟩ :=
      cornerWidth_spec (saddleDefect_nonneg q.1) (saddleDefect_lt hq.1) hmem
    have hX : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => cornerWidth (saddleDefect q.1) (τ q)) q := by
      refine (contDiffAt_const.mul hd).div (contDiffAt_const.add
        ((contDiffAt_const.sub ((contDiffAt_const.mul hd).mul
          (hτ.mul (contDiffAt_const.sub hτ)))).sqrt hu.ne')) ?_
      have := Real.sqrt_nonneg (1 - 3 * saddleDefect q.1 * (τ q * (1 - τ q)))
      linarith
    have hs : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (√(1 - saddleDefect q.1))⁻¹) q := by
      have h3 : 0 < 1 - saddleDefect q.1 := by linarith [saddleDefect_lt (r := q.1) hq.1]
      exact ((contDiffAt_const.sub hd).sqrt h3.ne').inv (Real.sqrt_pos.2 h3).ne'
    exact hs.smul (contDiff_twistedRectangle.contDiffAt.comp q
      ((contDiffAt_const.mul ((contDiffAt_const.sub (hτ.mul hX)).sqrt h1.ne')).prodMk
        (contDiffAt_const.mul
          ((contDiffAt_const.sub ((contDiffAt_const.sub hτ).mul hX)).sqrt h2.ne'))))
  exact (contDiffAt_fst.smul ((key _ contDiffAt_snd hq.2).sub
    (key _ contDiffAt_const (by norm_num)))).contDiffWithinAt

/-- The signs of the coordinates of a corner point are those of the corner. -/
theorem cornerPoint_sign (hsa : sa ^ 2 = 1) (hsb : sb ^ 2 = 1) (hδ : 0 ≤ δ) (hδ' : δ < 1 / 8)
    (ht : t ∈ Ioo (-(1 : ℝ) / 2) (3 / 2)) (hr : 0 < r) :
    0 < sa * (r • cornerPoint sa sb δ t) 0 ∧ 0 < sb * (r • cornerPoint sa sb δ t) 2 := by
  obtain ⟨-, -, h1, h2, -⟩ := cornerWidth_spec hδ hδ' ht
  have hs : 0 < (√(1 - δ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  obtain ⟨c0, -, c2⟩ := twistedRectangle_coords (sa * √(1 - t * cornerWidth δ t))
    (sb * √(1 - (1 - t) * cornerWidth δ t))
  simp only [cornerPoint, PiLp.smul_apply, smul_eq_mul, c0, c2]
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_eq (b := r * (√(1 - δ))⁻¹ * (√3)⁻¹ * √(1 - t * cornerWidth δ t)) ?_ ?_
    · positivity
    · linear_combination -(r * (√(1 - δ))⁻¹ * (√3)⁻¹ * √(1 - t * cornerWidth δ t)) * hsa
  · refine lt_of_lt_of_eq
      (b := r * (√(1 - δ))⁻¹ * (√3)⁻¹ * √(1 - (1 - t) * cornerWidth δ t)) ?_ ?_
    · positivity
    · linear_combination -(r * (√(1 - δ))⁻¹ * (√3)⁻¹ * √(1 - (1 - t) * cornerWidth δ t)) * hsb

/-- A point of the squeezed graph at a distance more than `3/4`, with the signs of a corner, is
given by the corner point at its height. -/
theorem saddleSqueeze_graph {a b : ℝ} (hsa : sa ^ 2 = 1) (hsb : sb ^ 2 = 1) (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) (hc : ¬(|a| = 1 ∧ |b| = 1)) (hpa : 0 < sa * a) (hpb : 0 < sb * b)
    (hr : 3 / 4 < ‖saddleSqueeze (twistedRectangle a b)‖) :
    ‖saddleSqueeze (twistedRectangle a b)‖ < 1 ∧
      saddleSqueeze (twistedRectangle a b) = ‖saddleSqueeze (twistedRectangle a b)‖ •
        cornerPoint sa sb (saddleDefect ‖saddleSqueeze (twistedRectangle a b)‖)
          (saddleHeight a b) := by
  have hA : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).2 ha
  have hB : b ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one b).2 hb
  have hw := rectWidth_pos ha hb hc
  set y := twistedRectangle a b with hy
  set r := ‖saddleSqueeze y‖ with hrdef
  set t := saddleHeight a b with ht
  have hn := norm_sq_twistedRectangle a b
  have hyn : ‖y‖ < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), hy, hn]
    nlinarith [mul_le_mul_of_nonneg_left hB (sq_nonneg a)]
  have hr1 : r < 1 := norm_saddleSqueeze_lt_one hyn
  refine ⟨hr1, ?_⟩
  have hsq := sq_eq_of_saddleSqueezeProfile_eq (norm_saddleSqueeze y).symm hr hr1
  rw [← hrdef, hy, hn] at hsq
  have hP := saddleHeight_mul hw.ne'
  rw [← ht] at hP
  set X := 2 - a ^ 2 - b ^ 2 with hX
  set δ := saddleDefect r
  have eA : a ^ 2 = 1 - t * X := by linarith
  have eB : b ^ 2 = 1 - (1 - t) * X := by linear_combination -hP - hX
  clear_value X
  have e3 : 3 * δ = 2 * X - t * (1 - t) * X ^ 2 := by
    rw [eA, eB] at hsq
    linear_combination 3 * hsq
  have hu : 0 ≤ 1 - t * (1 - t) * X := by
    nlinarith [mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (2 * t - 1)] : t * (1 - t) ≤ 1 / 4) hw.le, sq_nonneg a, sq_nonneg b]
  have hcw : cornerWidth δ t = X := by
    have : √(1 - 3 * δ * (t * (1 - t))) = 1 - t * (1 - t) * X := by
      rw [show 1 - 3 * δ * (t * (1 - t)) = (1 - t * (1 - t) * X) ^ 2 by rw [e3]; ring,
        Real.sqrt_sq hu]
    rw [cornerWidth, this, div_eq_iff (by linarith), e3]
    ring
  have ea : sa * √(1 - t * cornerWidth δ t) = a := by
    rw [hcw, ← eA, show a ^ 2 = (sa * a) ^ 2 by rw [mul_pow, hsa, one_mul], Real.sqrt_sq hpa.le,
      ← mul_assoc, ← pow_two, hsa, one_mul]
  have eb : sb * √(1 - (1 - t) * cornerWidth δ t) = b := by
    rw [hcw, ← eB, show b ^ 2 = (sb * b) ^ 2 by rw [mul_pow, hsb, one_mul], Real.sqrt_sq hpb.le,
      ← mul_assoc, ← pow_two, hsb, one_mul]
  have hs : √(1 - δ) = ‖y‖ := by
    rw [← hsq, ← hn, Real.sqrt_sq (norm_nonneg _)]
  rw [cornerPoint, ea, eb, hs, ← hy, smul_smul, hrdef, norm_saddleSqueeze, saddleSqueeze_apply]

/-- Conversely the corner points at the heights in `[0, 1]` give points of the squeezed model. -/
theorem smul_cornerPoint_mem (hsa : sa ^ 2 = 1) (hsb : sb ^ 2 = 1) (hr : 3 / 4 < r) (hr1 : r < 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (r • cornerPoint sa sb (saddleDefect r) t, t) ∈
      Prod.map saddleSqueeze id '' saddlePicture 2 := by
  have hδ := saddleDefect_pos hr1
  have hδ' := saddleDefect_lt hr
  have ht' : t ∈ Ioo (-(1 : ℝ) / 2) (3 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, hX0, h1, h2, h3⟩ := cornerWidth_spec hδ.le hδ' ht'
  have hn := norm_sq_cornerRect hsa hsb hδ.le hδ' ht'
  set δ := saddleDefect r with hδdef
  set X := cornerWidth δ t
  set a := sa * √(1 - t * X) with ha
  set b := sb * √(1 - (1 - t) * X) with hb
  have hX : 0 < X := by
    rcases hX0.eq_or_lt with h | h
    · rw [← h] at h3
      linarith
    · exact h
  have hA : a ^ 2 = 1 - t * X := by rw [ha, mul_pow, hsa, one_mul, Real.sq_sqrt h1.le]
  have hB : b ^ 2 = 1 - (1 - t) * X := by rw [hb, mul_pow, hsb, one_mul, Real.sq_sqrt h2.le]
  have hh : saddleHeight a b = t := by
    rw [saddleHeight, hA, hB, show 1 - (1 - t * X) + (1 - (1 - (1 - t) * X)) = X by ring,
      show 1 - (1 - t * X) = t * X by ring, mul_div_cancel_right₀ _ hX.ne']
  have hm : (twistedRectangle a b, t) ∈ saddlePicture 2 := by
    rw [saddlePicture_two_eq]
    refine Or.inl ⟨a, b, (sq_le_one_iff_abs_le_one a).1 ?_, (sq_le_one_iff_abs_le_one b).1 ?_,
      ?_, by rw [hh]⟩
    · nlinarith [mul_nonneg ht.1 hX.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hX.le]
    · rintro ⟨e1, e2⟩
      have e1' : a ^ 2 = 1 := by rw [← sq_abs, e1, one_pow]
      have e2' : b ^ 2 = 1 := by rw [← sq_abs, e2, one_pow]
      nlinarith
  refine ⟨_, hm, Prod.ext ?_ rfl⟩
  show saddleSqueeze (twistedRectangle a b) = r • cornerPoint sa sb δ t
  rw [saddleSqueeze_apply, saddleSqueezeProfile_eq_of_sq (norm_nonneg _) hn hr hr1, cornerPoint,
    smul_smul, ← hn, Real.sqrt_sq (norm_nonneg _)]

end Corner

end Knot
