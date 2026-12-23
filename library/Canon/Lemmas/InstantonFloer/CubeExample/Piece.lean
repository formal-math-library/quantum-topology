/-
The collared saddle as the image of the model saddle.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Collar
import Canon.Lemmas.Knot.SaddleCobordism.SaddleTetra

/-!
# The collared saddle in the ball

## Main definitions and results

* `InstantonFloer.CubeExample.ballEquation`: the saddle equations in the coordinates of the ball.
* `InstantonFloer.CubeExample.collarHomeo`: the height-preserving homeomorphism, the identity
  outside the open ball.
* `InstantonFloer.CubeExample.image_collarHomeo_saddlePicture`: it carries the model saddle onto
  the part of the zero set in the closed ball over the times `[0, 1]`.
-/

open Set Filter Topology Metric

noncomputable section

namespace InstantonFloer.CubeExample

/-- The saddle equations in the coordinates of the unit ball, time first. -/
def ballEquation (x : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ := saddleEquation (x.1, √3 • x.2)

/-- Height, horizontal and vertical coordinates of a point of the ball times the line. -/
def ballCoords : EuclideanSpace ℝ (Fin 3) × ℝ ≃ₜ ℝ × (ℝ × ℝ) × ℝ where
  toFun x := (x.2, (√3 * x.1 0, √3 * x.1 2), √3 * x.1 1)
  invFun c := ((√3)⁻¹ • !₂[c.2.1.1, c.2.2, c.2.1.2], c.1)
  left_inv x := by
    refine Prod.ext ?_ rfl
    ext k
    fin_cases k <;> simp
  right_inv c := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The squared norm in the coordinates. -/
theorem norm_sq_eq_ballCoords (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    3 * ‖x.1‖ ^ 2 = planeSq (ballCoords x).2.1 + (ballCoords x).2.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, planeSq, ballCoords, Homeomorph.homeomorph_mk_coe,
    Equiv.coe_fn_mk, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- The equations in the coordinates. -/
theorem ballEquation_eq_zero_iff (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ballEquation (x.2, x.1) = 0 ↔
      (ballCoords x).2.2 =
          (ballCoords x).2.1.1 * (ballCoords x).2.1.2 * shear (planeSq (ballCoords x).2.1) ∧
        circleCoord (ballCoords x).2.1 =
          saddleTime x.2 * bend (2 - planeSq (ballCoords x).2.1) := by
  rw [ballEquation, saddleEquation_eq_zero]
  simp only [planeEquation, levelEquation, radSq, planeSq, circleCoord, ballCoords,
    Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, PiLp.smul_apply, smul_eq_mul, sub_eq_zero]

/-- The height of the model surface. -/
def modelHeight (z : ℝ × ℝ) : ℝ := z.1 * z.2

/-- The height of the collared surface. -/
def collarHeight (z : ℝ × ℝ) : ℝ := z.1 * z.2 * shear (planeSq z)

/-- Both heights are heights inside the ball. -/
theorem isHeight_heights : IsHeight modelHeight ∧ IsHeight collarHeight := by
  have key : ∀ z r, planeSq z < 2 → r ^ 2 ≤ planeSq z / 2 → |r| < halfWidth z := by
    intro z r hz hr
    rw [halfWidth, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have amgm : ∀ z : ℝ × ℝ, (z.1 * z.2) ^ 2 ≤ planeSq z ^ 2 / 4 := fun z => by
    unfold planeSq
    nlinarith [sq_nonneg (z.1 ^ 2 - z.2 ^ 2)]
  have nn : ∀ z, 0 ≤ planeSq z := fun z => by unfold planeSq; positivity
  refine ⟨⟨continuous_fst.mul continuous_snd, fun z hz => key z _ hz ?_, fun z _ => rfl⟩,
    ⟨?_, fun z hz => key z _ hz ?_, fun z hz => ?_⟩⟩
  · rw [modelHeight]
    nlinarith [amgm z, nn z, mul_nonneg (nn z) (sub_nonneg.2 hz.le)]
  · exact (continuous_fst.mul continuous_snd).mul (continuous_iff_continuousAt.2 fun z =>
      (contDiffAt_shear (nn z)).continuousAt.comp continuous_planeSq.continuousAt)
  · have hd := shear_radicand_pos (nn z)
    rw [collarHeight, mul_pow, shear_sq (nn z), mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith [amgm z, mul_nonneg (nn z) (bend_nonneg (2 - planeSq z))]
  · rw [collarHeight, hz, shear, bend_of_le (by norm_num)]
    norm_num

/-- The homeomorphism from the model saddle to the collared one, height last. -/
def collarHomeo : EuclideanSpace ℝ (Fin 3) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) × ℝ :=
  (ballCoords.trans (graphShiftHomeo isPlanarFamily_collarFamily.1 isPlanarFamily_collarFamily.2
    isHeight_heights.1 isHeight_heights.2)).trans ballCoords.symm

/-- The homeomorphism in the coordinates. -/
theorem ballCoords_collarHomeo (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ballCoords (collarHomeo x) = graphShift modelHeight collarHeight collarFamily (ballCoords x) :=
  ballCoords.apply_symm_apply _

/-- The homeomorphism keeps the height. -/
theorem collarHomeo_snd (x : EuclideanSpace ℝ (Fin 3) × ℝ) : (collarHomeo x).2 = x.2 := by
  show (ballCoords (collarHomeo x)).1 = (ballCoords x).1
  rw [ballCoords_collarHomeo]
  exact graphShift_fst _

/-- The homeomorphism is the identity outside the open ball. -/
theorem collarHomeo_of_one_le {x : EuclideanSpace ℝ (Fin 3) × ℝ} (h : 1 ≤ ‖x.1‖) :
    collarHomeo x = x := by
  apply ballCoords.injective
  rw [ballCoords_collarHomeo]
  refine graphShift_of_not fun ⟨hz, hy⟩ => ?_
  have h1 := norm_sq_eq_ballCoords x
  rw [halfWidth, Real.lt_sqrt (abs_nonneg _), sq_abs] at hy
  nlinarith [one_le_pow₀ h (n := 2)]

/-- The corners of the rectangle are the vertices. -/
theorem exists_tetraVertex_eq {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    ∃ k, Knot.tetraVertex k = Knot.twistedRectangle a b := by
  rcases sq_eq_one_iff.1 ha with rfl | rfl <;> rcases sq_eq_one_iff.1 hb with rfl | rfl
  · exact ⟨0, by simp [Knot.tetraVertex, Knot.twistedRectangle]⟩
  · exact ⟨1, by simp [Knot.tetraVertex, Knot.twistedRectangle]⟩
  · exact ⟨3, by simp [Knot.tetraVertex, Knot.twistedRectangle]⟩
  · exact ⟨2, by simp [Knot.tetraVertex, Knot.twistedRectangle]⟩

/-- The coordinates of a point of the rectangle. -/
theorem ballCoords_twistedRectangle (a b t : ℝ) :
    ballCoords (Knot.twistedRectangle a b, t) = (t, (a, b), a * b) := by
  simp [ballCoords, Knot.twistedRectangle]

/-- The model saddle in the coordinates. -/
theorem mem_saddlePicture_two_iff (x : EuclideanSpace ℝ (Fin 3) × ℝ) :
    x ∈ Knot.saddlePicture 2 ↔ x.2 ∈ Icc (0 : ℝ) 1 ∧ planeSq (ballCoords x).2.1 ≤ 2 ∧
      (ballCoords x).2.2 = modelHeight (ballCoords x).2.1 ∧
      circleCoord (ballCoords x).2.1 = (2 * x.2 - 1) * (2 - planeSq (ballCoords x).2.1) := by
  constructor
  · intro hx
    have ht := (Knot.saddlePicture_two_subset hx).2
    rw [Knot.saddlePicture_two_eq] at hx
    rcases hx with ⟨a, b, ha, hb, hc, rfl⟩ | ⟨⟨k, hk⟩, -⟩
    · rw [ballCoords_twistedRectangle]
      have hw := Knot.rectWidth_pos ha hb hc
      refine ⟨ht, ?_, rfl, ?_⟩
      · unfold planeSq
        dsimp only
        linarith
      · have e := Knot.saddleHeight_mul hw.ne'
        unfold circleCoord planeSq
        dsimp only
        linear_combination -2 * e
    · obtain ⟨a, b, ha, hb, e⟩ := Knot.exists_sign_tetraVertex k
      have ex : x = (Knot.twistedRectangle a b, x.2) := Prod.ext (hk ▸ e) rfl
      refine ⟨ht, ?_⟩
      rw [ex, ballCoords_twistedRectangle]
      unfold planeSq modelHeight circleCoord
      dsimp only
      rw [ha, hb]
      exact ⟨by norm_num, rfl, by ring⟩
  · rintro ⟨⟨h0, h1⟩, hs, hy, hw⟩
    set z := (ballCoords x).2.1 with hz
    have ex : x = (Knot.twistedRectangle z.1 z.2, x.2) := ballCoords.injective (by
      rw [ballCoords_twistedRectangle]
      exact Prod.ext rfl (Prod.ext rfl hy))
    unfold circleCoord planeSq at hw
    unfold planeSq at hs
    rw [ex, Knot.saddlePicture_two_eq]
    rcases hs.eq_or_lt with hs | hs
    · obtain ⟨k, hk⟩ := exists_tetraVertex_eq (a := z.1) (b := z.2) (by nlinarith) (by nlinarith)
      exact Or.inr ⟨⟨k, hk⟩, h0, h1⟩
    · refine Or.inl ⟨z.1, z.2, ?_, ?_, fun hc => ?_, Prod.ext rfl ?_⟩
      · rw [← sq_le_one_iff_abs_le_one]
        nlinarith
      · rw [← sq_le_one_iff_abs_le_one]
        nlinarith
      · rw [← sq_abs z.1, ← sq_abs z.2, hc.1, hc.2] at hs
        norm_num at hs
      · show x.2 = Knot.saddleHeight z.1 z.2
        rw [Knot.saddleHeight, eq_div_iff (by linarith)]
        nlinarith

/-- In the band below the sphere the zero set is radial; inside the closed ball it lies in
`s ≤ 2`. -/
theorem planeSq_le_iff {x : EuclideanSpace ℝ (Fin 3) × ℝ} (h : ballEquation (x.2, x.1) = 0) :
    planeSq (ballCoords x).2.1 ≤ 2 ↔ ‖x.1‖ ≤ 1 := by
  have hn := norm_sq_eq_ballCoords x
  rw [ballEquation, saddleEquation_eq_zero] at h
  have hs : radSq (√3 • x.1) = planeSq (ballCoords x).2.1 := by
    simp [radSq, planeSq, ballCoords]
  have hy : (√3 • x.1) 1 = (ballCoords x).2.2 := by simp [ballCoords]
  have key : ‖x.1‖ ≤ 1 ↔ planeSq (ballCoords x).2.1 + (ballCoords x).2.2 ^ 2 ≤ 3 := by
    rw [← hn, ← sq_le_one_iff₀ (norm_nonneg x.1)]
    constructor <;> intro <;> linarith
  rw [key]
  rcases le_or_gt (7 / 4) (radSq (√3 • x.1)) with h74 | h74
  · obtain ⟨h2, h1, -⟩ := (zero_of_seven_fourths_le h74).1 h
    have : (ballCoords x).2.2 ^ 2 = planeSq (ballCoords x).2.1 / 2 := by
      rw [← hy, ← hs, radSq, h1, h2]
      ring
    rw [this]
    constructor <;> intro <;> linarith
  · have hb := sq_one_le_of_plane h.1
    rw [hy, hs] at hb
    rw [hs] at h74
    constructor <;> intro <;> linarith

/-- **The collared saddle.**  The homeomorphism carries the model saddle onto the zero set in the
closed ball over the times `[0, 1]`. -/
theorem image_collarHomeo_saddlePicture :
    collarHomeo '' Knot.saddlePicture 2 =
      {x | x.2 ∈ Icc (0 : ℝ) 1 ∧ ‖x.1‖ ≤ 1 ∧ ballEquation (x.2, x.1) = 0} := by
  obtain ⟨hP, hQ⟩ := isHeight_heights
  obtain ⟨hΦ, hΨ⟩ := isPlanarFamily_collarFamily
  have tgt : ∀ x : EuclideanSpace ℝ (Fin 3) × ℝ, planeSq (ballCoords x).2.1 ≤ 2 →
      ((ballEquation (x.2, x.1) = 0 ∧ ‖x.1‖ ≤ 1) ↔
        (ballCoords x).2.2 = collarHeight (ballCoords x).2.1 ∧
          circleCoord (ballCoords x).2.1 =
            saddleTime x.2 * bend (2 - planeSq (ballCoords x).2.1)) := by
    intro x hs
    rw [collarHeight, ← ballEquation_eq_zero_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, (planeSq_le_iff h).1 hs⟩⟩
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ht, hs, hy, hl⟩ := (mem_saddlePicture_two_iff w).1 hw
    rw [mem_ofPred_eq, collarHomeo_snd]
    have hc := ballCoords_collarHomeo w
    have hw2 : (ballCoords w).1 = w.2 := rfl
    rcases hs.eq_or_lt with hs2 | hs2
    · rw [graphShift_of_not fun h => h.1.ne hs2] at hc
      have := (tgt (collarHomeo w) (by rw [hc]; exact hs)).2
      rw [hc, collarHomeo_snd] at this
      refine ⟨ht, (this ?_).2, (this ?_).1⟩ <;>
        exact ⟨by rw [hy, hP.rim _ hs2, hQ.rim _ hs2],
          by rw [hl, hs2, sub_self, mul_zero, bend_of_le (by norm_num), mul_zero]⟩
    · rw [show ballCoords w = (w.2, (ballCoords w).2.1, modelHeight (ballCoords w).2.1) from
        Prod.ext hw2 (Prod.ext rfl hy), graphShift_graph hP _ hs2] at hc
      have hlev := (collarFamily_level w.2 hs2).1 (by rw [modelTime_of_mem ht]; exact hl)
      have := (tgt (collarHomeo w) (by rw [hc]; exact (hΦ.inside _ _ _ hs2).le)).2
      rw [hc, collarHomeo_snd] at this
      exact ⟨ht, (this ⟨rfl, hlev⟩).2, (this ⟨rfl, hlev⟩).1⟩
  · rintro ⟨ht, hn, he⟩
    have hs := (planeSq_le_iff he).2 hn
    obtain ⟨hy, hl⟩ := (tgt x hs).1 ⟨he, hn⟩
    rcases hs.eq_or_lt with hs2 | hs2
    · refine ⟨x, (mem_saddlePicture_two_iff x).2 ⟨ht, hs, ?_, ?_⟩, ?_⟩
      · rw [hy, hP.rim _ hs2, hQ.rim _ hs2]
      · rw [hl, hs2, sub_self, mul_zero, bend_of_le (by norm_num), mul_zero]
      · apply ballCoords.injective
        rw [ballCoords_collarHomeo, graphShift_of_not fun h => h.1.ne hs2]
    · set z := collarFamilyInv x.2 0 (ballCoords x).2.1 with hz
      have hzs : planeSq z < 2 := hΨ.inside _ _ _ hs2
      have hback : collarFamily x.2 0 z = (ballCoords x).2.1 := hΨ.left_inv _ _ _
      set w := ballCoords.symm (x.2, z, modelHeight z) with hw
      have hcw : ballCoords w = (x.2, z, modelHeight z) := ballCoords.apply_symm_apply _
      refine ⟨w, (mem_saddlePicture_two_iff w).2 ?_, ?_⟩
      · have hw2 : w.2 = x.2 := congrArg Prod.fst hcw
        rw [hw2, hcw, ← modelTime_of_mem ht]
        exact ⟨ht, hzs.le, rfl, (collarFamily_level x.2 hzs).2 (by rw [hback]; exact hl)⟩
      · apply ballCoords.injective
        rw [ballCoords_collarHomeo, hcw, graphShift_graph hP _ hzs, hback, ← hy]
        exact Prod.ext rfl rfl

end InstantonFloer.CubeExample
