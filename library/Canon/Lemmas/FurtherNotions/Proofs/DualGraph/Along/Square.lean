/-
The square of a coupon from a rectangle in a tetrahedron.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Rectangle
import Canon.Lemmas.RibbonGraph.HeightProfiles

/-!
# Squares that are rectangles in a tetrahedron

A smooth square which is an upright rectangle in the coordinates of a tetrahedron of class `C¹`
extends to a square from which the lines of a dual graph can start: beyond its sides it is squeezed
into a small neighbourhood, where its differential is nearly that of the rectangle.

## Main results

* `FurtherNotions.DualGraph.exists_couponSquare_of_rectangle`.
-/

open Set Filter Function Metric RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.DualGraph

/-- **The line squeezed beyond the unit interval**, into a small neighbourhood. -/
theorem exists_squeeze {δ : ℝ} (hδ : 0 < δ) : ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ x, 0 < deriv σ x) ∧ StrictMono σ ∧ EqOn σ id (Icc 0 1) ∧
    ∀ x ∈ Icc (-1 : ℝ) 2, σ x ∈ Icc (-δ) (1 + δ) := by
  obtain ⟨h, hs, hpos, -, -, hpq, hm, -, h0, h1⟩ := exists_height_profile (a := 3 / (1 + 2 * δ))
    (b := (δ - 1) / (1 + 2 * δ)) (p := 1 / 3) (q := 2 / 3) (by positivity) (by norm_num)
    (by norm_num) (by norm_num) (by
      rw [div_mul_eq_mul_div, ← add_div]
      exact div_pos (by linarith) (by linarith)) (by
      rw [div_mul_eq_mul_div, ← add_div, div_lt_one (by linarith)]
      linarith)
  set σ : ℝ → ℝ := fun x => (1 + 2 * δ) * h ((x + 1) / 3) - δ with hσ
  have hd (x : ℝ) : HasDerivAt σ ((1 + 2 * δ) * (deriv h ((x + 1) / 3) * (1 / 3))) x :=
    ((((hs.differentiable (by simp) _).hasDerivAt).comp x
      (((hasDerivAt_id x).add_const 1).div_const 3)).const_mul _).sub_const δ
  have hc : ContDiff ℝ ∞ σ := (contDiff_const.mul (hs.comp (by fun_prop))).sub contDiff_const
  refine ⟨σ, hc, fun x => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [(hd x).deriv]
    have := hpos ((x + 1) / 3)
    positivity
  · have := hm (show (x + 1) / 3 < (y + 1) / 3 by linarith)
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left this (by linarith)) _
  · have := (hpq ((x + 1) / 3) ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    simp only [hσ, id_eq, this]
    field_simp
    ring
  · have := hm.monotone (show 0 ≤ (x + 1) / 3 by linarith [hx.1])
    rw [h0] at this
    have := mul_nonneg (show 0 ≤ 1 + 2 * δ by linarith) this
    simp only [hσ]
    linarith
  · have := hm.monotone (show (x + 1) / 3 ≤ 1 by linarith [hx.2])
    rw [h1] at this
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + 2 * δ by linarith)
    simp only [hσ]
    linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] {T : TriangulationB M}
  {s : T.Simplex 3} {e r : ℝ}

/-- **A square that is a rectangle in a tetrahedron** extends to one from which lines start. -/
theorem exists_couponSquare_of_rectangle (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (he : e = 1 ∨ e = -1)
    (hr : 0 < r) (hr4 : r < 1 / 4) {g : ℝ × ℝ → M} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hOs : unitSquare ⊆ O) (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ g O)
    (hgs : ∀ q ∈ unitSquare, g q ∈ T.simplex s.1 ∧ cellCoord T s (g q) = rectangle r e q) :
    ∃ Q : CouponSquare s e, Q.threshold = r / 2 ∧ EqOn Q.square g unitSquare := by
  have hcell : ∀ q ∈ unitSquare, g q ∈ cellInterior s := fun q hq j => by
    rw [← congrFun (bary_cellCoord (hgs q hq).1) j, (hgs q hq).2, bary_rectangle]
    have h1 := mul_nonneg hr.le hq.1.1
    have h2 := mul_le_mul_of_nonneg_left hq.1.2 hr.le
    have h3 := mul_nonneg hr.le hq.2.1
    have h4 := mul_le_mul_of_nonneg_left hq.2.2 hr.le
    rcases he with rfl | rfl <;> fin_cases j <;> simp <;> linarith
  set G : ℝ × ℝ → ℝ × ℝ × ℝ := cellCoord T s ∘ g
  set U : Set (ℝ × ℝ) := O ∩ g ⁻¹' cellInterior s
  have hU : IsOpen U := hg.continuousOn.isOpen_inter_preimage hO (isOpen_cellInterior s)
  have hG : ContDiffOn ℝ 1 G U := fun q hq => (contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_cellCoord hT hq.2).comp q ((hg.contMDiffAt (hO.mem_nhds hq.1)).of_le
      (by simp)))).contDiffWithinAt
  have hGd : ∀ q ∈ U, HasFDerivAt G (fderiv ℝ G q) q := fun q hq =>
    ((hG.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  have hGs : ∀ q ∈ unitSquare, fderiv ℝ G q = rectangleRate r e := fun q hq =>
    (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).eq
      (hGd q ⟨hOs hq, hcell q hq⟩).hasFDerivWithinAt
      ((hasFDerivAt_rectangle r e q).hasFDerivWithinAt.congr (fun w hw => (hgs w hw).2)
        (hgs q hq).2)
  -- the neighbourhood
  set V : Set (ℝ × ℝ) :=
    U ∩ fderiv ℝ G ⁻¹' (ball (rectangleRate r e) (r / 8) ∩ closeDifferentials e)
  have hV : IsOpen V := (hG.continuousOn_fderiv_of_isOpen hU le_rfl).isOpen_inter_preimage hU
    (isOpen_ball.inter (isOpen_closeDifferentials e))
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare
    ).exists_thickening_subset_open hV fun q hq => ⟨⟨hOs hq, hcell q hq⟩, by
      rw [mem_preimage, hGs q hq]
      exact ⟨mem_ball_self (by linarith), rectangleRate_mem hr he⟩⟩
  set η := min (δ / 2) 1
  have hη : 0 < η := lt_min (half_pos hδ) one_pos
  set B : Set (ℝ × ℝ) := Icc (-η) (1 + η) ×ˢ Icc (-η) (1 + η)
  have hBV : B ⊆ V := fun q hq => hδV (mem_thickening_iff.2
    ⟨(projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2),
      ⟨(projIcc 0 1 zero_le_one q.1).2, (projIcc 0 1 zero_le_one q.2).2⟩, by
      have h1 : ∀ x ∈ Icc (-η) (1 + η), |x - projIcc 0 1 zero_le_one x| ≤ η := fun x hx => by
        rw [coe_projIcc, abs_le]
        rcases le_total x 0 with h | h
        · rw [min_eq_right (by linarith), max_eq_left h]
          constructor <;> linarith [hx.1]
        rcases le_total x 1 with h' | h'
        · rw [min_eq_right h', max_eq_right h]
          constructor <;> linarith
        · rw [min_eq_left h', max_eq_right zero_le_one]
          constructor <;> linarith [hx.2]
      exact (max_le (h1 _ hq.1) (h1 _ hq.2)).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hδ))⟩)
  have hBs : unitSquare ⊆ B := fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩,
    by linarith [hq.2.1], by linarith [hq.2.2]⟩
  -- the square is nearly the rectangle there
  have hdiff : ∀ q ∈ B, ∀ q' ∈ B,
      ‖G q' - G q - rectangleRate r e (q' - q)‖ ≤ r / 8 * ‖q' - q‖ := fun q hq q' hq' =>
    ((convex_Icc _ _).prod (convex_Icc _ _) : Convex ℝ B
      ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun w hw => (hGd w (hBV hw).1).hasFDerivWithinAt)
        (fun w hw => (mem_ball_iff_norm.1 (hBV hw).2.1).le) hq hq'
  obtain ⟨σ, hσ, hσd, hσm, hσi, hσB⟩ := exists_squeeze hη
  set sq : ℝ × ℝ → ℝ × ℝ := fun q => (σ q.1, σ q.2)
  have hsq : ContDiff ℝ ∞ sq := (hσ.comp contDiff_fst).prodMk (hσ.comp contDiff_snd)
  have hsB : ∀ q ∈ wideSquare, sq q ∈ B := fun q hq => ⟨hσB _ hq.1, hσB _ hq.2⟩
  have hsi : ∀ q ∈ unitSquare, sq q = q := fun q hq => Prod.ext (hσi hq.1) (hσi hq.2)
  have hd : ∀ q ∈ wideSquare, DifferentiableAt ℝ (G ∘ sq) q ∧ ∀ v, fderiv ℝ (G ∘ sq) q v =
      fderiv ℝ G (sq q) (deriv σ q.1 * v.1, deriv σ q.2 * v.2) := fun q hq => by
    have h1 : ∀ x, HasDerivAt σ (deriv σ x) x := fun x =>
      (hσ.differentiable (by simp) x).hasDerivAt
    have h := (hGd _ (hBV (hsB q hq)).1).comp q
      (((h1 q.1).hasFDerivAt.comp q hasFDerivAt_fst).prodMk
        ((h1 q.2).hasFDerivAt.comp q hasFDerivAt_snd))
    refine ⟨h.differentiableAt, fun v => ?_⟩
    rw [h.fderiv]
    simp [mul_comm]
  have hds : ∀ q ∈ unitSquare, fderiv ℝ (G ∘ sq) q = rectangleRate r e := fun q hq => by
    refine (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq).eq
      (hd q (unitSquare_subset_wideSquare hq)).1.hasFDerivAt.hasFDerivWithinAt
      ((hasFDerivAt_rectangle r e q).hasFDerivWithinAt.congr (fun w hw => ?_) ?_)
    · rw [comp_apply, hsi w hw]
      exact (hgs w hw).2
    · rw [comp_apply, hsi q hq]
      exact (hgs q hq).2
  have hl : ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2), legStart e i t ∈ wideSquare := fun i t ht =>
    legStart_mem he i ht
  -- the straight stretches
  have hdl : ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2), fderiv ℝ (G ∘ sq) (legStart e i t) (0, legSide e i) =
      deriv σ (legStart e i t).2 • fderiv ℝ G (sq (legStart e i t)) (0, legSide e i) :=
    fun i t ht => by
      rw [(hd _ (hl i t ht)).2, ← map_smul]
      simp
  have hst : ∀ i, ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ≥ 0, (0 < t → 0 < t') ∧
      sq (legStart e i t) = legStart e i t' := fun i t ht => by
    have h1 : σ (legPlace i) = legPlace i := hσi (by fin_cases i <;> norm_num [legPlace])
    rcases legSide_eq he i with h | h
    · have h2 : σ 1 = 1 := hσi ⟨zero_le_one, le_rfl⟩
      refine ⟨σ (1 + t) - 1, sub_nonneg.2 (h2.ge.trans (hσm.monotone (by linarith [ht.1]))),
        fun h0 => sub_pos.2 (h2.ge.trans_lt (hσm (by linarith))), Prod.ext h1 ?_⟩
      simp only [sq, legStart, h]
      rw [show 1 / 2 + 1 * (1 / 2 + t) = 1 + t by ring]
      ring
    · have h2 : σ 0 = 0 := hσi ⟨le_rfl, zero_le_one⟩
      refine ⟨-σ (-t), neg_nonneg.2 ((hσm.monotone (by linarith [ht.1])).trans h2.le),
        fun h0 => neg_pos.2 ((hσm (by linarith)).trans_le h2.le), Prod.ext h1 ?_⟩
      simp only [sq, legStart, h]
      rw [show 1 / 2 + -1 * (1 / 2 + t) = -t by ring]
      ring
  have h0 : ∀ i, legStart e i 0 ∈ unitSquare := fun i => by
    refine ⟨by fin_cases i <;> norm_num [legStart, legPlace], ?_⟩
    show 1 / 2 + legSide e i * (1 / 2 + 0) ∈ Icc (0 : ℝ) 1
    rcases legSide_eq he i with h | h <;> rw [h] <;> norm_num
  have hnear : ∀ i, ∀ t ≥ 0, legStart e i t ∈ B →
      ‖G (legStart e i t) - rectangle r e (legStart e i t)‖ ≤ r / 8 * t := fun i t ht hB => by
    have h0 := h0 i
    have h1 := hdiff _ (hBs h0) _ hB
    have h2 : G (legStart e i 0) = rectangle r e (legStart e i 0) := (hgs _ h0).2
    have h3 : ‖legStart e i t - legStart e i 0‖ = t := by
      rcases legSide_eq he i with h | h <;>
        simp [legStart, h, Prod.norm_def, abs_of_nonneg ht, ht]
    rw [h2, h3] at h1
    refine le_of_eq_of_le (congrArg norm ?_) h1
    simp only [rectangle, map_sub]
    abel
  refine ⟨{
    square := g ∘ sq
    threshold := r / 2
    threshold_lt := by linarith
    smooth := ⟨sq ⁻¹' O, hO.preimage hsq.continuous, fun q hq => (hBV (hsB q hq)).1.1,
      hg.comp hsq.contMDiff.contMDiffOn fun q hq => hq⟩
    mem_cellInterior := fun q hq => (hBV (hsB q hq)).1.2
    differentiableAt := fun q hq => (hd q hq).1
    across := fun q hq v hv => by
      rw [show fderiv ℝ (cellCoord T s ∘ g ∘ sq) q = _ from hds q hq]
      exact across_rectangleRate hr he hv
    injOn_shadow := fun q h q' h' heq => by
      set w := sq q' - sq q with hw
      have h1 := norm_shadow_le (G (sq q') - G (sq q) - rectangleRate r e w)
      have h2 : shadow (G (sq q')) = shadow (G (sq q)) := heq.symm
      rw [map_sub, map_sub, h2, sub_self, zero_sub, norm_neg] at h1
      have h3 := (mul_norm_le_norm_shadow hr.le he w).trans
        (h1.trans (mul_le_mul_of_nonneg_left (hdiff _ (hsB q h) _ (hsB q' h')) zero_le_two))
      have h4 := sub_eq_zero.1 (norm_le_zero_iff.1
        (by nlinarith [norm_nonneg w] : ‖sq q' - sq q‖ ≤ 0))
      exact Prod.ext (hσm.injective (congrArg Prod.fst h4)).symm
        (hσm.injective (congrArg Prod.snd h4)).symm
    height_le := fun q h i => by
      rw [comp_apply, hsi q h, (hgs q h).2]
      exact height_rectangle_le hr.le he h i
    lt_height := fun i t ht => by
      have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], ht.2⟩
      obtain ⟨t', h1, h2, h3⟩ := hst i t ht'
      have h4 := hnear i t' h1 (h3 ▸ hsB _ (hl i t ht'))
      have h5 := mul_pos hr (h2 (by linarith [ht.1]))
      have h6 := height_rectangle r e (legStart e i t') i
      rw [comp_apply, h3]
      show r / 2 < height i (G (legStart e i t'))
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le, Prod.fst_sub,
        Prod.snd_sub] at h4
      simp only [legStart, legSide] at h4 h6 ⊢
      rw [height_eq] at h6 ⊢
      rcases he with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ ((i : ℕ) + 1) with hp | hp <;>
        rw [hp] at h4 h6 ⊢ <;> linarith
    inQuarter := fun i t ht => by
      obtain ⟨t', h1, h2, h3⟩ := hst i t ht
      have h4 := hnear i t' h1 (h3 ▸ hsB _ (hl i t ht))
      rw [comp_apply, h3]
      show InQuarter i (bary (G (legStart e i t')))
      have h5 : t' ≤ 1 := by
        have h5 := (h3 ▸ hsB _ (hl i t ht)).2
        simp only [legStart] at h5
        rcases legSide_eq he i with h | h <;> rw [h] at h5 <;>
          linarith [h5.1, h5.2, min_le_right (δ / 2) 1]
      have h6 := mul_le_mul_of_nonneg_left h5 hr.le
      have h7 := mul_nonneg hr.le h1
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le, Prod.fst_sub,
        Prod.snd_sub, rectangle, rectangleRate_apply, centre, Prod.fst_add, Prod.snd_add] at h4
      generalize G (legStart e i t') = w at h4 ⊢
      rcases he with rfl | rfl <;> fin_cases i <;>
        simp [InQuarter, bary_apply, legStart, legSide, legPlace, Fin.add_def, Fin.rev] at h4 ⊢ <;>
        constructor <;> linarith
    falls := fun i t ht => by
      rw [show fderiv ℝ (cellCoord T s ∘ g ∘ sq) _ _ = _ from hdl i t ht, map_smul, Pi.smul_apply]
      exact mul_neg_of_pos_of_neg (hσd _) ((hBV (hsB _ (hl i t ht))).2.2 i).1
    front_up := fun i t ht => by
      rw [show fderiv ℝ (cellCoord T s ∘ g ∘ sq) _ _ = _ from hdl i t ht]
      have h1 : ∀ (x : ℝ) (a b c : ℝ × ℝ × ℝ), det3 (x • a) b c = x * det3 a b c :=
        fun x a b c => by
          simp [det3]; ring
      rw [h1, mul_left_comm]
      exact mul_neg_of_pos_of_neg (hσd _) ((hBV (hsB _ (hl i t ht))).2.2 i).2.1
    faceStep_front := fun i => by
      rw [show fderiv ℝ (cellCoord T s ∘ g ∘ sq) _ = _ from hds _ (h0 i)]
      exact (rectangleRate_mem hr he i).2.2 }, rfl, fun q hq => congrArg g (hsi q hq)⟩

end FurtherNotions.DualGraph

end
