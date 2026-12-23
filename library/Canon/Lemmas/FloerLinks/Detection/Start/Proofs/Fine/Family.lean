/-
Lemmas only: the smoothed sign of a fine interface makes a family of cuts.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Cut
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Fine.Axis
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Fine.Transverse

/-!
# From the function to the smoothed sign

On a fine enough subdivision the function that cuts an interface can be moved straight to the
smoothed sign of its samples, staying transversal to the level `1 / 16` of the value: where the
function has one sign near a vertex the smoothed sign has it too, and else both grow along the
axis off the coarse planes.

## Main results

* `FloerLinks.Lattice.IsSignedInterface.exists_threshold_smoothedSign`
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open FloerLinks.Detection (outerFaces mem_outerFaces IsCutFamily)
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {P : Finset Vertex} {g : Space → ℝ}

/-- **On a fine subdivision the smoothed sign of the samples makes a family of cuts** from the
function, and is transversal to the levels of the value where both signs are near. -/
theorem IsSignedInterface.exists_threshold_smoothedSign (h : IsSignedInterface N P g) :
    ∃ M₀, 0 < M₀ ∧ ∀ M, M₀ ≤ M →
      let Q := fineCubes M P
      let σ := sampledSign (N * M) g
      IsCutFamily (fun _ y => 1 / 16 - sideValue (N * M) 1 Q y)
          (fun t y => (1 - t) * g y + t * smoothedSign (N * M) Q σ y) ∧
        (∀ y, 0 < sideValue (N * M) 1 Q y → sideValue (N * M) 1 Q y < 1 →
          smoothedSign (N * M) Q σ y = 0 →
          ∃ w, fderiv ℝ (sideValue (N * M) 1 Q) y w = 0 ∧
            fderiv ℝ (smoothedSign (N * M) Q σ) y w ≠ 0) ∧
        ∀ y, ¬IsPureAt (N * M) 1 (signedLayout Q σ) y true →
          ¬IsPureAt (N * M) 1 (signedLayout Q σ) y false →
          ∃ w : Space, (∀ q, ¬IsInOverlap (N * M) 1 y q → w (axisIndex q) = 0) ∧
            fderiv ℝ (sideValue (N * M) 1 Q) y w = 0 ∧
            0 < fderiv ℝ (smoothedSign (N * M) Q σ) y w ∧
            0 ≤ fderiv ℝ (smoothedSign (N * M) Q σ) y w * smoothedSign (N * M) Q (fun _ => true) y -
              smoothedSign (N * M) Q σ y *
                fderiv ℝ (smoothedSign (N * M) Q fun _ => true) y w := by
  obtain ⟨M₁, hM₁, hsee⟩ := h.exists_threshold
  obtain ⟨M₂, -, hlayered⟩ := h.exists_threshold_layered
  refine ⟨max M₁ M₂, lt_max_of_lt_left hM₁, fun M hM => ?_⟩
  intro Q σ
  have hM' : 0 < M := hM₁.trans_le ((le_max_left _ _).trans hM)
  have hn : 0 < N * M := Nat.mul_pos h.pos hM'
  have hQ : IsTwoSided Q := h.twoSided.fineCubes hM'
  have hσ : IsLayeredSign Q σ := hlayered M ((le_max_right _ _).trans hM)
  set U := sideValue (N * M) 1 Q
  set T := smoothedSign (N * M) Q σ
  set E := smoothedSign (N * M) Q fun _ => true
  have hU : ContDiff ℝ ∞ U := contDiff_sideValue one_pos le_rfl
  have hTc : ContDiff ℝ ∞ T := contDiff_smoothedSign
  have hzero : ∀ y, 0 < U y → U y < 1 → T y = 0 → ∃ w, fderiv ℝ U y w = 0 ∧ fderiv ℝ T y w ≠ 0 :=
    fun y h₀ h₁ hT0 => by
      obtain ⟨w, -, hw, hw', -⟩ := hQ.exists_tangent_raising_smoothedSign hn hσ
        (show |T y| < E y by rw [hT0, abs_zero]; exact hQ.smoothedSign_true_pos h₀ h₁)
      exact ⟨w, hw, hw'.ne'⟩
  refine ⟨?_, hzero, fun y hneg hpos => hQ.exists_tangent_raising_smoothedSign hn hσ ?_⟩
  swap
  · rw [hQ.isPureAt_signedLayout_iff] at hneg hpos
    refine (abs_smoothedSign_le y).lt_of_ne fun e => ?_
    rcases abs_choice (T y) with e' | e' <;> rw [e'] at e <;>
      by_cases hc : cubeOf (N * M) y ∈ Q <;>
      simp only [hc, decide_true, decide_false, beq_self_eq_true, Bool.beq_eq_decide_eq,
        Bool.true_eq_false, Bool.false_eq_true, sideSgn, if_true, if_false, one_mul,
        neg_one_mul] at hneg hpos <;>
      first
        | exact hneg e
        | exact hpos e
        | exact hneg (neg_eq_iff_eq_neg.1 e)
        | exact hpos (neg_eq_iff_eq_neg.1 e)
  obtain ⟨r, hr⟩ := exists_radius_sideValue_eq_zero (P := Q) hn one_pos le_rfl
  refine ⟨contDiff_const.sub (hU.comp contDiff_snd),
    ((contDiff_const.sub contDiff_fst).mul (h.contDiff.comp contDiff_snd)).add
      (contDiff_fst.mul (hTc.comp contDiff_snd)),
    ⟨closedBall 0 r, isCompact_closedBall _ _, fun t _ y hy => ?_⟩, fun t _ y hy => ?_,
    fun t ht y hy hS => ?_⟩
  · show 0 < 1 / 16 - U y
    rw [show U y = 0 from hr y (by simpa using hy)]
    norm_num
  · have hy' : U y = 1 / 16 := by linarith [show 1 / 16 - U y = 0 from hy]
    rw [((hU.differentiable (by simp) y).hasFDerivAt.const_sub _).fderiv, neg_ne_zero]
    exact hQ.fderiv_sideValue_ne_zero hn one_pos le_rfl (show 0 < U y by linarith)
      (show U y < 1 by linarith)
  have hy' : U y = 1 / 16 := by linarith [show 1 / 16 - U y = 0 from hy]
  have h₀ : 0 < U y := by rw [hy']; norm_num
  have h₁ : U y < 1 := by rw [hy']; norm_num
  have hS' : (1 - t) * g y + t * T y = 0 := hS
  have hEpos : 0 < E y := hQ.smoothedSign_true_pos h₀ h₁
  suffices hw : ∃ w, fderiv ℝ U y w = 0 ∧
      (1 - t) * fderiv ℝ g y w + t * fderiv ℝ T y w ≠ 0 by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hQ.fderiv_sideValue_ne_zero hn one_pos le_rfl h₀ h₁)
    obtain ⟨w, hw, hw'⟩ := hw
    have hv' : fderiv ℝ U y v ≠ 0 := hv
    rw [(((hU.differentiable (by simp) y).hasFDerivAt.const_sub (1 / 16)).prodMk
      (((h.contDiff.differentiable (by simp) y).hasFDerivAt.const_mul (1 - t)).fun_add
        ((hTc.differentiable (by simp) y).hasFDerivAt.const_mul t))).fderiv]
    rintro ⟨α, β⟩
    refine ⟨(-α / fderiv ℝ U y v) • v +
      ((β - -α / fderiv ℝ U y v * ((1 - t) * fderiv ℝ g y v + t * fderiv ℝ T y v)) /
        ((1 - t) * fderiv ℝ g y w + t * fderiv ℝ T y w)) • w, ?_⟩
    simp only [ContinuousLinearMap.prod_apply, neg_apply, map_add, map_smul,
      add_apply, smul_apply, hw, smul_eq_mul]
    refine Prod.ext ?_ ?_
    · simp; field_simp
    · simp; field_simp; ring
  set v := vertexNear (N * M) y
  have hv : IsNear v (latticeCoords (N * M) y) := isNear_nearestVertex _
  obtain ⟨o, p, he⟩ : ∃ o p, IsExposed (↑(outerFaces Q) : Set Square) v o p := by
    by_contra! hnone
    refine hEpos.ne' ?_
    show smoothedSign (N * M) Q (fun _ => true) y = 0
    rw [smoothedSign_eq_sum hv]
    simp [hnone]
  have hball : y ∈ closedBall (vertexPoint (N * M) v) (2 / (N * M : ℕ)) :=
    mem_closedBall.2 ((dist_vertexPoint_le hn fun q => abs_sub_nearestVertex _ q).trans
      (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)))
  rcases hsee M ((le_max_left _ _).trans hM) v o p he with hs | ⟨a, ha, hax⟩
  · exfalso
    set b := decide (0 < g y) with hb
    have hTb : T y = sideSgn b * E y := (smoothedSign_eq_iff b).2 fun s _ hw => by
      obtain ⟨c, -, e⟩ := exists_octantFace_of_squareWeight_ne_zero hv hw.ne'
      rw [e]
      exact decide_eq_decide.2 (hs.pos_iff h.contDiff.continuous
        (latticeSpace_squareCentre_mem hn v c s.plane) hball)
    have hgy := hs y hball
    rw [hTb] at hS'
    rcases lt_or_gt_of_ne hgy with hg | hg
    · rw [hb, decide_eq_false (not_lt.2 hg.le)] at hS'
      simp only [sideSgn, Bool.false_eq_true, if_false] at hS'
      nlinarith [mul_nonneg ht.1 hEpos.le, mul_nonneg (sub_nonneg.2 ht.2) (neg_nonneg.2 hg.le)]
    · rw [hb, decide_eq_true hg] at hS'
      simp only [sideSgn, if_true] at hS'
      nlinarith [mul_nonneg ht.1 hEpos.le, mul_nonneg (sub_nonneg.2 ht.2) hg.le]
  rcases ht.2.eq_or_lt with rfl | ht1
  · obtain ⟨w, hw, hw'⟩ := hzero y h₀ h₁ (by linarith)
    exact ⟨w, hw, by simpa using hw'⟩
  obtain ⟨u, hu⟩ := hax.mul_pos h.contDiff
  obtain ⟨hUa, hTa⟩ := hQ.fderiv_axis_of_layers (σ := σ) hv
    (fun o p he => sampledSign_layers h.pos hM' h.contDiff ha hu he) he
  refine ⟨_, hUa, fun e => ?_⟩
  have e' : (1 - t) * (sideSgn u * fderiv ℝ g y (EuclideanSpace.single (axisIndex a) 1)) +
      t * (sideSgn u * fderiv ℝ T y (EuclideanSpace.single (axisIndex a) 1)) = 0 := by
    linear_combination sideSgn u * e
  nlinarith [mul_pos (sub_pos.2 ht1) (hu y hball), mul_nonneg ht.1 hTa]

end FloerLinks.Lattice

end
