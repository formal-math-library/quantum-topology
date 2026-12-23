/-
Charts of the cotangent bundle that are bent along a cone, with uniform constants.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Frame
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise

/-!
# Bent charts with uniform constants

The charts that are bent along a cone, in the complex frames of a family of almost complex
structures, are defined on a ball of one size and distort the cylindrical distance by a bounded
factor.  In the chart at a point of the cone, the cone is a linear subspace.

## Main results

* `KnotContact.IsRetraction.exists_bend`: the charts in the real frame.
* `KnotContact.IsRetraction.exists_chart`: the charts in the complex frames.
-/

open Set Topology Metric
open scoped ContDiff RealInnerProductSpace NNReal

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone relDist punctured isOpen_punctured fibreScaling)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- The differential of the displacements at a point of the cone is minus a projection. -/
theorem IsRetraction.fderiv_fderiv (hL : IsLagrangianCone L) (hN : IsRetraction L N) {x : Phase}
    (hx : x ∈ L) (w : Phase) : fderiv ℝ N x (fderiv ℝ N x w) = -fderiv ℝ N x w := by
  have h0 := (hN.contDiffOn.contDiffAt (isOpen_punctured.mem_nhds (hL.subset hx))).differentiableAt
    (by simp) |>.hasFDerivAt
  have h1 : HasFDerivAt (fun y => y + N y) (ContinuousLinearMap.id ℝ Phase + fderiv ℝ N x) x :=
    (hasFDerivAt_id x).add h0
  have h2 : HasFDerivAt N (fderiv ℝ N x) (x + N x) := by rwa [hN.eq_zero x hx, add_zero]
  have h3 := (h2.comp x h1).unique ((hasFDerivAt_const (0 : Phase) x).congr_of_eventuallyEq
    ((hN.add_mem x hx).mono fun y hy => hN.eq_zero _ hy))
  exact eq_neg_of_add_eq_zero_right (by simpa using congrArg (· w) h3)

/-- **The bent charts**, where the covector has size one. -/
theorem IsRetraction.exists_bend (hL : IsLagrangianCone L) (hN : IsRetraction L N) (R : ℝ) :
    ∃ r > 0, r ≤ 1 / 4 ∧ ∀ x : Phase, ‖x.2‖ = 1 → ‖x.1‖ ≤ R →
      (∀ w : Phase, ‖w‖ ≤ r → ‖fderiv ℝ N (x + w) - fderiv ℝ N x‖ ≤ 1 / 4) ∧
      ApproximatesLinearOn (bend N x) (ContinuousLinearMap.id ℝ Phase) (closedBall 0 r) (1 / 4) ∧
      (x ∈ L → ∀ w : Phase, ‖w‖ ≤ r → (bend N x w ∈ L ↔ fderiv ℝ N x w = 0)) := by
  have hc : ContinuousOn (fderiv ℝ N) punctured :=
    hN.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_punctured (by simp)
  have hK : IsCompact (closedBall (0 : Space) R ×ˢ sphere (0 : Space) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hK' : IsCompact (closedBall (0 : Space) (R + 1) ×ˢ
      (closedBall (0 : Space) 2 ∩ {y | 1 / 2 ≤ ‖y‖})) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm))
  have hK1 : closedBall (0 : Space) (R + 1) ×ˢ (closedBall (0 : Space) 2 ∩ {y | 1 / 2 ≤ ‖y‖}) ⊆
      punctured := fun x hx => norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.2.2)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hK'.uniformContinuousOn_of_continuous (hc.mono hK1)) (1 / 4) (by norm_num)
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn (hc.mono hK1)
  obtain ⟨η, hη, hη'⟩ := (hK.inter_left (isClosed_closure (s := L))).exists_thickening_subset_open
    (isOpen_interior (s := {y | y + N y ∈ L})) fun x hx => mem_interior_iff_mem_nhds.2
      (hN.add_mem x (hL.mem_of_mem_closure x hx.1 (ne_of_mem_of_not_mem hx.2.2 (by simp))))
  set r₀ := min (1 / 2) (min (δ / 2) (η / 2)) with hr₀
  have h0 : 0 < r₀ := by positivity
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hr : r₀ / (max M 0 + 3) * (max M 0 + 3) = r₀ := div_mul_cancel₀ _ (by positivity)
  have hrpos : 0 < r₀ / (max M 0 + 3) := by positivity
  set r := r₀ / (max M 0 + 3) with hr'
  have h1 : r₀ ≤ 1 / 2 := min_le_left _ _
  refine ⟨r, hrpos, by nlinarith, fun x hx hxR => ?_⟩
  -- the points near `x`
  have h2 {y : Phase} (hy : ‖y - x‖ ≤ r₀) : y ∈ closedBall (0 : Space) (R + 1) ×ˢ
      (closedBall (0 : Space) 2 ∩ {y | 1 / 2 ≤ ‖y‖}) := by
    have h3 := (norm_fst_le _).trans hy
    have h4 := (norm_snd_le _).trans hy
    rw [Prod.fst_sub] at h3
    rw [Prod.snd_sub] at h4
    have h5 := norm_sub_norm_le y.1 x.1
    have h6 := abs_le.1 ((abs_norm_sub_norm_le y.2 x.2).trans h4)
    refine ⟨by simpa using by linarith, by simpa using by linarith, ?_⟩
    show 1 / 2 ≤ ‖y.2‖
    linarith
  have h3 {y : Phase} (hy : ‖y - x‖ ≤ r₀) : ‖fderiv ℝ N y - fderiv ℝ N x‖ ≤ 1 / 4 := by
    have := hδ' y (h2 hy) x (h2 (by simpa using h0.le)) (by
      rw [dist_eq_norm]
      exact hy.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)))
    rw [dist_eq_norm] at this
    exact this.le
  have h4 {y z : Phase} (hy : ‖y - x‖ ≤ r₀) (hz : ‖z - x‖ ≤ r₀) :
      ‖N z - N y - fderiv ℝ N x (z - y)‖ ≤ 1 / 4 * ‖z - y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le' (s := closedBall x r₀)
      (fun w hw => (hN.contDiffOn.contDiffAt (isOpen_punctured.mem_nhds
        (hK1 (h2 (mem_closedBall_iff_norm.1 hw))))).differentiableAt (by simp))
      (fun w hw => h3 (mem_closedBall_iff_norm.1 hw)) (convex_closedBall _ _)
      (mem_closedBall_iff_norm.2 hy) (mem_closedBall_iff_norm.2 hz)
  have h5 {w : Phase} (hw : ‖w‖ ≤ r) : ‖x + w - x‖ ≤ r₀ := by
    rw [add_sub_cancel_left]
    nlinarith
  refine ⟨fun w hw => h3 (h5 hw), fun w hw w' hw' => ?_, fun hxL w hw => ?_⟩
  · have := h4 (h5 (mem_closedBall_zero_iff.1 hw')) (h5 (mem_closedBall_zero_iff.1 hw))
    rw [add_sub_add_left_eq_sub] at this
    refine (congrArg norm ?_).trans_le (this.trans_eq (by simp))
    simp only [bend, map_sub, ContinuousLinearMap.id_apply]
    abel
  have hz : x + w + N (x + w) ∈ L := interior_subset (s := {y | y + N y ∈ L})
    (hη' (mem_thickening_iff.2 ⟨x, ⟨subset_closure hxL, by simpa using hxR, by simpa using hx⟩, by
      rw [dist_eq_norm]
      exact (h5 hw).trans_lt
        (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη))⟩))
  have hb : bend N x w = x + w + N (x + w) - fderiv ℝ N x w := by
    rw [bend, hN.eq_zero x hxL, sub_zero, add_sub_assoc]
  refine ⟨fun hy => ?_, fun h => by rwa [hb, h, sub_zero]⟩
  have h6 : ‖fderiv ℝ N x w‖ ≤ max M 0 * ‖w‖ := (fderiv ℝ N x).le_of_opNorm_le
    ((hM x (h2 (by simpa using h0.le))).trans (le_max_left _ _)) w
  have h7 : ‖bend N x w - x - w‖ ≤ 1 / 4 * ‖w‖ := by
    have := h4 (y := x) (by simpa using h0.le) (h5 hw)
    rw [add_sub_cancel_left] at this
    refine (congrArg norm ?_).trans_le this
    rw [bend]
    abel
  have h8 : ‖bend N x w - x‖ ≤ 5 / 4 * ‖w‖ := by
    have := norm_add_le (bend N x w - x - w) w
    rw [sub_add_cancel] at this
    linarith
  have h9 : x + w + N (x + w) - x = bend N x w - x + fderiv ℝ N x w := by
    rw [hb]
    abel
  have h10 := h4 (y := x + w + N (x + w)) (z := bend N x w) (by
    rw [h9]
    have := norm_add_le (bend N x w - x) (fderiv ℝ N x w)
    nlinarith) (by nlinarith)
  rw [hN.eq_zero _ hy, hN.eq_zero _ hz, hb, sub_sub_cancel_left, map_neg,
    hN.fderiv_fderiv hL hxL, neg_neg, sub_self, zero_sub, norm_neg] at h10
  exact norm_le_zero_iff.1 (by linarith)

/-- The differential of the displacements commutes with the scalings of the covectors. -/
theorem IsRetraction.fderiv_scaleFibre (hN : IsRetraction L N) {c : ℝ} (hc : 0 < c) {x : Phase}
    (hx : x.2 ≠ 0) (w : Phase) :
    fderiv ℝ N (scaleFibre c x) (scaleFibre c w) = scaleFibre c (fderiv ℝ N x w) := by
  have h0 {y : Phase} (hy : y.2 ≠ 0) : HasFDerivAt N (fderiv ℝ N y) y :=
    ((hN.contDiffOn.contDiffAt (isOpen_punctured.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
  have h1 : HasFDerivAt N (fderiv ℝ N (scaleFibre c x)) (fibreScaling c x) :=
    h0 (smul_ne_zero hc.ne' hx)
  exact congrArg (· w) ((h1.comp x (fibreScaling c).hasFDerivAt).unique
    (((fibreScaling c).hasFDerivAt.comp x (h0 hx)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_punctured.mem_nhds hx) fun y hy => hN.map_scale y hy c hc)))

/-- The bent charts commute with the scalings of the covectors. -/
theorem IsRetraction.bend_scaleFibre (hN : IsRetraction L N) {c : ℝ} (hc : 0 < c) {x w : Phase}
    (hx : x.2 ≠ 0) (hw : (x + w).2 ≠ 0) :
    bend N (scaleFibre c x) (scaleFibre c w) = scaleFibre c (bend N x w) := by
  have h0 : scaleFibre c x + scaleFibre c w = scaleFibre c (x + w) :=
    ((fibreScaling c).map_add x w).symm
  rw [bend, h0, hN.map_scale _ hw c hc, hN.map_scale _ hx c hc, hN.fderiv_scaleFibre hc hx]
  simp only [bend, ← Compactness.fibreScaling_apply, map_add, map_sub]

/-- The bent charts send the origin to their points. -/
theorem bend_zero (N : Phase → Phase) (x : Phase) : bend N x 0 = x := by
  simp [bend]

/-- The differential of a bent chart. -/
theorem IsRetraction.hasFDerivAt_bend (hN : IsRetraction L N) {x w : Phase} (hw : (x + w).2 ≠ 0) :
    HasFDerivAt (bend N x)
      (ContinuousLinearMap.id ℝ Phase + (fderiv ℝ N (x + w) - fderiv ℝ N x)) w := by
  have h0 := ((hN.contDiffOn.contDiffAt (isOpen_punctured.mem_nhds hw)).differentiableAt
    (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (x + ·) (ContinuousLinearMap.id ℝ Phase) w := (hasFDerivAt_id w).const_add x
  exact h1.add (((h0.comp w h1).sub_const (N x)).sub (fderiv ℝ N x).hasFDerivAt)

/-- **The bent charts**, with constants that do not depend on the point and on the structure. -/
theorem IsRetraction.exists_chart (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (R : ℝ) :
    ∃ ρ > 0, ∃ C ≥ 1, ∀ T ∈ 𝒯, ∀ x : Phase, x.2 ≠ 0 → ‖x.1‖ ≤ R →
      (∀ v : Vec, ‖v‖ ≤ ρ → (x + complexFrame T.acs x v).2 ≠ 0 ∧ (nearby N T.acs x v).2 ≠ 0 ∧
        (fderiv ℝ (nearby N T.acs x) v).IsInvertible) ∧
      (∀ v v' : Vec, ‖v‖ ≤ ρ → ‖v'‖ ≤ ρ →
        ‖v - v'‖ ≤ C * relDist (nearby N T.acs x v) (nearby N T.acs x v') ∧
        relDist (nearby N T.acs x v) (nearby N T.acs x v') ≤ C * ‖v - v'‖) ∧
      (∀ y : Phase, relDist y x ≤ C⁻¹ * ρ → ∃ v : Vec, ‖v‖ ≤ ρ ∧ nearby N T.acs x v = y) ∧
      (x ∈ L → ∀ v : Vec, ‖v‖ ≤ ρ → (nearby N T.acs x v ∈ L ↔ v ∈ boundarySpace N T.acs x)) := by
  obtain ⟨C₀, hC₀, hP⟩ := exists_complexFrame_bound h𝒯 R
  obtain ⟨r, hr, hr4, hB⟩ := hN.exists_bend hL R
  obtain ⟨C₁, hC₁, hC₀₁⟩ : ∃ C₁ ≥ 1, C₀ ≤ C₁ := ⟨max C₀ 1, le_max_right _ _, le_max_left _ _⟩
  have hC₁' : 0 < C₁ := by positivity
  refine ⟨r / C₁, by positivity, 16 * C₁, by linarith, fun T hT x hx hxR => ?_⟩
  obtain ⟨hinv, hP⟩ := hP T hT x hx hxR
  have hc : 0 < ‖x.2‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have hx1 : ‖(scaleFibre ‖x.2‖⁻¹ x).2‖ = 1 := by simp [scaleFibre, norm_smul, hx]
  obtain ⟨hB1, hB2, hB3⟩ := hB (scaleFibre ‖x.2‖⁻¹ x) hx1 hxR
  set P := complexFrame T.acs x with hPdef
  set c := ‖x.2‖⁻¹ with hcdef
  set x' := scaleFibre c x with hx'
  -- the frame, scaled
  have hQ (v : Vec) : ‖scaleFibre c (P v)‖ ≤ C₁ * ‖v‖ ∧ ‖v‖ ≤ 2 * C₁ * ‖scaleFibre c (P v)‖ := by
    have h1 : ‖(scaleFibre c (P v)).2‖ = c * ‖(P v).2‖ := by
      simp [scaleFibre, norm_smul, hc.le]
    have h2 := norm_fst_le (scaleFibre c (P v))
    have h3 := norm_snd_le (scaleFibre c (P v))
    have h4 := (hP v).1
    rw [inv_mul_le_iff₀ hC₀, ← h1] at h4
    have h5 := (hP v).2
    rw [← h1] at h5
    have h6 := norm_nonneg (scaleFibre c (P v)).2
    have h7 := norm_nonneg (P v).1
    refine ⟨?_, h4.trans ?_⟩
    · rw [Prod.norm_def]
      have : C₀ * ‖v‖ ≤ C₁ * ‖v‖ := by gcongr
      exact max_le (by simp only [scaleFibre]; linarith) (by linarith)
    · calc C₀ * (‖(P v).1‖ + ‖(scaleFibre c (P v)).2‖)
          ≤ C₁ * (‖scaleFibre c (P v)‖ + ‖scaleFibre c (P v)‖) := by
            gcongr
            exact h2
        _ = _ := by ring
  have hQr {v : Vec} (hv : ‖v‖ ≤ r / C₁) : ‖scaleFibre c (P v)‖ ≤ r :=
    (hQ v).1.trans ((le_div_iff₀' hC₁').1 hv)
  have hne {v : Vec} (hv : ‖v‖ ≤ r / C₁) : (x + P v).2 ≠ 0 := fun h => by
    have h1 : x'.2 = -(scaleFibre c (P v)).2 := by
      simp only [hx', scaleFibre, ← smul_neg]
      rw [eq_neg_of_add_eq_zero_left h]
    have h2 := (norm_snd_le _).trans (hQr hv)
    rw [← norm_neg, ← h1, hx1] at h2
    linarith
  have hb {v : Vec} (hv : ‖v‖ ≤ r / C₁) :
      scaleFibre c (nearby N T.acs x v) = bend N x' (scaleFibre c (P v)) :=
    (hN.bend_scaleFibre hc hx (hne hv)).symm
  have hb1 {v : Vec} (hv : ‖v‖ ≤ r / C₁) :
      ‖bend N x' (scaleFibre c (P v)) - x'‖ ≤ 5 / 16 := by
    have h1 := hB2 _ (mem_closedBall_zero_iff.2 (hQr hv)) 0 (mem_closedBall_self hr.le)
    rw [bend_zero, sub_zero, ContinuousLinearMap.id_apply] at h1
    have h2 := norm_le_norm_sub_add (bend N x' (scaleFibre c (P v)) - x') (scaleFibre c (P v))
    have h3 := hQr hv
    have h4 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by simp
    rw [h4] at h1
    linarith
  have hb2 {v : Vec} (hv : ‖v‖ ≤ r / C₁) : 11 / 16 ≤ ‖(bend N x' (scaleFibre c (P v))).2‖ ∧
      ‖(bend N x' (scaleFibre c (P v))).2‖ ≤ 21 / 16 := by
    have h1 := abs_le.1 ((abs_norm_sub_norm_le _ _).trans ((norm_snd_le _).trans (hb1 hv)))
    rw [hx1] at h1
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun v hv => ⟨hne hv, fun h => ?_, ?_⟩, fun v v' hv hv' => ?_, fun y hy => ?_,
    fun hxL v hv => ?_⟩
  · have h1 := (hb2 hv).1
    rw [← hb hv] at h1
    simp only [scaleFibre, h, smul_zero, norm_zero] at h1
    linarith
  · have hd : fderiv ℝ (nearby N T.acs x) v = _ :=
      ((hN.hasFDerivAt_bend (hne hv)).comp v P.hasFDerivAt).fderiv
    rw [hd]
    refine isInvertible_of_forall_eq_zero fun u hu => ?_
    have h1 := (fderiv ℝ N (x' + scaleFibre c (P v)) - fderiv ℝ N x').le_of_opNorm_le
      (hB1 _ (hQr hv)) (scaleFibre c (P u))
    have h2 : x' + scaleFibre c (P v) = scaleFibre c (x + P v) :=
      ((fibreScaling c).map_add x (P v)).symm
    have h3 : P u + (fderiv ℝ N (x + P v) (P u) - fderiv ℝ N x (P u)) = 0 := hu
    have h4 : (fderiv ℝ N (x' + scaleFibre c (P v)) - fderiv ℝ N x') (scaleFibre c (P u)) =
        -scaleFibre c (P u) := by
      rw [h2, sub_apply, hN.fderiv_scaleFibre hc (hne hv), hN.fderiv_scaleFibre hc hx]
      exact ((fibreScaling c).map_sub _ _).symm.trans ((congrArg (fibreScaling c)
        (eq_neg_of_add_eq_zero_right h3)).trans ((fibreScaling c).map_neg _))
    rw [h4, norm_neg] at h1
    have h5 : ‖scaleFibre c (P u)‖ ≤ 0 := by linarith
    have h6 := (hQ u).2
    exact norm_le_zero_iff.1 (h6.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h5))
  · have h1 := hB2 _ (mem_closedBall_zero_iff.2 (hQr hv)) _ (mem_closedBall_zero_iff.2 (hQr hv'))
    have h2 : scaleFibre c (P v) - scaleFibre c (P v') = scaleFibre c (P (v - v')) := by
      simp only [← Compactness.fibreScaling_apply, ← map_sub]
    rw [h2, ContinuousLinearMap.id_apply] at h1
    rw [← Compactness.relDist_scaleFibre hc, hb hv, hb hv']
    obtain ⟨h3, h4⟩ := hb2 hv'
    obtain ⟨h5, h6⟩ := hQ (v - v')
    set a := bend N x' (scaleFibre c (P v))
    set b := bend N x' (scaleFibre c (P v'))
    have h7 : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by simp
    rw [h7] at h1
    have h8 := norm_le_norm_sub_add (a - b) (scaleFibre c (P (v - v')))
    have h9 := norm_le_norm_sub_add (scaleFibre c (P (v - v'))) (a - b)
    rw [norm_sub_rev] at h9
    have hb0 : 0 < ‖b.2‖ := by linarith
    have h10 := norm_fst_le (a - b)
    have h11 := norm_snd_le (a - b)
    have h12 : ‖a - b‖ ≤ ‖(a - b).1‖ + ‖(a - b).2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have h13 : 1 / 2 ≤ ‖b.2‖⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hb0]
      linarith
    have h14 : ‖b.2‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hb0 (by norm_num)]
      linarith
    have h15 : relDist a b = ‖(a - b).1‖ + ‖b.2‖⁻¹ * ‖(a - b).2‖ := rfl
    rw [h15]
    have h16 := norm_nonneg (a - b).1
    have h17 := norm_nonneg (a - b).2
    have h18 := norm_nonneg (v - v')
    have h19 := mul_le_mul_of_nonneg_right h13 h17
    have h20 := mul_le_mul_of_nonneg_right h14 h17
    constructor
    · calc ‖v - v'‖ ≤ 2 * C₁ * ‖scaleFibre c (P (v - v'))‖ := h6
        _ ≤ 2 * C₁ * (8 * (‖(a - b).1‖ + ‖b.2‖⁻¹ * ‖(a - b).2‖)) := by
          gcongr
          linarith
        _ = _ := by ring
    · have : 0 ≤ C₁ * ‖v - v'‖ := by positivity
      linarith
  · have h1 : closedBall (0 : Phase) (r / (2 * C₁ ^ 2)) ⊆ closedBall 0 r :=
      closedBall_subset_closedBall (div_le_self hr.le (by nlinarith))
    have h2 := hB2.surjOn_closedBall_of_nonlinearRightInverse
      (f'symm := ⟨id, 1, fun y => by simp, fun y => rfl⟩) (by positivity) h1
    have h3 : scaleFibre c y ∈ closedBall (bend N x' 0)
        ((((1 : ℝ≥0) : ℝ)⁻¹ - ((1 / 4 : ℝ≥0) : ℝ)) * (r / (2 * C₁ ^ 2))) := by
      rw [bend_zero, mem_closedBall_iff_norm, Prod.norm_def]
      rw [← Compactness.relDist_scaleFibre hc, relDist, hx1, inv_one, one_mul] at hy
      have h4 : (16 * C₁)⁻¹ * (r / C₁) ≤
          (((1 : ℝ≥0) : ℝ)⁻¹ - ((1 / 4 : ℝ≥0) : ℝ)) * (r / (2 * C₁ ^ 2)) := by
        have h5 : (16 * C₁)⁻¹ * (r / C₁) = 1 / 8 * (r / (2 * C₁ ^ 2)) := by
          field_simp
          norm_num
        rw [h5]
        gcongr
        norm_num
      exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))).trans (hy.trans h4)
    obtain ⟨w, hw, hwy⟩ := h2 h3
    obtain ⟨e, he⟩ := hinv
    have h4 : scaleFibre c (P (e.symm (scaleFibre c⁻¹ w))) = w := by
      rw [← he]
      simpa using Compactness.scaleFibre_inv_scaleFibre (inv_ne_zero hc.ne') w
    have h5 : ‖e.symm (scaleFibre c⁻¹ w)‖ ≤ r / C₁ := by
      refine (hQ _).2.trans ?_
      rw [h4]
      calc 2 * C₁ * ‖w‖ ≤ 2 * C₁ * (r / (2 * C₁ ^ 2)) := by
            gcongr
            exact mem_closedBall_zero_iff.1 hw
        _ = r / C₁ := by field_simp
    refine ⟨_, h5, ?_⟩
    rw [← Compactness.scaleFibre_inv_scaleFibre hc.ne' (nearby _ _ _ _), hb h5, h4, hwy,
      Compactness.scaleFibre_inv_scaleFibre hc.ne']
  · have h1 (y : Phase) : scaleFibre c y ∈ L ↔ y ∈ L := ⟨fun h => by
      have := hL.scale_mem _ h c⁻¹ (inv_pos.2 hc)
      rwa [Compactness.scaleFibre_inv_scaleFibre hc.ne'] at this, fun h => hL.scale_mem y h c hc⟩
    rw [← h1, hb hv, hB3 ((h1 x).2 hxL) _ (hQr hv), hN.fderiv_scaleFibre hc hx]
    change _ ↔ fderiv ℝ N x (P v) = 0
    exact ⟨fun h => by
      rw [← Compactness.scaleFibre_inv_scaleFibre hc.ne' (fderiv ℝ N x (P v)), h]
      exact (fibreScaling c⁻¹).map_zero, fun h => by
        rw [h]
        exact (fibreScaling c).map_zero⟩

end KnotContact
