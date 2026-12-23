/-
The levels of the discs for a structure lifted from the space of lines.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.HalfPlane
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Confined

/-!
# The levels of discs

A disc with a structure lifted from the space of lines can be far away along its lines only inside.
On a circle of the unit disc near its boundary the disc is near the knot, so the mean of the levels
there and the area of the lines bound the level at the centre; and any point can be the centre.

## Main results

* `KnotContact.IsDisc.exists_isCompact_far`: the far part of a disc is compact.
* `KnotContact.exists_abs_level_le_of_integral_le`: a bound for the levels of all discs.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness

theorem abs_level_le (x : Phase) : |level x| ≤ ‖x.1‖ := by
  have h1 : ‖direction x‖ ≤ 1 := by
    rw [direction, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h1)

theorem SpaceKnot.exists_norm_le (K : SpaceKnot) : ∃ R, ∀ s, ‖K 0 s‖ ≤ R :=
  let ⟨R, hR⟩ := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isBounded.exists_norm_le
  ⟨R, fun s => hR _ ⟨s, rfl⟩⟩

/-- The points of a disc far from its boundary and its ends are in a compact part of the open half
plane. -/
theorem IsDisc.exists_isCompact_far {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {n : ℕ}
    {x : Fin n → ℝ} {u top : ℂ → Phase} {ends : Fin n → ℂ → Phase} {ρ ρ' : ℝ}
    (D : IsDisc L J x u top ends) (hL : ∀ y ∈ L, ‖y.1‖ ≤ ρ)
    (htop : ∀ w ∈ endStrip, ‖(top w).1‖ ≤ ρ) (hends : ∀ i, ∀ w ∈ endStrip, ‖(ends i w).1‖ ≤ ρ)
    (h : ρ < ρ') : ∃ A : Set ℂ, IsCompact A ∧ (∀ z ∈ A, 0 < z.im) ∧
      ∀ z ∈ puncturedHalf x, ρ' ≤ ‖(u z).1‖ → z ∈ A := by
  obtain ⟨R, hR⟩ := D.asymptotic_top.exists_norm_fst_lt htop h
  choose r hr using fun i => (D.asymptotic i).exists_norm_fst_lt (hends i) h
  set A : Set ℂ := {z | 0 ≤ z.im} ∩ closedBall 0 (Real.exp R) ∩
    ⋂ i, {z | Real.exp (-r i) ≤ ‖z - x i‖} with hA
  have hAc : IsCompact A := by
    refine ((isCompact_closedBall _ _).inter_left (isClosed_le continuous_const
      Complex.continuous_im)).inter_right (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    fun_prop
  have hAx : A ⊆ puncturedHalf x := fun z hz => ⟨hz.1.1, fun i e => by
    have := mem_iInter.1 hz.2 i
    rw [e] at this
    simp [Real.exp_pos _ |>.not_ge] at this⟩
  have hu : ContinuousOn (fun z => ‖(u z).1‖) A :=
    (continuous_fst.norm).comp_continuousOn (D.contDiffOn.continuousOn.mono hAx)
  refine ⟨A ∩ (fun z => ‖(u z).1‖) ⁻¹' Ici ρ', ?_, fun z hz => ?_, fun z hz hzρ => ⟨?_, hzρ⟩⟩
  · exact hAc.of_isClosed_subset (hu.preimage_isClosed_of_isClosed hAc.isClosed isClosed_Ici)
      inter_subset_left
  · refine lt_of_le_of_ne hz.1.1.1 fun e => ?_
    have e1 : z = (z.re : ℂ) := Complex.ext rfl e.symm
    have h2 := hL _ (D.boundary z.re fun i hi => (hAx hz.1).2 i (by rw [e1, hi]))
    rw [← e1] at h2
    exact (h2.trans_lt h).not_ge hz.2
  · by_contra hzA
    by_cases h1 : ‖z‖ ≤ Real.exp R
    · obtain ⟨i, hi⟩ : ∃ i, ‖z - x i‖ < Real.exp (-r i) := by
        by_contra! h2
        exact hzA ⟨⟨hz.1, mem_closedBall_zero_iff.2 h1⟩, mem_iInter.2 h2⟩
      have h2 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (sub_ne_zero.2 (hz.2 i)))).2 hi
      exact (hr i z hz.1 (hz.2 i) (by linarith)).not_ge hzρ
    · have h2 : z ≠ (0 : ℝ) := fun e => h1 (by simp [e, Real.exp_nonneg])
      refine (hR z hz.1 h2 ?_).not_ge hzρ
      rw [one_mul, Complex.ofReal_zero, sub_zero, Real.le_log_iff_exp_le (by simpa using h2)]
      exact (not_le.1 h1).le

/-- A disc as a holomorphic map of the unit disc. -/
theorem IsDisc.isHolomorphicOn_toHalf {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {n : ℕ}
    {x : Fin n → ℝ} {u top : ℂ → Phase} {ends : Fin n → ℂ → Phase} (D : IsDisc L J x u top ends)
    (hJ : IsCylindrical J) {w₀ : ℂ} (h₀ : 0 < w₀.im) :
    HolomorphicCurve.IsHolomorphicOn J (fun w => u (toHalf w₀ w)) (ball 0 1) := by
  have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have h2 : IsCurve J L univ {z : ℂ | 0 < z.im} u := (isCurve_upperHalf_iff fun z hz => hz).1
    (D.isCurve.mono h1 fun z hz i e => (show 0 < z.im from hz).ne' (by simp [e]))
  have h3 := h2.comp hJ.apply_apply uniqueDiffOn_univ isOpen_ball (differentiableOn_toHalf w₀)
    (fun w hw => ⟨toHalf_im_pos h₀ (mem_ball_zero_iff.1 hw.1), mem_univ _⟩)
    (by simp)
  refine ⟨h3.contDiffOn.mono fun w hw => ⟨hw, mem_univ _⟩, fun w hw => ?_⟩
  have h4 := h3.holomorphic w ⟨hw, mem_univ _⟩
  rwa [fderivWithin_univ] at h4

/-- **The levels of discs are bounded** by the area of their lines, if the structure is one of a
family of lifted structures at each level and changes slowly with it. -/
theorem exists_abs_level_le_of_integral_le {K : SpaceKnot} {E : ℝ}
    (hE : ∀ (J : Phase → Phase →L[ℝ] Phase) (D : ConeDisc K J) (w₀ : ℂ) (R : ℝ),
      0 < w₀.im → R < 1 →
        ∫ w in ball (0 : ℂ) R, lineDensity (fun w => orientedLine (D.toFun (toHalf w₀ w))) w ≤ E)
    {F : ℝ → Phase → Phase →L[ℝ] Phase} (hF : ∀ k, IsCylindrical (F k))
    (hl : ∀ (k τ : ℝ) (x : Phase), ‖x.2‖ = 1 → ∀ v ∈ contactSpace x,
      F k (reebFlow τ x) (reebFlow τ v) = reebFlow τ (F k x v))
    (hFs : ContDiffOn ℝ ∞ (fun q : ℝ × Phase => F q.1 q.2) (univ ×ˢ punctured)) {κ : ℝ → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (X : ℝ) :
    ∃ B, ∀ Z ≥ 1, ∀ (J : Phase → Phase →L[ℝ] Phase) (D : ConeDisc K J),
      (∀ z ∈ puncturedHalf D.puncture, ‖foot (D.toFun z)‖ ≤ X ∧ |level (D.toFun z)| ≤ 3 * Z ∧
        J (D.toFun z) = F (κ (level (D.toFun z) / Z)) (D.toFun z)) →
      ∀ z ∈ puncturedHalf D.puncture, |level (D.toFun z)| ≤ B := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ∀ y ∈ conormalCone K, ‖y.1‖ ≤ ρ :=
    K.exists_norm_le.imp fun ρ hρ y ⟨_, s, hs, _⟩ => hs ▸ hρ s
  obtain ⟨c, hc0, hc⟩ := exists_le_liouvillePairing hF hFs
    ((isCompact_Icc (a := (-3 : ℝ)) (b := 3)).image hκ.continuous) X
  have hΘ := contDiffOn_lineStructure hFs hκ
  have hop : IsOpen ((univ : Set ℝ) ×ˢ punctured) := isOpen_univ.prod isOpen_punctured
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Icc (-3 : ℝ) 3, ∀ l : Phase, ‖l.1‖ ≤ X → ‖l.2‖ = 1 →
      ‖fderiv ℝ (lineStructure F κ) (t, l)‖ ≤ M := by
    have h1 : IsCompact (Icc (-3 : ℝ) 3 ×ˢ {l : Phase | ‖l.1‖ ≤ X ∧ ‖l.2‖ = 1}) := by
      refine isCompact_Icc.prod (isCompact_of_isClosed_isBounded ?_ ?_)
      · exact (isClosed_le continuous_fst.norm continuous_const).inter
          (isClosed_eq continuous_snd.norm continuous_const)
      · refine (isBounded_closedBall (x := (0 : Phase)) (r := max X 1)).subset fun l hl => ?_
        rw [mem_closedBall_zero_iff, Prod.norm_def]
        exact max_le_max hl.1 hl.2.le
    obtain ⟨M, hM⟩ := h1.exists_bound_of_continuousOn ((hΘ.continuousOn_fderiv_of_isOpen hop
      (by simp)).mono fun q hq => ⟨mem_univ _, norm_ne_zero_iff.1 (by simp [hq.2.2])⟩)
    exact ⟨M, fun t ht l hl hl1 => hM (t, l) ⟨ht, hl, hl1⟩⟩
  set C := (4 + 4 * X * M + 8 * (X * M) ^ 2) / c ^ 2 with hC
  refine ⟨max ρ (ρ + 1 + (ρ + 1) ^ 2 / 8 + C * E), fun Z hZ J D hD z hz => ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ z.im from hz.1) with h | h
  · have h1 : z = (z.re : ℂ) := Complex.ext rfl h.symm
    have h2 := D.boundary z.re fun i hi => hz.2 i (by rw [h1, hi])
    rw [← h1] at h2
    exact ((abs_level_le _).trans (hρ _ h2)).trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have hend (c : ReebChord K) (w : ℂ) (hw : w ∈ endStrip) : ‖(chordCylinder c w).1‖ ≤ ρ :=
    norm_stripCylinder_le hρ (Chord.ofReebChord c, false) hw
  obtain ⟨A, hA, hA0, hAρ⟩ := D.isDisc.exists_isCompact_far hρ (hend _) (fun i => hend _)
    (lt_add_one ρ)
  obtain ⟨R, ⟨hR0, hR1⟩, hR⟩ := exists_toHalf_notMem h hA hA0
  set u : ℂ → Phase := fun w => D.toFun (toHalf z w) with hu
  have hmem (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : toHalf z w ∈ puncturedHalf D.puncture := by
    have h1 := toHalf_im_pos h (mem_ball_zero_iff.1 hw)
    exact ⟨h1.le, fun i e => h1.ne' (by simp [e])⟩
  have hu0 : MapsTo u (ball 0 1) punctured := fun w hw => D.fibre_ne_zero _ (hmem w hw)
  have hRs : closedBall (0 : ℂ) R ⊆ ball 0 1 := closedBall_subset_ball hR1
  have hhol := D.isDisc.isHolomorphicOn_toHalf D.cylindrical h
  have hm := isLineMap hF hl D.cylindrical isOpen_ball hhol hu0 fun w hw => (hD _ (hmem w hw)).2.2
  have h3 (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : level (u w) / Z ∈ Icc (-3 : ℝ) 3 := by
    refine abs_le.1 ?_
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hZ)]
    exact div_le_of_le_mul₀ (by linarith) (by simp) (hD _ (hmem w hw)).2.1
  have hball : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have key (σ : ℝ) (hσ : |σ| = 1) : σ * level (D.toFun z) ≤
      ρ + 1 + (ρ + 1) ^ 2 / 8 + C * E := by
    have h1 := hm.steep_le isOpen_ball hR0 hc0 hRs (fun w hw v => ?_)
      (fun w hw => (hΘ.contDiffAt (hop.mem_nhds ⟨mem_univ _, ?_⟩)).differentiableAt (by simp))
      (fun w hw => hM _ (h3 w (hball hw)) _ (hD _ (hmem w (hball hw))).1
        (norm_orientedLine_snd (hu0 (hball hw))))
      (fun w hw => (hD _ (hmem w (hball hw))).1) (fun w hw => (hD _ (hmem w (hball hw))).2.1) hZ hσ
    · have h4 : Real.circleAverage (fun w => steep σ Z (level (u w))) 0 R ≤
          ρ + 1 + (ρ + 1) ^ 2 / 8 := by
        refine Real.circleAverage_mono_on_of_le_circle (ContinuousOn.circleIntegrable hR0.le ?_)
          fun w hw => ?_
        · have h5 := hm.contDiffOn_level.continuousOn.mono (sphere_subset_closedBall.trans hRs)
          exact (continuousOn_const.mul h5).add ((h5.pow 2).div_const _)
        · rw [abs_of_pos hR0] at hw
          have h5 : ‖(u w).1‖ < ρ + 1 := by
            by_contra! h5
            exact hR w (mem_sphere_zero_iff_norm.1 hw)
              (hAρ _ (hmem w (hRs (sphere_subset_closedBall hw))) h5)
          have h6 := (abs_level_le (u w)).trans h5.le
          have h7 : σ * level (u w) ≤ ρ + 1 :=
            (le_abs_self _).trans (by rwa [abs_mul, hσ, one_mul])
          have h8 : level (u w) ^ 2 / (8 * Z) ≤ (ρ + 1) ^ 2 / 8 :=
            div_le_div₀ (sq_nonneg _) (sq_le_sq' (abs_le.1 h6).1 (abs_le.1 h6).2) (by norm_num)
              (by linarith)
          exact add_le_add h7 h8
      have h5 := mul_le_mul_of_nonneg_left (hE J D z R h hR1) (show 0 ≤ C by
        rw [hC]
        refine div_nonneg ?_ (by positivity)
        nlinarith [sq_nonneg (4 * (X * M) + 1)])
      have h6 : steep σ Z (level (u 0)) =
          σ * level (D.toFun z) + level (D.toFun z) ^ 2 / (8 * Z) := by
        simp only [hu, toHalf_zero, steep]
      have h7 : 0 ≤ level (D.toFun z) ^ 2 / (8 * Z) := by positivity
      linarith
    · have hk := (hD _ (hmem w (hRs hw))).2.2
      refine le_lineDensity (hF _) (hl _) ((hhol.1.contDiffAt (isOpen_ball.mem_nhds
        (hRs hw))).differentiableAt (by simp)) (hu0 (hRs hw)) (fun v => ?_)
        (hc _ (mem_image_of_mem κ (h3 w (hRs hw))) _ (hD _ (hmem w (hRs hw))).1
          (norm_orientedLine_snd (hu0 (hRs hw)))) v
      rw [← hk]
      exact hhol.fderiv_mul_I (hRs hw) (D.cylindrical.apply_apply _ (hu0 (hRs hw))) v
    · exact norm_ne_zero_iff.1 ((norm_orientedLine_snd (hu0 (hball hw))).trans_ne one_ne_zero)
  rcases abs_cases (level (D.toFun z)) with h1 | h1
  · rw [h1.1]
    simpa using key 1 (by simp)
  · rw [h1.1]
    simpa using key (-1) (by simp)

end KnotContact
