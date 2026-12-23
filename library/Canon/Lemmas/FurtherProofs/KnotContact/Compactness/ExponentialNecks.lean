/-
Exponential convergence to a cylinder over a nondegenerate chord along necks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilySetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PositionRate
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmallRates

/-!
# Exponential convergence along necks

A bounded curve that is near translates of the cylinder over a nondegenerate chord on short pieces
of a neck is exponentially near to one translate, with all derivatives, away from the ends of the
neck: the lines through its points, their positions on the lines and the lengths of the covectors
are exponentially near to those of the cylinder.

## Main results

* `KnotContact.Compactness.IsNeckSetting.exists_iteratedFDerivWithin_endDifference_le`: the
  convergence, with an exponent that is known from the actions.
* `KnotContact.Compactness.IsFamily.exists_iteratedFDerivWithin_endDifference_le`: the convergence,
  uniformly for a family of targets of cylindrical structures.
* `KnotContact.Compactness.exists_iteratedFDerivWithin_endDifference_le`: the same for the targets
  of one cylindrical structure.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {i : Chord L × Bool} {T : ℕ → Target}
  {u : ℕ → ℂ → Phase} {x t t' : ℕ → ℝ} {θ : ℝ}

/-- The length of the covector in terms of the difference from a translate of the cylinder. -/
private theorem lengthError_eq (i : Chord L × Bool) (u : ℂ → Phase) (x : ℝ) {s : ℝ} (hs : 0 < s)
    {w : ℂ} (hw : (u (x + Complex.exp w)).2 ≠ 0) : lengthError i u x w = Real.log s +
      Real.log ‖(endDifference u x s (stripCylinder i) w + cylinderStart i).2‖ := by
  have hpos := mul_pos hs (Real.exp_pos ((chordCylinders L).action i / Real.pi * w.re))
  have h1 := congrArg Prod.snd (scaleFibre_eq_endDifference_add i u x hs w)
  have h2 : (endDifference u x s (stripCylinder i) w + cylinderStart i).2 =
      (s * Real.exp ((chordCylinders L).action i / Real.pi * w.re))⁻¹ • (u (x + Complex.exp w)).2 :=
    Eq.trans (by simp) h1.symm
  rw [h2, norm_smul, Real.norm_of_nonneg (inv_pos.2 hpos).le,
    Real.log_mul (inv_pos.2 hpos).ne' (norm_ne_zero_iff.2 hw), Real.log_inv,
    Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp, lengthError]
  ring

private theorem abs_norm_snd_sub_one_le (i : Chord L × Bool) (y : Phase) :
    |‖(y + cylinderStart i).2‖ - 1| ≤ ‖y‖ := by
  have h1 := abs_norm_sub_norm_le (y + cylinderStart i).2 (cylinderStart i).2
  rw [show ‖(cylinderStart i).2‖ = 1 from i.1.norm_start, Prod.snd_add, add_sub_cancel_right] at h1
  exact h1.trans (_root_.norm_snd_le y)

/-- The lengths of the covectors grow nearly as on the cylinder. -/
private theorem hasSmallRate_lengthError (hu : IsNeckSequence 𝒯 L R i T u x t t') (h : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hθ : 1 / 2 < θ) :
    HasSmallRate t t' θ (fun n => lengthError i (u n) (x n)) 1 0 := by
  intro ε hε
  filter_upwards [hu.eventually_exists_le h hL hθ 1 (lt_min (half_pos hε) (half_pos one_pos))]
    with n hn w hw hd
  obtain ⟨s, hs, hE⟩ := hn w hw hd
  have hd0 : 0 < neckDepth (t n) (t' n) w := (by linarith : 0 < θ).trans_le hd
  have hw' := uniqueDiffOn_endStrip w hw
  set E := endDifference (u n) (x n) s (stripCylinder i)
  have hcurve := hu.isBoundedCurve_strip h n
  have h0 : ‖E w‖ ≤ 1 / 2 := by
    have h1 := (hE 0 zero_le_one).trans (min_le_right _ _)
    rwa [norm_iteratedFDerivWithin_zero] at h1
  have h1 : ‖fderivWithin ℝ E endStrip w‖ ≤ ε / 2 := by
    rw [← norm_iteratedFDerivWithin_one _ hw']
    exact (hE 1 le_rfl).trans (min_le_left _ _)
  have hEd : DifferentiableWithinAt ℝ E endStrip w := by
    have h2 := (hu.contDiffOn_endDifference h n hs).differentiableOn (by simp) w ⟨hw, hd0⟩
    rwa [neck, differentiableWithinAt_inter ((isOpen_neckDepth _ _).mem_nhds hd0)] at h2
  set f : ℂ → Phase := fun z => E z + cylinderStart i
  have hf : 1 / 2 ≤ ‖(f w).2‖ := by linarith [(abs_le.1 (abs_norm_snd_sub_one_le i (E w))).1]
  have hfn : ‖(f w).2‖ ≠ 0 := (one_half_pos.trans_le hf).ne'
  have hld := ((((hasFDerivAt_norm_snd (norm_ne_zero_iff.1 hfn)).comp_hasFDerivWithinAt w
    (hEd.hasFDerivWithinAt.add_const _)).log hfn).const_add (Real.log s)).congr_of_eventuallyEq
      (f₁ := lengthError i (u n) (x n)) ?_
        (lengthError_eq i (u n) (x n) hs (hcurve.mapsTo ⟨hd0, hw⟩))
  · rw [neg_zero, zero_mul, Real.exp_zero, mul_one, norm_iteratedFDerivWithin_one _ hw',
      hld.fderivWithin hw']
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    have h2 : ‖(f w).2‖⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
    have h3 := (_root_.norm_snd_le _).trans ((fderivWithin ℝ E endStrip w).le_opNorm v)
    have h4 := (inv_mul_le_iff₀ (one_half_pos.trans_le hf)).2
      (abs_real_inner_le_norm (f w).2 (fderivWithin ℝ E endStrip w v).2)
    simp
    refine (mul_le_mul h2 (h4.trans h3) (by positivity) zero_le_two).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_neckDepth _ _).mem_nhds hd0)] with z hz hzd
    exact lengthError_eq i (u n) (x n) hs (hcurve.mapsTo ⟨hzd, hz⟩)

/-- The differences from two translates of the cylinder. -/
private theorem endDifference_eq (i : Chord L × Bool) (u : ℂ → Phase) (x : ℝ) {s s' : ℝ}
    (hs : 0 < s) (hs' : 0 < s') (w : ℂ) : endDifference u x s (stripCylinder i) w =
      (0, (s' / s - 1) • (cylinderStart i).2) + (ContinuousLinearMap.fst ℝ Space Space).prod
        ((s' / s) • ContinuousLinearMap.snd ℝ Space Space)
          (endDifference u x s' (stripCylinder i) w) := by
  have hpos := Real.exp_pos ((chordCylinders L).action i / Real.pi * w.re)
  have h1 := scaleFibre_eq_endDifference_add i u x hs w
  have h2 := scaleFibre_eq_endDifference_add i u x hs' w
  rw [eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm]
  refine Prod.ext ?_ ?_
  · simp [scaleFibre]
  · simp [scaleFibre]
    match_scalars
    · field_simp
    · ring

/-- The curves are near one translate with all derivatives if the lengths of the covectors are. -/
private theorem hasSmallRate_endDifference (hu : IsNeckSequence 𝒯 L R i T u x t t') (h : IsFamily 𝒯)
    (hL : IsLagrangianCone L) (hθ : 1 / 2 < θ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hl : HasSmallRate t t' θ (fun n w => lengthError i (u n) (x n) w - Real.log (s n)) 0 0)
    (k : ℕ) : HasSmallRate t t' θ
      (fun n => endDifference (u n) (x n) (s n) (stripCylinder i)) k 0 := by
  intro ε hε
  set δ := min (ε / 8) (1 / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 8 := min_le_right _ _
  filter_upwards [hu.eventually_exists_le h hL hθ k hδ, hl δ hδ] with n hn hl w hw hd
  obtain ⟨s', hs', hE⟩ := hn w hw hd
  have hd0 : 0 < neckDepth (t n) (t' n) w := (by linarith : 0 < θ).trans_le hd
  have hsn := hs n
  set c := s' / s n with hc
  have hc0 : 0 < c := div_pos hs' hsn
  set E := endDifference (u n) (x n) s' (stripCylinder i)
  -- the two translates are near
  have hc1 : |c - 1| ≤ 6 * δ := by
    have h1 := hl w hw hd
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one, norm_iteratedFDerivWithin_zero,
      lengthError_eq i (u n) (x n) hs' ((hu.isBoundedCurve_strip h n).mapsTo ⟨hd0, hw⟩)] at h1
    have h2 := hE 0 (Nat.zero_le k)
    rw [norm_iteratedFDerivWithin_zero] at h2
    have h3 := (abs_norm_snd_sub_one_le i (E w)).trans h2
    set y := ‖(E w + cylinderStart i).2‖
    have hy : 7 / 8 ≤ y := by linarith [(abs_le.1 h3).1]
    have h4 := (Real.abs_exp_sub_one_le (h1.trans (by linarith))).trans
      (mul_le_mul_of_nonneg_left h1 zero_le_two)
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hs', Real.exp_log (by linarith), Real.exp_log hsn,
      mul_div_right_comm, ← hc] at h4
    have h5 : |c - 1| * y ≤ 3 * δ := by
      have h6 := (abs_sub (c * y - 1) (y - 1)).trans (add_le_add h4 h3)
      rw [show c * y - 1 - (y - 1) = (c - 1) * y by ring, abs_mul,
        abs_of_pos (show 0 < y by linarith)] at h6
      linarith
    have h6 := mul_le_mul_of_nonneg_left hy (abs_nonneg (c - 1))
    linarith
  set M := (ContinuousLinearMap.fst ℝ Space Space).prod (c • ContinuousLinearMap.snd ℝ Space Space)
  have hM : ‖M‖ ≤ 2 := by
    refine M.opNorm_le_bound zero_le_two fun y => max_le ?_ ?_
    · exact (_root_.norm_fst_le y).trans (le_mul_of_one_le_left (norm_nonneg y) one_le_two)
    · rw [ContinuousLinearMap.prod_apply, smul_apply, norm_smul, Real.norm_of_nonneg hc0.le]
      refine mul_le_mul ?_ (_root_.norm_snd_le y) (norm_nonneg _) zero_le_two
      linarith [(abs_le.1 hc1).2]
  have hEw : ContDiffWithinAt ℝ k E endStrip w :=
    ((contDiffWithinAt_inter ((isOpen_neckDepth _ _).mem_nhds hd0)).1
      (hu.contDiffOn_endDifference h n hs' w ⟨hw, hd0⟩)).of_le (by exact_mod_cast le_top)
  have hsum : endDifference (u n) (x n) (s n) (stripCylinder i) =
      fun z => (0, (c - 1) • (cylinderStart i).2) + (M ∘ E) z :=
    funext (endDifference_eq i (u n) (x n) hsn hs')
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one, hsum, fun_iteratedFDerivWithin_add_apply
    contDiffWithinAt_const (M.contDiff.comp_contDiffWithinAt hEw) uniqueDiffOn_endStrip hw]
  have h1 := M.iteratedFDerivWithin_comp_left hEw uniqueDiffOn_endStrip hw le_rfl
  have h2 := (ContinuousLinearMap.norm_compContinuousMultilinearMap_le M _).trans
    (mul_le_mul hM (hE k le_rfl) (norm_nonneg _) zero_le_two)
  rw [← h1] at h2
  refine (norm_add_le _ _).trans ((add_le_add ?_ h2).trans (b := 6 * δ + 2 * δ) (by linarith))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [norm_iteratedFDerivWithin_zero]
    simpa [Prod.norm_def, norm_smul, show ‖(cylinderStart i).2‖ = 1 from i.1.norm_start] using hc1
  · rw [iteratedFDerivWithin_const_of_ne hk.ne', Pi.zero_apply, norm_zero]
    positivity

/-- The lines, the positions on them and the lengths of the covectors determine the difference from
a translate of the cylinder. -/
private theorem exists_norm_endDifference_le_errors (i : Chord L × Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℂ → Phase) (x s : ℝ), ∀ w ∈ endStrip, 0 < s →
      (u (x + Complex.exp w)).2 ≠ 0 → |lengthError i u x w - Real.log s| ≤ 1 →
        ‖endDifference u x s (stripCylinder i) w‖ ≤
          C * (‖orientedLine (u (x + Complex.exp w)) - orientedLine (cylinderStart i)‖ +
            |positionError i u x w| + |lengthError i u x w - Real.log s|) := by
  set κ := (chordCylinders L).action i / Real.pi with hκ
  set x₀ := cylinderStart i with hx₀
  have hx₀1 : ‖x₀.2‖ = 1 := i.1.norm_start
  set g := ⟪x₀.1, x₀.2⟫ with hg
  set y := orientedLine x₀
  have hy : y = (x₀.1 - g • x₀.2, x₀.2) := by simp [y, orientedLine, hx₀1, hg]
  refine ⟨2 + ‖y.1‖ + (|g| + |κ| * Real.pi), by positivity, fun u x s w hw hs hp hb => ?_⟩
  set X := u (x + Complex.exp w)
  set e := ‖X.2‖⁻¹ • X.2 with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa)]
  set b := lengthError i u x w - Real.log s
  set P := positionError i u x w with hP
  set ψ := orientedLine X - y with hψ
  have h1 : ψ.2 = e - x₀.2 := by simp [hψ, hy, orientedLine, he]
  have h2 : ⟪y.1, e⟫ = ⟪y.1, ψ.2⟫ := by
    have h3 := inner_orientedLine_fst (x := x₀) (norm_ne_zero_iff.1 (hx₀1.trans_ne one_ne_zero))
    rw [hx₀1, inv_one, one_smul] at h3
    rw [h1, inner_sub_right, h3, sub_zero]
  have hE := scaleFibre_eq_endDifference_add i u x hs w
  have h3 : (endDifference u x s (stripCylinder i) w).1 =
      ψ.1 + ((P + ⟪y.1, ψ.2⟫) • e + (g + κ * w.im) • ψ.2) := by
    have h4 : X.1 = (endDifference u x s (stripCylinder i) w).1 + (x₀.1 + (κ * w.im) • x₀.2) := by
      simpa [scaleFibre, smul_smul, mul_comm w.im] using congrArg Prod.fst hE
    have h5 : ψ.1 = X.1 - ⟪X.1, e⟫ • e - y.1 := rfl
    have h6 : ⟪X.1, e⟫ = P + (g + κ * w.im) + ⟪y.1, e⟫ := by
      simp only [hP, positionError, inner_sub_left]
      ring
    rw [eq_sub_of_add_eq h4.symm, ← h2, h1, h5, h6, hy]
    module
  have h4 : (endDifference u x s (stripCylinder i) w).2 = (Real.exp b - 1) • e + ψ.2 := by
    have h5 : (s * Real.exp (κ * w.re))⁻¹ • X.2 =
        (endDifference u x s (stripCylinder i) w).2 + x₀.2 := by
      simpa [scaleFibre] using congrArg Prod.snd hE
    have h6 : Real.exp b • e = (s * Real.exp (κ * w.re))⁻¹ • X.2 := by
      have hn := norm_pos_iff.2 hp
      rw [he, smul_smul]
      congr 1
      simp only [b, lengthError, ← hκ]
      rw [Real.exp_sub, Real.exp_sub, Real.exp_log hn, Real.exp_log hs]
      field_simp
    rw [eq_sub_of_add_eq h5.symm, ← h6, h1]
    module
  have h5 : |g + κ * w.im| ≤ |g| + |κ| * Real.pi := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg hw.1]
    exact mul_le_mul_of_nonneg_left hw.2 (abs_nonneg κ)
  have hψ1 := _root_.norm_fst_le ψ
  have hψ2 := _root_.norm_snd_le ψ
  have hK : 0 ≤ ‖y.1‖ + (|g| + |κ| * Real.pi) := by positivity
  have hKψ := mul_nonneg hK (norm_nonneg ψ)
  have hKP := mul_nonneg hK (abs_nonneg P)
  have hKb := mul_nonneg hK (abs_nonneg b)
  refine max_le ?_ ?_
  · rw [h3]
    have h6 := (abs_real_inner_le_norm y.1 ψ.2).trans
      (mul_le_mul_of_nonneg_left hψ2 (norm_nonneg _))
    have h7 := mul_le_mul h5 hψ2 (norm_nonneg _) (by positivity)
    have h8 : ‖(P + ⟪y.1, ψ.2⟫) • e + (g + κ * w.im) • ψ.2‖ ≤
        (|P| + ‖y.1‖ * ‖ψ‖) + (|g| + |κ| * Real.pi) * ‖ψ‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, he1, mul_one]
        exact (abs_add_le _ _).trans (add_le_add le_rfl h6)
      · rwa [norm_smul]
    refine (norm_add_le _ _).trans ((add_le_add hψ1 h8).trans ?_)
    linarith [norm_nonneg ψ, abs_nonneg P, abs_nonneg b]
  · rw [h4]
    have h6 : ‖(Real.exp b - 1) • e‖ ≤ 2 * |b| := by
      rw [norm_smul, he1, mul_one]
      exact Real.abs_exp_sub_one_le hb
    refine (norm_add_le _ _).trans ((add_le_add h6 hψ2).trans ?_)
    linarith [norm_nonneg ψ, abs_nonneg P]

/-- The convergence for sequences of curves. -/
private theorem IsNeckSetting.exists_hasSmallRate {r : ℝ} (hN : IsNeckSetting 𝒯 L R i r)
    (hu : IsNeckSequence 𝒯 L R i T u x t t') : ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ ∀ k,
      HasSmallRate t t' (3 / 4)
        (fun n => endDifference (u n) (x n) (s n) (stripCylinder i)) k (r / 96) := by
  have h := hN.isFamily
  have hL := hN.isLagrangianCone
  have hr := hN.pos
  obtain ⟨C, hC, hE⟩ := exists_norm_endDifference_le_errors i
  have hθ : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hθ' : (3 / 4 : ℝ) < 1 := by norm_num
  have hθ0 : (0 : ℝ) < 3 / 4 := by norm_num
  set s : ℕ → ℝ := fun n => Real.exp (lengthError i (u n) (x n) ((t n + t' n) / 2 : ℝ))
  have hs (n : ℕ) : 0 < s n := Real.exp_pos _
  have hl : HasSmallRate t t' (3 / 4)
      (fun n w => lengthError i (u n) (x n) w - Real.log (s n)) 0 (r / 12 / 2) := by
    simp only [s, Real.log_exp]
    exact ((hN.hasRate_lengthError hu hθ hθ').hasSmallRate
      (hasSmallRate_lengthError hu h hL hθ)).sub_middle hθ0 (by positivity) fun n =>
        hu.contDiffOn_lengthError h n
  have hsmall := hasSmallRate_endDifference hu h hL hθ hs (hl.mono hθ0 (by positivity))
  set δ := r / 12 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨s, hs, fun k => ?_⟩
  rw [show r / 96 = δ / 2 / 2 by rw [hδ]; ring]
  refine HasRate.hasSmallRate (HasRate.half hθ0 hθ' hu.length
    (.of_forall fun n => hu.contDiffOn_endDifference h n (hs n)) (fun k => (hsmall k).hasRate) hδ0
      ?_ k) (hsmall k)
  obtain ⟨C₁, h1⟩ := (hN.hasRate_orientedLine hu hθ hθ' 0).mono (s := δ) hθ0 (by linarith)
  obtain ⟨C₂, h2⟩ := (hN.hasRate_positionError hu hθ hθ' 0).mono (s := δ) hθ0 (by linarith)
  refine ⟨C * (C₁ + C₂ + 1), ?_⟩
  filter_upwards [h1, h2, hl 1 one_pos] with n h1 h2 h3 w hw hd
  have h4 := h1 w hw hd
  have h5 := h2 w hw hd
  have h6 := h3 w hw hd
  rw [norm_iteratedFDerivWithin_zero] at h4 h5 h6 ⊢
  have hd0 : 0 < neckDepth (t n) (t' n) w := hθ0.trans_le hd
  have h7 := h6.trans (mul_le_of_le_one_right zero_le_one (Real.exp_le_one_iff.2 (by
    linarith [mul_pos hδ0 hd0])))
  refine (hE (u n) (x n) (s n) w hw (hs n) ((hu.isBoundedCurve_strip h n).mapsTo ⟨hd0, hw⟩)
    h7).trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add h4 h5) h6) hC).trans_eq ?_)
  ring

/-- **Exponential convergence** with an exponent that is known from the actions. -/
theorem IsNeckSetting.exists_iteratedFDerivWithin_endDifference_le {r : ℝ}
    (hN : IsNeckSetting 𝒯 L R i r) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (x t t' : ℝ), t + 2 ≤ t' →
      IsBoundedCurve T L R upperHalf {z | Real.exp t < ‖z - x‖ ∧ ‖z - x‖ < Real.exp t'} u →
      (∀ τ, t < τ → τ + 1 < t' → IsNearTranslate ((chordCylinders L).map i) η u x (Real.exp τ)
        (Real.exp (τ + 1))) →
      ∃ s : ℝ, 0 < s ∧ ∀ j ≤ k, ∀ w ∈ endStrip, t + 1 ≤ w.re → w.re ≤ t' - 1 →
        ‖iteratedFDerivWithin ℝ j (endDifference u x s (stripCylinder i)) endStrip w‖ ≤
          ε * (Real.exp (-(r / 96) * (w.re - t)) + Real.exp (-(r / 96) * (t' - w.re))) := by
  by_contra! hcon
  choose T hT u x t t' ht hu hnear hbad using fun n : ℕ => hcon (1 / (n + 1)) (by positivity)
  have hseq : IsNeckSequence 𝒯 L R i T u x t t' := ⟨hT, ht, hu, fun η hη => ?_⟩
  · obtain ⟨s, hs, hsmall⟩ := hN.exists_hasSmallRate hseq
    obtain ⟨n, hn⟩ := ((Finset.eventually_all (Finset.range (k + 1))).2 fun j _ =>
      hsmall j ε hε).exists
    obtain ⟨j, hj, w, hw, hw1, hw2, hlt⟩ := hbad n (s n) (hs n)
    refine hlt.not_ge ((hn j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) w hw
      (le_min (by linarith) (by linarith))).trans (mul_le_mul_of_nonneg_left ?_ hε.le))
    rcases min_choice (w.re - t n) (t' n - w.re) with h1 | h1
    · rw [neckDepth, h1]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [neckDepth, h1]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hη]
      with n hn τ hτ hτ'
    obtain ⟨s, hs, hs'⟩ := hnear n τ hτ hτ'
    exact ⟨s, hs, fun z hz h1 h2 => (hs' z hz h1 h2).trans hn⟩

/-- Families of targets of cylindrical structures have such an exponent for each nondegenerate
chord. -/
theorem IsFamily.exists_isNeckSetting (h : IsFamily 𝒯)
    (hc : ∀ T ∈ 𝒯, ∃ J, IsCylindrical J ∧ T ∈ cylindricalTargets J) (hL : IsLagrangianCone L)
    (hi : i.1.IsNondegenerate) (R : ℝ) : ∃ r, IsNeckSetting 𝒯 L R i r := by
  obtain ⟨C, ε, hε, hi⟩ := hi.exists_isControlled hL
  obtain ⟨c, hc0, hcp⟩ := h.exists_isContactBound R
  obtain ⟨r, -, hr⟩ := Compactness.exists_isNeckSetting hi.nonneg hε hc0
  refine ⟨r, hr 𝒯 L R i h hL hi fun T hT => ?_⟩
  obtain ⟨J, hJ, hTJ⟩ := hc T hT
  exact ⟨J, hJ, hTJ, hcp T hT J hJ hTJ.1⟩

/-- **Exponential convergence**, uniformly for a family of targets of cylindrical structures. -/
theorem IsFamily.exists_iteratedFDerivWithin_endDifference_le (h : IsFamily 𝒯)
    (hc : ∀ T ∈ 𝒯, ∃ J, IsCylindrical J ∧ T ∈ cylindricalTargets J) (hL : IsLagrangianCone L)
    (hi : i.1.IsNondegenerate) (R : ℝ) :
    ∃ δ > 0, ∀ (k : ℕ), ∀ ε > 0, ∃ η > 0, ∀ T ∈ 𝒯, ∀ (u : ℂ → Phase) (x t t' : ℝ), t + 2 ≤ t' →
      IsBoundedCurve T L R upperHalf {z | Real.exp t < ‖z - x‖ ∧ ‖z - x‖ < Real.exp t'} u →
      (∀ τ, t < τ → τ + 1 < t' → IsNearTranslate ((chordCylinders L).map i) η u x (Real.exp τ)
        (Real.exp (τ + 1))) →
      ∃ s : ℝ, 0 < s ∧ ∀ j ≤ k, ∀ w ∈ endStrip, t + 1 ≤ w.re → w.re ≤ t' - 1 →
        ‖iteratedFDerivWithin ℝ j (endDifference u x s (stripCylinder i)) endStrip w‖ ≤
          ε * (Real.exp (-δ * (w.re - t)) + Real.exp (-δ * (t' - w.re))) := by
  obtain ⟨r, hN⟩ := h.exists_isNeckSetting hc hL hi R
  exact ⟨r / 96, div_pos hN.pos (by norm_num), fun k ε hε =>
    hN.exists_iteratedFDerivWithin_endDifference_le k hε⟩

/-- **Exponential convergence.**  A bounded curve that is near translates of the cylinder over a
nondegenerate chord on short pieces of a neck tends to one translate exponentially, with all
derivatives, from both ends of the neck. -/
theorem exists_iteratedFDerivWithin_endDifference_le {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) (hL : IsLagrangianCone L) (hi : i.1.IsNondegenerate) (R : ℝ) :
    ∃ δ > 0, ∀ (k : ℕ), ∀ ε > 0, ∃ η > 0, ∀ T ∈ cylindricalTargets J, ∀ (u : ℂ → Phase)
      (x t t' : ℝ), t + 2 ≤ t' →
      IsBoundedCurve T L R upperHalf {z | Real.exp t < ‖z - x‖ ∧ ‖z - x‖ < Real.exp t'} u →
      (∀ τ, t < τ → τ + 1 < t' → IsNearTranslate ((chordCylinders L).map i) η u x (Real.exp τ)
        (Real.exp (τ + 1))) →
      ∃ s : ℝ, 0 < s ∧ ∀ j ≤ k, ∀ w ∈ endStrip, t + 1 ≤ w.re → w.re ≤ t' - 1 →
        ‖iteratedFDerivWithin ℝ j (endDifference u x s (stripCylinder i)) endStrip w‖ ≤
          ε * (Real.exp (-δ * (w.re - t)) + Real.exp (-δ * (t' - w.re))) :=
  (isFamily_cylindricalTargets hJ).exists_iteratedFDerivWithin_endDifference_le
    (fun _ hT => ⟨J, hJ, hT⟩) hL hi R

end KnotContact.Compactness
