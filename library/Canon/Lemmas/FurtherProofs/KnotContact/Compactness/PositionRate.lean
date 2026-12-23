/-
The positions of the points of a curve near a cylinder on their lines.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LinePosition
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LineRate
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.StripMaximum

/-!
# Exponential decay of the positions and of the lengths of the covectors

On necks near the cylinder over a nondegenerate chord, compare the position of a point of a curve on
the line of the chord, and the logarithm of the length of the covector, with those of the cylinder.
The first difference is nearly harmonic and small on the edges, so it decays exponentially by the
maximum principle; the second one is nearly conjugate to it, so its derivative decays as well.

## Main definitions

* `KnotContact.Compactness.positionError`: the difference of the positions.
* `KnotContact.Compactness.lengthError`: the difference of the logarithms of the lengths.

## Main results

* `KnotContact.Compactness.IsNeckSetting.hasRate_positionError`: the decay of the positions.
* `KnotContact.Compactness.IsNeckSetting.hasRate_lengthError`: the growth of the covectors.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace Laplacian

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {i : Chord L × Bool}

/-- How much further than on the cylinder the points of a curve are on the line of the chord. -/
def positionError (i : Chord L × Bool) (u : ℂ → Phase) (x : ℝ) (w : ℂ) : ℝ :=
  ⟪(u (x + Complex.exp w)).1 - (orientedLine (cylinderStart i)).1,
    ‖(u (x + Complex.exp w)).2‖⁻¹ • (u (x + Complex.exp w)).2⟫ -
      (⟪(cylinderStart i).1, (cylinderStart i).2⟫ + (chordCylinders L).action i / Real.pi * w.im)

/-- How much longer than on the cylinder the covectors of a curve are, on the logarithmic scale. -/
def lengthError (i : Chord L × Bool) (u : ℂ → Phase) (x : ℝ) (w : ℂ) : ℝ :=
  Real.log ‖(u (x + Complex.exp w)).2‖ - (chordCylinders L).action i / Real.pi * w.re

theorem stripCylinder_mul_I (i : Chord L × Bool) (b : ℝ) : stripCylinder i (b * Complex.I) =
    reebFlow ((chordCylinders L).action i / Real.pi * b) (cylinderStart i) := by
  rw [stripCylinder_apply]
  refine Prod.ext ?_ ?_
  · simp [flowCylinder, reebFlow, div_mul_comm _ Real.pi b]
  · simp [flowCylinder, reebFlow]

theorem stripCylinder_mem_cone (i : Chord L × Bool) {b : ℝ} (hb : b = 0 ∨ b = Real.pi) :
    stripCylinder i (b * Complex.I) ∈ L := by
  have h0 : flowCylinder i.1.start i.1.length 0 ∈ L := by simpa [flowCylinder] using i.1.start_mem
  have h1 : flowCylinder i.1.start i.1.length (Real.pi * Complex.I) ∈ L := by
    simpa [flowCylinder, Real.pi_ne_zero, reebFlow] using i.1.finish_mem
  obtain ⟨c, _ | _⟩ := i <;> rcases hb with rfl | rfl <;> simpa [stripCylinder]

/-- On the edges the position is stationary: it only sees the square of the distance of the
lines. -/
private theorem exists_abs_position_sub_le (hL : IsLagrangianCone L) (i : Chord L × Bool) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ b, b = 0 ∨ b = Real.pi → ∀ x ∈ L, ∀ s > 0,
      relDist x (scaleFibre s (stripCylinder i (b * Complex.I))) ≤ ε →
        |⟪x.1 - (orientedLine (cylinderStart i)).1, ‖x.2‖⁻¹ • x.2⟫ -
          (⟪(cylinderStart i).1, (cylinderStart i).2⟫ +
            (chordCylinders L).action i / Real.pi * b)| ≤
              C * ‖orientedLine x - orientedLine (cylinderStart i)‖ ^ 2 := by
  set κ := (chordCylinders L).action i / Real.pi
  set x₀ := cylinderStart i
  have hx₀ : ‖x₀.2‖ = 1 := i.1.norm_start
  have key (b : ℝ) (hb : b = 0 ∨ b = Real.pi) : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ x ∈ L, ∀ s > 0,
      relDist x (scaleFibre s (stripCylinder i (b * Complex.I))) ≤ ε →
        |⟪x.1 - (orientedLine x₀).1, ‖x.2‖⁻¹ • x.2⟫ - (⟪x₀.1, x₀.2⟫ + κ * b)| ≤
          C * ‖orientedLine x - orientedLine x₀‖ ^ 2 := by
    obtain ⟨C, hC, hev⟩ := hL.eventually_abs_inner_sub_le (stripCylinder_mem_cone i hb)
    rw [stripCylinder_mul_I] at hev ⊢
    obtain ⟨ε, hε, H⟩ := exists_forall_of_relDist_le (x := reebFlow (κ * b) x₀)
      (norm_ne_zero_iff.1 (hx₀.trans_ne one_ne_zero)) hev
    refine ⟨C, ε, hC, hε, fun x hx s hs hd => ?_⟩
    rw [← relDist_scaleFibre (inv_pos.2 hs), scaleFibre_inv_scaleFibre hs.ne'] at hd
    have h1 := H _ hd (hL.scale_mem _ hx _ (inv_pos.2 hs))
    rw [orientedLine_scaleFibre (inv_pos.2 hs), direction_scaleFibre (inv_pos.2 hs),
      orientedLine_reebFlow hx₀] at h1
    have h2 : ⟪(reebFlow (κ * b) x₀).1, ‖(reebFlow (κ * b) x₀).2‖⁻¹ • (reebFlow (κ * b) x₀).2⟫ =
        ⟪x₀.1, x₀.2⟫ + κ * b := by
      simp [reebFlow, hx₀, inner_add_left, real_inner_smul_left]
    rwa [h2] at h1
  obtain ⟨C, ε, hC, hε, H⟩ := key 0 (.inl rfl)
  obtain ⟨C', ε', hC', hε', H'⟩ := key Real.pi (.inr rfl)
  refine ⟨max C C', min ε ε', hC.trans (le_max_left _ _), lt_min hε hε', ?_⟩
  rintro b (rfl | rfl) x hx s hs hd
  · exact (H x hx s hs (hd.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · exact (H' x hx s hs (hd.trans (min_le_right _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- Derivatives stay bounded when an affine function of the height in the strip is subtracted. -/
private theorem HasRate.sub_affine {t t' : ℕ → ℝ} {θ : ℝ} {f : ℕ → ℂ → ℝ} (hθ : 0 < θ)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) (neck (t n) (t' n))) {k : ℕ} (h : HasRate t t' θ f k 0)
    (c a : ℝ) : HasRate t t' θ (fun n w => f n w - (c + a * w.im)) k 0 := by
  obtain ⟨C, hC⟩ := h
  set A : ℂ →L[ℝ] ℝ := a • Complex.imCLM
  refine ⟨C + (|c| + |a| * Real.pi + ‖A‖ ^ k), hC.mono fun n hn w hw hd => ?_⟩
  have h1 := hn w hw hd
  have h2 : w ∈ neck (t n) (t' n) := ⟨hw, hθ.trans_le hd⟩
  have hs : UniqueDiffOn ℝ (neck (t n) (t' n)) :=
    uniqueDiffOn_endStrip.inter (isOpen_neckDepth (t n) (t' n))
  have hA : ContDiff ℝ ∞ fun w => c + A w := contDiff_const.add A.contDiff
  have h3 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F) :
      iteratedFDerivWithin ℝ k g endStrip w = iteratedFDerivWithin ℝ k g (neck (t n) (t' n)) w :=
    (iteratedFDerivWithin_inter_open (isOpen_neckDepth _ _) h2.2).symm
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one, h3] at h1 ⊢
  have h4 : ‖iteratedFDerivWithin ℝ k (fun w => c + A w) (neck (t n) (t' n)) w‖ ≤
      |c| + |a| * Real.pi + ‖A‖ ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [norm_iteratedFDerivWithin_zero]
      refine (norm_add_le _ _).trans (le_add_of_le_of_nonneg (add_le_add le_rfl ?_) (by positivity))
      simp only [A, smul_apply, Complex.imCLM_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg hw.1]
      exact mul_le_mul_of_nonneg_left hw.2 (abs_nonneg a)
    · exact (FloerAnalysis.norm_iteratedFDerivWithin_affine_le_pow A c hs le_rfl hk h2).trans
        (le_add_of_nonneg_left (by positivity))
  refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add h1 h4))
  rw [← fun_iteratedFDerivWithin_sub_apply ((hf n w h2).of_le (by exact_mod_cast le_top))
    (hA.contDiffWithinAt.of_le (by exact_mod_cast le_top)) hs h2]
  rfl

variable {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x t t' : ℕ → ℝ} {r θ : ℝ}

theorem contDiffOn_inner_line (y : Phase) :
    ContDiffOn ℝ ∞ (fun x : Phase => ⟪x.1 - y.1, ‖x.2‖⁻¹ • x.2⟫) punctured := fun _ hx =>
  ((contDiffAt_fst.sub contDiffAt_const).inner ℝ (((contDiffAt_snd.norm ℝ hx).inv
    (norm_ne_zero_iff.2 hx)).smul contDiffAt_snd)).contDiffWithinAt

theorem IsNeckSequence.contDiffOn_positionError (hu : IsNeckSequence 𝒯 L R i T u x t t')
    (h : IsFamily 𝒯) (n : ℕ) :
    ContDiffOn ℝ ∞ (positionError i (u n) (x n)) (neck (t n) (t' n)) :=
  (hu.contDiffOn_comp h (contDiffOn_inner_line _) n).sub
    (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)).contDiffOn

private theorem IsNeckSetting.hasRate_positionError_zero (hN : IsNeckSetting 𝒯 L R i r)
    (hu : IsNeckSequence 𝒯 L R i T u x t t') (hθ : 1 / 2 < θ) (hθ' : θ < 1) :
    HasRate t t' θ (fun n => positionError i (u n) (x n)) 0 (r / 6) := by
  have h := hN.isFamily
  have hL := hN.isLagrangianCone
  obtain ⟨c, -, hc⟩ := hN.exists_isContactBound
  obtain ⟨C, ε, hC, hε, hedge⟩ := exists_abs_position_sub_le hL i
  set δ := r / 6 with hδ
  have hδ0 : 0 < δ := div_pos hN.pos (by norm_num)
  have hθ0 : 0 < θ := by linarith
  set y := orientedLine (cylinderStart i)
  set c := ⟪(cylinderStart i).1, (cylinderStart i).2⟫
  set κ := (chordCylinders L).action i / Real.pi
  obtain ⟨C₀, h0⟩ := hN.hasRate_orientedLine hu hθ hθ' 0
  obtain ⟨C₁, h1⟩ := hN.hasRate_orientedLine hu hθ hθ' 1
  obtain ⟨C₂, h2⟩ := hN.hasRate_orientedLine hu hθ hθ' 2
  obtain ⟨B, hB⟩ := hu.hasRate_comp h hL hθ (contDiffOn_inner_line y) (fun c hc _ => by
    rw [direction_scaleFibre hc]; rfl) 0
  set A := 2 * (C₁ ^ 2 + |C₀| * |C₂|) + C * C₀ ^ 2 + (|B| + (|c| + |κ| * Real.pi))
  refine ⟨10 * A * Real.exp (δ * θ), ?_⟩
  filter_upwards [h0, h1, h2, hB, hu.eventually_slice_near hθ hε] with n h0 h1 h2 hB hnear w hw hd
  obtain ⟨J, hJ, hTJ, -⟩ := hc _ (hu.mem n)
  have hU := hu.isBoundedCurve_strip h n
  set U : ℂ → Phase := fun w => u n (x n + Complex.exp w) with hUdef
  have hπ := Real.pi_pos
  set a := t n + θ with ha
  set b := t' n - θ with hb
  have hab : a < b := by linarith [hu.length n]
  set S : ℂ → ℝ := fun z => Real.exp (-δ * (z.re - a)) + Real.exp (-δ * (b - z.re)) with hSdef
  have hmem {z : ℂ} (hz : z ∈ Icc a b ×ℂ Icc 0 Real.pi) :
      z ∈ endStrip ∧ θ ≤ neckDepth (t n) (t' n) z :=
    ⟨hz.2, le_min (by linarith [hz.1.1]) (by linarith [hz.1.2])⟩
  have hS {s : ℝ} (hs : δ ≤ s) {z : ℂ} (hz : θ ≤ neckDepth (t n) (t' n) z) :
      Real.exp (-s * neckDepth (t n) (t' n) z) ≤ S z := by
    refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hs)
      (hθ0.le.trans hz))).trans ?_
    rcases min_choice (z.re - t n) (t' n - z.re) with h3 | h3
    · refine (Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      rw [neckDepth, h3]
      nlinarith
    · refine (Real.exp_le_exp.2 ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      rw [neckDepth, h3]
      nlinarith
  have hψ0 {z : ℂ} (hz : z ∈ Icc a b ×ℂ Icc 0 Real.pi) : ‖orientedLine (U z) - y‖ ≤
      |C₀| * Real.exp (-δ * neckDepth (t n) (t' n) z) := by
    have h3 := h0 z (hmem hz).1 (hmem hz).2
    rw [norm_iteratedFDerivWithin_zero] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have hG := hu.contDiffOn_positionError h n
  have hA : 0 ≤ A := by positivity
  have key := abs_le_of_abs_laplacian_le (G := positionError i (u n) (x n)) (A := A) hab
    (δ := δ) (by rw [abs_of_pos hδ0]; linarith [hN.le_one])
    (hG.continuousOn.mono fun z hz => ⟨(hmem hz).1, hθ0.trans_le (hmem hz).2⟩)
    ((hG.of_le (WithTop.coe_le_coe.2 le_top)).mono fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_) w ⟨⟨?_, ?_⟩, hw⟩
  · rw [norm_iteratedFDerivWithin_zero]
    refine key.trans ?_
    have h3 : S w ≤ 2 * (Real.exp (δ * θ) * Real.exp (-δ * neckDepth (t n) (t' n) w)) := by
      have h4 := mul_le_mul_of_nonneg_left (min_le_left (w.re - t n) (t' n - w.re)) hδ0.le
      have h5 := mul_le_mul_of_nonneg_left (min_le_right (w.re - t n) (t' n - w.re)) hδ0.le
      rw [two_mul, ← Real.exp_add, neckDepth]
      exact add_le_add (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith))
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    ring
  · have h3 := hmem ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    exact ⟨h3.1, hθ0.trans_le h3.2⟩
  · have hz' : z ∈ Icc a b ×ℂ Icc 0 Real.pi :=
      ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have h3 := hmem hz'
    have h4 : endStrip ∈ 𝓝 z := mem_of_superset
      ((isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz.2) fun _ hw => Ioo_subset_Icc_self hw
    have h5 := hJ.abs_laplacian_inner_line_le hTJ hU.toIsCurve uniqueDiffOn_endStrip
      (hθ0.trans_le h3.2) h4 y
    have h6 : Δ (fun w : ℂ => c + κ * w.im) z = 0 := by
      have h7 : fderiv ℝ (fun w : ℂ => c + κ * w.im) = fun _ => κ • Complex.imCLM :=
        funext fun w => ((Complex.imCLM.hasFDerivAt.const_mul κ).const_add c).fderiv
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp [iteratedFDeriv_two_apply, h7]
    have h7 : neck (t n) (t' n) ∈ 𝓝 z :=
      inter_mem h4 ((isOpen_neckDepth _ _).mem_nhds (hθ0.trans_le h3.2))
    have h8 := ((hu.contDiffOn_comp h (contDiffOn_inner_line y) n).contDiffAt h7).of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)
    have h9 : ContDiffAt ℝ 2 (fun w : ℂ => c + κ * w.im) z :=
      (contDiff_const.add (contDiff_const.mul Complex.imCLM.contDiff)).contDiffAt
    have h10 : Δ (positionError i (u n) (x n)) z =
        Δ (fun w => ⟪(U w).1 - y.1, ‖(U w).2‖⁻¹ • (U w).2⟫) z := by
      rw [← sub_zero (Δ (fun w => ⟪(U w).1 - y.1, ‖(U w).2‖⁻¹ • (U w).2⟫) z), ← h6]
      exact h8.laplacian_sub h9
    rw [h10]
    refine h5.trans ?_
    set e := Real.exp (-δ * neckDepth (t n) (t' n) z)
    have he : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_pos hδ0 (hθ0.trans_le h3.2)])
    have he0 : 0 < e := Real.exp_pos _
    have h11 : ‖iteratedFDerivWithin ℝ 1 (fun w => orientedLine (U w) - y) endStrip z‖ ^ 2 ≤
        C₁ ^ 2 * e := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (h1 z h3.1 h3.2) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one he0.le he two_ne_zero) (sq_nonneg _)
    have h12 : ‖iteratedFDerivWithin ℝ 2 (fun w => orientedLine (U w) - y) endStrip z‖ ≤ |C₂| :=
      (h2 z h3.1 h3.2).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) he0.le).trans
        (mul_le_of_le_one_right (abs_nonneg _) he))
    have h13 := mul_le_mul (hψ0 hz') h12 (norm_nonneg _) (by positivity)
    have h14 : 2 * (C₁ ^ 2 + |C₀| * |C₂|) ≤ A :=
      le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    refine le_trans ?_ (mul_le_mul h14 (hS le_rfl h3.2) (Real.exp_pos _).le hA)
    linarith
  · have hz' : z ∈ Icc a b ×ℂ Icc 0 Real.pi :=
      ⟨hz.1, pair_subset (left_mem_Icc.2 hπ.le) (right_mem_Icc.2 hπ.le) hz.2⟩
    have h3 := hmem hz'
    have h4 : neckDepth (t n) (t' n) z.re = neckDepth (t n) (t' n) z := by simp [neckDepth]
    obtain ⟨s, hs, hs'⟩ := hnear z.re (h4 ▸ h3.2)
    have h5 := hs' z.im hz'.2
    rw [Complex.re_add_im] at h5
    have h6 := hedge z.im hz.2 (U z) (hU.boundary ⟨hθ0.trans_le h3.2, by
      rw [frontier_endStrip]; exact hz.2⟩) s hs h5
    refine h6.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hψ0 hz') 2)
      hC).trans ?_)
    rw [mul_pow, sq_abs, ← Real.exp_nat_mul, ← mul_assoc]
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le hA
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
    · refine le_of_eq_of_le ?_ (hS (s := 2 * δ) (by linarith) h3.2)
      push_cast
      ring_nf
  · have h3 := hmem ⟨pair_subset (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hz.1, hz.2⟩
    have h4 := hB z h3.1 h3.2
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one, norm_iteratedFDerivWithin_zero] at h4
    refine (abs_sub _ _).trans ((add_le_add (h4.trans (le_abs_self B)) ((abs_add_le _ _).trans
      (add_le_add le_rfl ?_))).trans (le_add_of_nonneg_left (by positivity)))
    rw [abs_mul, abs_of_nonneg h3.1.1]
    exact mul_le_mul_of_nonneg_left h3.1.2 (abs_nonneg κ)
  · linarith [hd.trans (min_le_left _ _)]
  · linarith [hd.trans (min_le_right _ _)]

theorem contDiffOn_log_norm_snd :
    ContDiffOn ℝ ∞ (fun x : Phase => Real.log ‖x.2‖) punctured := fun _ hx =>
  ((contDiffAt_snd.norm ℝ hx).log (norm_ne_zero_iff.2 hx)).contDiffWithinAt

theorem IsNeckSequence.contDiffOn_lengthError (hu : IsNeckSequence 𝒯 L R i T u x t t')
    (h : IsFamily 𝒯) (n : ℕ) : ContDiffOn ℝ ∞ (lengthError i (u n) (x n)) (neck (t n) (t' n)) :=
  (hu.contDiffOn_comp h contDiffOn_log_norm_snd n).sub
    (contDiff_const.mul Complex.reCLM.contDiff).contDiffOn

/-- **The positions** come exponentially near to those of the cylinder, with all derivatives. -/
theorem IsNeckSetting.hasRate_positionError (hN : IsNeckSetting 𝒯 L R i r)
    (hu : IsNeckSequence 𝒯 L R i T u x t t') (hθ : 1 / 2 < θ) (hθ' : θ < 1) (k : ℕ) :
    HasRate t t' θ (fun n => positionError i (u n) (x n)) k (r / 12) := by
  have h := hN.isFamily
  have hθ0 : 0 < θ := by linarith
  have key := HasRate.half hθ0 hθ' hu.length (.of_forall fun n => hu.contDiffOn_positionError h n)
    (fun k => (hu.hasRate_comp h hN.isLagrangianCone hθ (contDiffOn_inner_line _) (fun c hc _ => by
      rw [direction_scaleFibre hc]; rfl) k).sub_affine hθ0
        (fun n => hu.contDiffOn_comp h (contDiffOn_inner_line _) n) _ _) (by linarith [hN.pos])
          (hN.hasRate_positionError_zero hu hθ hθ') k
  rwa [div_div, show (6 * 2 : ℝ) = 12 by norm_num] at key

/-- **The lengths of the covectors** grow exponentially nearly as on the cylinder. -/
theorem IsNeckSetting.hasRate_lengthError (hN : IsNeckSetting 𝒯 L R i r)
    (hu : IsNeckSequence 𝒯 L R i T u x t t') (hθ : 1 / 2 < θ) (hθ' : θ < 1) :
    HasRate t t' θ (fun n => lengthError i (u n) (x n)) 1 (r / 12) := by
  have h := hN.isFamily
  obtain ⟨c, -, hc⟩ := hN.exists_isContactBound
  have hr := hN.pos
  have hθ0 : 0 < θ := by linarith
  obtain ⟨C₀, h0⟩ := (hN.hasRate_orientedLine hu hθ hθ' 0).mono (s := r / 12) hθ0 (by linarith)
  obtain ⟨C₁, h1⟩ := (hN.hasRate_orientedLine hu hθ hθ' 1).mono (s := r / 12) hθ0 (by linarith)
  obtain ⟨C₂, h2⟩ := hN.hasRate_positionError hu hθ hθ' 1
  refine ⟨|C₀| * |C₁| + |C₂|, ?_⟩
  filter_upwards [h0, h1, h2] with n h0 h1 h2 w hw hd
  obtain ⟨J, hJ, hTJ, -⟩ := hc _ (hu.mem n)
  have hU := hu.isBoundedCurve_strip h n
  set y := orientedLine (cylinderStart i)
  have hw' : 0 < neckDepth (t n) (t' n) w := hθ0.trans_le hd
  have hs := uniqueDiffOn_endStrip w hw
  have hdiff {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f (neck (t n) (t' n))) :
      DifferentiableWithinAt ℝ f endStrip w := by
    have h3 := hf.differentiableOn (by simp) w ⟨hw, hw'⟩
    rwa [neck, differentiableWithinAt_inter ((isOpen_neckDepth _ _).mem_nhds hw')] at h3
  set κ := (chordCylinders L).action i / Real.pi
  set P : ℂ → ℝ := fun w => ⟪(u n (x n + Complex.exp w)).1 - y.1,
    ‖(u n (x n + Complex.exp w)).2‖⁻¹ • (u n (x n + Complex.exp w)).2⟫
  set l : ℂ → ℝ := fun w => Real.log ‖(u n (x n + Complex.exp w)).2‖
  set ψ : ℂ → Phase := fun w => orientedLine (u n (x n + Complex.exp w)) - y with hψ
  have hP : DifferentiableWithinAt ℝ P endStrip w :=
    hdiff (hu.contDiffOn_comp h (contDiffOn_inner_line y) n)
  have hl : DifferentiableWithinAt ℝ l endStrip w :=
    hdiff (hu.contDiffOn_comp h contDiffOn_log_norm_snd n)
  -- the derivatives of the two differences are nearly conjugate
  have key (v : ℂ) : fderivWithin ℝ (lengthError i (u n) (x n)) endStrip w v =
      ⟪(ψ w).1, (fderivWithin ℝ ψ endStrip w (-(v * Complex.I))).2⟫ -
        fderivWithin ℝ (positionError i (u n) (x n)) endStrip w (-(v * Complex.I)) := by
    have h3 := DFunLike.congr_fun ((hP.hasFDerivWithinAt.sub
      ((Complex.imCLM.hasFDerivAt.const_mul κ).const_add
        ⟪(cylinderStart i).1, (cylinderStart i).2⟫).hasFDerivWithinAt).fderivWithin hs)
          (-(v * Complex.I))
    have h4 := DFunLike.congr_fun ((hl.hasFDerivWithinAt.sub
      (Complex.reCLM.hasFDerivAt.const_mul κ).hasFDerivWithinAt).fderivWithin hs) v
    have h5 : fderivWithin ℝ P endStrip w (-(v * Complex.I)) =
        ⟪(ψ w).1, (fderivWithin ℝ ψ endStrip w (-(v * Complex.I))).2⟫ -
          fderivWithin ℝ l endStrip w v := by
      have h6 := hJ.fderivWithin_inner_line hTJ hU.toIsCurve uniqueDiffOn_endStrip ⟨hw', hw⟩ y
        (-(v * Complex.I))
      rw [neg_mul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg] at h6
      rw [hψ, fderivWithin_sub_const]
      exact h6
    refine h4.trans (Eq.trans ?_ (congrArg _ h3).symm)
    simp only [sub_apply, h5, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.neg_im,
      Complex.mul_I_im, smul_eq_mul]
    ring
  set e := Real.exp (-(r / 12) * neckDepth (t n) (t' n) w)
  have he0 : 0 < e := Real.exp_pos _
  have he : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_pos hr hw'])
  rw [norm_iteratedFDerivWithin_one _ hs]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : ‖-(v * Complex.I)‖ = ‖v‖ := by simp
  have hle {C C' : ℝ} (hC : C' ≤ C * e) : C' ≤ |C| * e :=
    hC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) he0.le)
  have h3 := hle (h0 w hw hd)
  have h4 := hle (h1 w hw hd)
  have h5 := hle (h2 w hw hd)
  rw [norm_iteratedFDerivWithin_zero] at h3
  rw [norm_iteratedFDerivWithin_one _ hs] at h4 h5
  rw [key, add_mul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans ((mul_le_mul ((_root_.norm_fst_le _).trans h3)
      ((_root_.norm_snd_le _).trans (ContinuousLinearMap.le_opNorm _ _)) (norm_nonneg _)
        (by positivity)).trans ?_)
    rw [hv, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
    refine (mul_le_mul_of_nonneg_left (h4.trans (mul_le_of_le_one_right (abs_nonneg _) he))
      (by positivity)).trans_eq ?_
    ring
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hv]
    exact mul_le_mul_of_nonneg_right h5 (norm_nonneg v)

end KnotContact.Compactness
