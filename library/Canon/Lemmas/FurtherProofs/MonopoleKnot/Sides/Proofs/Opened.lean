/-
A closure that is cut open along its surface, with flipped annuli, as a sutured piece.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.Shell
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.CollarSide
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A closure cut open along its surface

The complement of a thin collar of the surface of a closure is a sutured piece.  Its sutures are
flipped in annuli next to those in which `M` meets the product piece, and these are a sheet in it.

## Main results

* `MonopoleKnot.Sides.IsShell.exists_isOpened`: the piece.
* `MonopoleKnot.Sides.IsOpened.isSheet`: the sheet.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Canon.Sutured (Piece rateAlong turnRate)
open Complex (exp I)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} {k κ : S.Y → ℝ} {F : S.Y → ℂ} {δ r η C : ℝ}
  {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] {J : R × ℝ → S.Y}
  {ρ : ℝ}

/-- The surface of the closure does not separate it. -/
theorem IsShell.isPreconnected_ne_one [ConnectedSpace S.Y] [ConnectedSpace R]
    (A : IsShell S F δ r η κ) (H : IsSide S k F δ) (hJ : IsCollar F J ρ) (hρ : ρ < π) :
    IsPreconnected {y | F y ≠ 1} := by
  refine (hJ.isPreconnected_ne_one_or_exists_exp hρ H.contMDiff.continuous
    H.norm_eq_one).resolve_right fun ⟨β, hβ, hF⟩ => ?_
  have hπ := Real.pi_pos
  -- the logarithm is constant on the surface
  have hone : ∀ y y', F y = 1 → F y' = 1 → β y ≤ β y' := fun y y' h1 h2 => by
    have hs : ∀ y, F y = 1 → ∃ s, J (s, 0) = y := fun y hy => by
      have := hJ.exists_eq y
      rw [hy, Complex.arg_one, abs_zero] at this
      exact this hJ.pos
    by_contra! h3
    obtain ⟨s, rfl⟩ := hs y h1
    obtain ⟨s', rfl⟩ := hs y' h2
    obtain ⟨t, ht, ht1, ht2⟩ : ∃ t > 0, t ≤ 1 / 2 ∧ β (J (s', 0)) + t ≤ β (J (s, 0)) :=
      ⟨min (1 / 2) (β (J (s, 0)) - β (J (s', 0))), lt_min (by norm_num) (sub_pos.2 h3),
        min_le_left _ _, le_sub_iff_add_le'.1 (min_le_right (1 / 2) (β (J (s, 0)) - β (J (s', 0))))⟩
    obtain ⟨a, ha⟩ := mem_range_of_exists_le_of_exists_ge (f := fun a => β (J (a, 0)))
      (hβ.comp (hJ.contMDiff.continuous.comp (by fun_prop))) ⟨s', le_add_of_nonneg_right ht.le⟩
          ⟨s, ht2⟩
    have h4 := hJ.apply_eq a 0 ⟨neg_neg_of_pos hJ.pos, hJ.pos⟩
    have h5 : exp ((2 * π * t : ℝ) * I) = 1 := by
      rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, hF, show β (J (a, 0)) = _ from ha] at h4
      rw [← h4, ← mul_one (exp _), ← h2, hF, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h6 := congrArg Complex.re h5
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, ← Real.cos_zero] at h6
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith) (by positivity)).ne h6
  obtain ⟨q, hq⟩ : d.body.Nonempty := by
    have := d.isOfType_body.connectedSpace.toNonempty
    exact nonempty_coe_sort.1 this
  obtain ⟨c, hc, hFc⟩ := H.exists_map_eq
  let u : ℝ → ℝ := fun θ => β (S.cap (q, θ)) - β (S.cap (q, 0))
  have hu : ContinuousOn u (Icc 0 π) := ((hβ.comp_continuousOn S.continuousOn_cap).comp
    (by fun_prop) fun θ hθ => ⟨d.body_subset_punctured hq, hθ⟩).sub continuousOn_const
  have h0 : F (S.cap (q, 0)) = 1 := by
    rw [S.cap_zero]
    exact (H.eq_one_iff _).2 ((turn_eq_one_iff S).2 ⟨_, rfl⟩)
  have h1 : F (S.cap (q, π)) = 1 := by
    rw [S.cap_pi]
    exact (H.eq_one_iff _).2 ((turn_eq_one_iff S).2 ⟨_, rfl⟩)
  have hu0 : u 0 = 0 := sub_self _
  have hu1 : u π = 0 := sub_eq_zero.2 (le_antisymm (hone _ _ h1 h0) (hone _ _ h0 h1))
  have hw : ∀ θ ∈ Ioo 0 π, exp ((2 * π * u θ : ℝ) * I) = wind c θ := fun θ hθ => by
    rw [← hFc q (d.body_subset_punctured hq) θ hθ (A.neg_of_lt_one H (by
      rw [A.apply_body hq hθ]; norm_num)), ← S.cap_of_mem hθ, hF, ← mul_one (exp _), ← h0, hF,
      ← Complex.exp_add]
    congr 1
    simp only [u]
    push_cast
    ring
  have him : ∀ θ ∈ Ioo 0 π, Real.sin (2 * π * u θ) * Real.cos θ ≤ 0 := fun θ hθ => by
    rw [← Complex.exp_ofReal_mul_I_im, hw θ hθ, im_wind]
    have h2 := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [div_mul_eq_mul_div]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    nlinarith [mul_nonneg (mul_pos hc h2).le (sq_nonneg (Real.cos θ))]
  have hhalf : π / 2 ∈ Ioo 0 π := ⟨by positivity, half_lt_self hπ⟩
  have hre : Real.cos (2 * π * u (π / 2)) = -1 := by
    rw [← Complex.exp_ofReal_mul_I_re, hw _ hhalf, re_wind]
    simp
  have hne : ∀ θ ∈ Icc 0 π, |u θ| = 1 / 4 → θ ≠ 0 ∧ θ ≠ π / 2 ∧ θ ≠ π := fun θ _ h2 => by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
    · norm_num [hu0] at h2
    · rw [← Real.cos_abs, abs_mul, h2, abs_of_pos (by positivity : 0 < 2 * π),
        show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two] at hre
      norm_num at hre
    · norm_num [hu1] at h2
  rcases le_or_gt (1 / 4) (u (π / 2)) with h2 | h2
  · obtain ⟨θ, hθ, h3⟩ := intermediate_value_Icc hhalf.1.le
      (hu.mono (Icc_subset_Icc_right hhalf.2.le)) ⟨by rw [hu0]; norm_num, h2⟩
    have hθ' : θ ∈ Icc 0 π := ⟨hθ.1, hθ.2.trans hhalf.2.le⟩
    obtain ⟨h4, h5, h6⟩ := hne θ hθ' (by rw [h3]; norm_num)
    have h7 := him θ ⟨hθ.1.lt_of_ne' h4, hθ'.2.lt_of_ne h6⟩
    rw [h3, show 2 * π * (1 / 4) = π / 2 by ring, Real.sin_pi_div_two, one_mul] at h7
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2.lt_of_ne h5⟩).not_ge h7
  rcases le_or_gt (u (π / 2)) (-(1 / 4)) with h2' | h2'
  · obtain ⟨θ, hθ, h3⟩ := intermediate_value_Icc hhalf.2.le
      (hu.mono (Icc_subset_Icc_left hhalf.1.le)) ⟨h2', by rw [hu1]; norm_num⟩
    have hθ' : θ ∈ Icc 0 π := ⟨hhalf.1.le.trans hθ.1, hθ.2⟩
    obtain ⟨h4, h5, h6⟩ := hne θ hθ' (by rw [h3]; norm_num)
    have h7 := him θ ⟨hθ'.1.lt_of_ne' h4, hθ'.2.lt_of_ne h6⟩
    rw [h3, show 2 * π * -(1 / 4) = -(π / 2) by ring, Real.sin_neg, Real.sin_pi_div_two] at h7
    linarith [Real.cos_neg_of_pi_div_two_lt_of_lt (hθ.1.lt_of_ne' h5) (by linarith [hθ.2])]
  · have h3 := Real.cos_pos_of_mem_Ioo (x := 2 * π * u (π / 2)) ⟨by nlinarith, by nlinarith⟩
    exact h3.not_ge (hre.trans_le (by norm_num))

/-- The rates of the two coordinates of a map to the circle. -/
theorem IsSide.rateAlong_map (H : IsSide S k F δ) (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (y : S.Y) :
    rateAlong (fun _ => v) (fun y => r - (F y).re) y = (F y).im * turnRate (fun _ => v) F y ∧
      rateAlong (fun _ => v) (fun y => (F y).im) y = (F y).re * turnRate (fun _ => v) F y := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F y := H.contMDiff.mdifferentiableAt (by simp)
  have h1 := rateAlong_re_im (X := fun _ => v) hd
  rw [complexRate_eq hd (.of_forall H.norm_eq_one)] at h1
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).re) y :=
    (Complex.reCLM.contDiff.contMDiff.comp H.contMDiff).mdifferentiableAt (n := ∞) (by simp)
  refine ⟨?_, ?_⟩
  · rw [Canon.Sutured.rateAlong_real_comp (f := fun t => r - t) _ (by fun_prop) h2, h1.1]
    simp [mul_comm]
  · rw [h1.2]
    simp [mul_comm]

/-- The rate of the function whose sign gives the sutures. -/
theorem IsSide.rateAlong_sign (H : IsSide S k F δ) (A : IsShell S F δ r η κ) (C : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (y : S.Y) :
    rateAlong (fun _ => v) (fun y => C * (Real.sin (π * κ y) - (F y).im)) y =
      C * (π * Real.cos (π * κ y) * rateAlong (fun _ => v) κ y -
        (F y).re * turnRate (fun _ => v) F y) := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) κ y := A.contMDiff.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F y).im) y :=
    (Complex.imCLM.contDiff.contMDiff.comp H.contMDiff).mdifferentiableAt (n := ∞) (by simp)
  have h3 : HasDerivAt (fun t => C * Real.sin (π * t)) (C * (Real.cos (π * κ y) * π)) (κ y) :=
    ((((hasDerivAt_id' (κ y)).const_mul π).sin).const_mul C).congr_deriv (by ring)
  have h4 : HasDerivAt (fun t => -C * t) (-C) (F y).im := by
    simpa using (hasDerivAt_id' (F y).im).const_mul (-C)
  have h5 := Canon.Sutured.rateAlong_add (fun _ => v) (u := fun y => C * Real.sin (π * κ y))
    (v := fun y => -C * (F y).im)
    (h3.differentiableAt.mdifferentiableAt.comp (g := fun t => C * Real.sin (π * t)) y h1)
    (h4.differentiableAt.mdifferentiableAt.comp (g := fun t => -C * t) y h2)
  rw [Canon.Sutured.rateAlong_real_comp _ h3.differentiableAt h1,
    Canon.Sutured.rateAlong_real_comp (u := fun y => (F y).im) (f := fun t => -C * t) _
      h4.differentiableAt h2, h3.deriv, h4.deriv, (H.rateAlong_map r v y).2] at h5
  rw [show (fun y => C * (Real.sin (π * κ y) - (F y).im)) =
    fun y => C * Real.sin (π * κ y) + -C * (F y).im from funext fun y => by ring, h5]
  ring

/-- **The closure cut open along its surface**, with flipped annuli. -/
theorem IsShell.exists_isOpened [CompactSpace S.Y] [ConnectedSpace S.Y] [ConnectedSpace R]
    (A : IsShell S F δ r η κ) (H : IsSide S k F δ) (hT : γ.tori = ∅) (hr : r < π / 2)
    (hJ : IsCollar F J ρ) (hρ : ρ < π) (hrρ : r < ρ) :
    ∃ (P : Piece S.Y) (C : ℝ), IsOpened P F κ r C := by
  have hs0 := Real.sin_pos_of_pos_of_lt_pi A.mem_Ioo.1 A.mem_Ioo.2
  have hs1 : Real.sin r < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [A.mem_Ioo.1, Real.pi_pos]) le_rfl hr
  have hc0 := Real.cos_pos_of_mem_Ioo ⟨by linarith [A.mem_Ioo.1, Real.pi_pos], hr⟩
  obtain ⟨C, hC0, hC1⟩ : ∃ C, 1 < C * Real.sin r ∧ 1 < C * (1 - Real.sin r) := by
    have h1 := sub_pos.2 hs1
    refine ⟨2 / Real.sin r + 2 / (1 - Real.sin r), ?_, ?_⟩
    · rw [add_mul, div_mul_cancel₀ _ hs0.ne']
      have : 0 < 2 / (1 - Real.sin r) * Real.sin r := by positivity
      exact lt_add_of_lt_of_nonneg one_lt_two this.le
    · rw [add_mul, div_mul_cancel₀ _ h1.ne']
      have : 0 < 2 / Real.sin r * (1 - Real.sin r) := by positivity
      linarith
  have hC : 0 < C := pos_of_mul_pos_left (one_pos.trans hC0) hs0.le
  have hF := H.contMDiff
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.cos r - (F y).re :=
    contMDiff_const.sub (Complex.reCLM.contDiff.contMDiff.comp hF)
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F y).im := Complex.imCLM.contDiff.contMDiff.comp hF
  have hsin : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.sin (π * κ y) :=
    Real.contDiff_sin.contMDiff.comp (contMDiff_const.mul A.contMDiff)
  have hsign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => C * (Real.sin (π * κ y) - (F y).im) :=
    contMDiff_const.mul (hsin.sub him)
  -- the edge
  have hedge : ∀ y, Real.cos r - (F y).re = 0 → k y < 0 ∧ (F y).im ^ 2 = Real.sin r ^ 2 :=
    fun y hy => by
      refine ⟨not_le.1 fun h1 => (H.re_neg y h1).not_ge (hc0.le.trans (sub_nonpos.1 hy.le)), ?_⟩
      have h1 := Complex.normSq_apply (F y)
      rw [Complex.normSq_eq_norm_sq, H.norm_eq_one] at h1
      nlinarith [Real.sin_sq_add_cos_sq r]
  refine ⟨{
    height := fun y => Real.cos r - (F y).re
    sign := fun y => C * (Real.sin (π * κ y) - (F y).im)
    filled := ∅
    isCompactSide := ⟨hre, fun y hy h0 => ?_,
      (isClosed_le continuous_const hre.continuous).isCompact⟩
    contMDiff_sign := hsign
    transverse := fun y hy hy1 => ?_
    isConnected := ⟨?_, ?_⟩
    filled_subset := empty_subset _
    filled_components := fun x hx => hx.elim }, C, fun _ => rfl, fun _ => rfl, rfl, hC0, hC1⟩
  · obtain ⟨h1, h2⟩ := hedge y hy
    obtain ⟨v, hv, -⟩ := H.exists_turn y h1.le
    have h3 := (H.rateAlong_map (Real.cos r) v y).1
    rw [rateAlong, h0] at h3
    have h4 : (F y).im = 0 := (mul_eq_zero.1 h3.symm).resolve_right hv.ne'
    rw [h4] at h2
    nlinarith
  · obtain ⟨h1, h2⟩ := hedge y hy
    have h3 : (F y).im ≠ 0 := fun h3 => by
      rw [h3] at h2
      nlinarith
    have h4 : C * |Real.sin (π * κ y) - (F y).im| ≤ 1 := by
      rwa [abs_mul, abs_of_pos hC] at hy1
    have h5 : |(F y).im| = Real.sin r := by
      rw [← abs_of_pos hs0]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h2
    have h6 : κ y ≠ -1 ∧ κ y ≠ 1 := by
      refine ⟨fun h6 => ?_, fun h6 => ?_⟩ <;> rw [h6] at h4 <;> simp [h5] at h4 <;> exact hC0.not_ge
          h4
    have h7 : Real.cos (π * κ y) ≠ 0 := fun h7 => by
      have h8 : |Real.sin (π * κ y)| = 1 := by
        refine (sq_eq_sq₀ (abs_nonneg _) zero_le_one).1 ?_
        rw [sq_abs, one_pow]
        nlinarith [Real.sin_sq_add_cos_sq (π * κ y)]
      have h9 := abs_sub_abs_le_abs_sub (Real.sin (π * κ y)) (F y).im
      rw [h8, h5] at h9
      nlinarith
    have h8 := A.mem_Icc y
    refine (Canon.surjective_mfderiv_pair_iff (hre.mdifferentiableAt (by simp))
      (hsign.mdifferentiableAt (by simp))).2 fun a b => ?_
    obtain ⟨v, hv, hv'⟩ := A.exists_rates H hT ⟨h8.1.lt_of_ne' h6.1, h8.2.lt_of_ne h6.2⟩
      (sub_nonneg.1 hy.ge) (a / (F y).im)
      ((b / C + (F y).re * (a / (F y).im)) / (π * Real.cos (π * κ y)))
    refine ⟨v, (H.rateAlong_map _ v y).1.trans ?_, ?_⟩
    · rw [hv, mul_div_cancel₀ _ h3]
    · refine (H.rateAlong_sign A C v y).trans ?_
      rw [hv, hv']
      field_simp
      exact add_sub_cancel_right _ _
  · obtain ⟨s⟩ := ‹ConnectedSpace R›.toNonempty
    refine ⟨J (s, r), ?_⟩
    rw [mem_ofPred_eq, sub_nonneg, hJ.apply_eq s r
        ⟨neg_lt.2 ((neg_le_self A.mem_Ioo.1.le).trans_lt hrρ), hrρ⟩,
      Complex.exp_ofReal_mul_I_re]
  · simp_rw [sub_nonneg]
    exact hJ.isPreconnected_re_le hρ hF.continuous H.norm_eq_one ⟨A.mem_Ioo.1, hrρ⟩
      (A.isPreconnected_ne_one H hJ hρ)

variable {P : Piece S.Y}

/-- The sheet is where the function of the depth vanishes. -/
theorem IsShell.sheetMap_eq_one_iff (A : IsShell S F δ r η κ) {y : S.Y} :
    sheetMap κ y = 1 ↔ κ y = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => by simp [sheetMap, h1]⟩
  have h2 := congrArg Complex.re h1
  have h3 := A.mem_Icc y
  rw [sheetMap, Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_eq_one_iff_of_lt_of_lt
    (by nlinarith [Real.pi_pos, h3.1]) (by nlinarith [Real.pi_pos, h3.2])] at h2
  exact (mul_eq_zero.1 h2).resolve_left Real.pi_ne_zero

/-- On the edge of the piece. -/
theorem IsOpened.im_sq_eq (hP : IsOpened P F κ r C) (H : IsSide S k F δ) {y : S.Y}
    (hy : P.height y = 0) : (F y).re = Real.cos r ∧ (F y).im ^ 2 = Real.sin r ^ 2 := by
  rw [hP.height_eq, sub_eq_zero] at hy
  refine ⟨hy.symm, ?_⟩
  have h1 := Complex.normSq_apply (F y)
  rw [Complex.normSq_eq_norm_sq, H.norm_eq_one, ← hy] at h1
  nlinarith [Real.sin_sq_add_cos_sq r]

/-- **The annuli are a sheet.** -/
theorem IsOpened.isSheet (hP : IsOpened P F κ r C) (A : IsShell S F δ r η κ) (H : IsSide S k F δ)
    (hT : γ.tori = ∅) : P.IsSheet (sheetMap κ) := by
  have hπ := Real.pi_pos
  have hs0 := Real.sin_pos_of_pos_of_lt_pi A.mem_Ioo.1 A.mem_Ioo.2
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (sheetMap κ) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp.contMDiff.comp A.contMDiff
  have hh : P.height = fun y => Real.cos r - (F y).re := funext hP.height_eq
  have hφi : (fun y => (sheetMap κ y).im) = fun y => Real.sin (π * κ y) :=
    funext fun y => Complex.exp_ofReal_mul_I_im _
  have hφis : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Real.sin (π * κ y) :=
    Real.contDiff_sin.contMDiff.comp (contMDiff_const.mul A.contMDiff)
  have hrate : ∀ y, κ y = 0 → 0 ≤ P.height y → ∀ a b, ∃ v : EuclideanSpace ℝ (Fin 3),
      turnRate (fun _ => v) F y = a ∧ rateAlong (fun _ => v) (fun y => Real.sin (π * κ y)) y = b :=
    fun y hy h0 a b => by
      rw [hP.height_eq, sub_nonneg] at h0
      obtain ⟨v, hv, hv'⟩ := A.exists_rates H hT (y := y) (by rw [hy]; norm_num) h0 a (b / π)
      refine ⟨v, hv, ?_⟩
      have h1 : HasDerivAt (fun t => Real.sin (π * t)) π (κ y) := by
        simpa [hy] using ((hasDerivAt_id' (κ y)).const_mul π).sin
      rw [Canon.Sutured.rateAlong_real_comp _ h1.differentiableAt
        (A.contMDiff.mdifferentiableAt (by simp)), h1.deriv, hv', mul_div_cancel₀ _ hπ.ne']
  refine ⟨hφ, fun x _ => Complex.norm_exp_ofReal_mul_I _, fun y hy h1 h2 => ?_, fun y hy h1 => ?_,
    fun y hy h0 h1 => ?_, fun y hy => ?_⟩
  · obtain ⟨v, -, hv⟩ := hrate y (A.sheetMap_eq_one_iff.1 h1) hy 0 1
    rw [hφi] at h2
    rw [rateAlong, h2] at hv
    exact zero_ne_one (α := ℝ) hv
  · obtain ⟨h2, h3⟩ := hP.im_sq_eq H hy
    have h4 : (F y).im ≠ 0 := fun h4 => by
      rw [h4] at h3
      nlinarith
    have h5 := P.isCompactSide.contMDiff
    refine (Canon.surjective_mfderiv_pair_iff (h5.mdifferentiableAt (by simp))
      (hφi ▸ hφis.mdifferentiableAt (by simp))).2 fun a b => ?_
    obtain ⟨v, hv, hv'⟩ := hrate y (A.sheetMap_eq_one_iff.1 h1) hy.ge (a / (F y).im) b
    refine ⟨v, (congrArg (rateAlong (fun _ => v) · y) hh).trans
      ((H.rateAlong_map _ v y).1.trans ?_), (congrArg (rateAlong (fun _ => v) · y) hφi).trans hv'⟩
    rw [hv, mul_div_cancel₀ _ h4]
  · exfalso
    obtain ⟨-, h3⟩ := hP.im_sq_eq H hy
    rw [hP.sign_eq, A.sheetMap_eq_one_iff.1 h1, mul_zero, Real.sin_zero, zero_sub, mul_eq_zero,
      neg_eq_zero] at h0
    rcases h0 with h0 | h0
    · have := hP.one_lt_mul_sin
      rw [h0] at this
      norm_num at this
    · rw [h0] at h3
      nlinarith
  · rw [hP.filled_eq] at hy
    exact hy.elim

/-- The sign on the copies of the surface. -/
theorem IsOpened.isCutPiece (hP : IsOpened P F κ r C) (hJ : IsCollar F J ρ) (hr : r ∈ Ioo 0 ρ) :
    IsCutPiece P F J r (fun s => Real.sin r + Real.sin (π * κ (J (s, -r))))
      fun s => Real.sin r - Real.sin (π * κ (J (s, r))) := by
  have hC : 0 < C := by linarith [hP.one_lt_mul_sin, hP.one_lt_mul_sub]
  refine ⟨hP.height_eq, fun s => ?_, fun s => ?_⟩
  · rw [hP.sign_eq, hJ.apply_eq s (-r) ⟨neg_lt_neg hr.2, neg_lt_iff_pos_add.2
      (add_pos hJ.pos hr.1)⟩,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, sub_neg_eq_add, add_comm,
      mul_pos_iff_of_pos_left hC, mul_eq_zero, or_iff_right hC.ne']
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [hP.sign_eq, hJ.apply_eq s r ⟨neg_lt_iff_pos_add.2 (add_pos hr.1 hJ.pos), hr.2⟩,
      Complex.exp_ofReal_mul_I_im, mul_pos_iff_of_pos_left hC, mul_eq_zero, or_iff_right hC.ne',
      sub_pos, sub_neg, sub_eq_zero, sub_eq_zero]
    exact ⟨Iff.rfl, eq_comm⟩

end FurtherProofs.MonopoleKnot.Sides
