/-
The edges and the ends of the strip of a rectangle under the turn.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Sections
import Canon.Lemmas.FloerAnalysis.TRI.GaugeTransfer
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTransition

/-!
# The turn at the edges and in the four ends

The turn of the strip of the height `k` extends smoothly to an open set around the strip without
the punctures.  It carries the right edge to the lower part of the left one, that to the middle
part, that to the upper part and that to the right edge.  The four ends go to the four ends: the
upper end to the lower one, the lower one to the origin, the origin to the other puncture and that
to the upper end, with abscissas whose derivatives stay below a multiple of the weight.

## Main results

* `FloerTheory.RectangleSigns.exists_extension_turnStrip`: the extension.
* `FloerTheory.RectangleSigns.turnStrip_edges`: the edges.
* `FloerTheory.RectangleSigns.turnStrip_heights`: the heights in the coordinates at the ends.
* `FloerTheory.RectangleSigns.exists_turnStrip_ends`: the ends.
* `FloerTheory.RectangleSigns.exists_scale_mul_norm_fderiv_comp_turn`: bounded abscissas.
-/

open Complex Set Metric Filter HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Real ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {k : ℝ}

/-- **The turn extends smoothly to an open set around the strip without the punctures.** -/
theorem exists_extension_turnStrip (k : ℝ) : ∃ (O : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ), IsOpen O ∧
    puncturedStrip ({0, k} : Finset ℝ) ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧
      EqOn g (holoMap (turnStrip k)) (puncturedStrip ({0, k} : Finset ℝ)) := by
  set q : ℝ × ℝ → ℂ := fun p => -I * (1 - (cornerExp k (equivRealProdCLM.symm p))⁻¹) with hq
  set g : ℝ × ℝ → ℝ × ℝ :=
    fun p => equivRealProdCLM ((log (q p) + π / 2 * I) / (π * I))
  have hc : ContDiff ℝ ∞ q :=
    contDiff_const.mul (contDiff_const.sub ((((by unfold cornerExp; fun_prop :
      ContDiff ℂ ∞ (cornerExp k)).restrict_scalars ℝ).comp equivRealProdCLM.symm.contDiff).inv
        fun _ => Complex.exp_ne_zero _))
  have hsign : ∀ p ∈ puncturedStrip ({0, k} : Finset ℝ),
      0 ≤ (1 - (cornerExp k (equivRealProdCLM.symm p))⁻¹).im ∧
        1 - (cornerExp k (equivRealProdCLM.symm p))⁻¹ ≠ 0 := fun p hp => by
    refine ⟨?_, fun e => cornerExp_ne_one_of_mem hp (c := k) (by simp) ?_⟩
    · rw [Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
      exact div_nonneg (im_cornerExp_nonneg (by simpa [equivRealProdCLM_symm_apply] using hp.1.1))
        (normSq_nonneg _)
    · exact inv_eq_one.1 (sub_eq_zero.1 e).symm
  refine ⟨q ⁻¹' slitPlane, g, isOpen_slitPlane.preimage hc.continuous, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨him, hne⟩ := hsign p hp
    rw [mem_preimage, mem_slitPlane_iff]
    rcases him.lt_or_eq with h | h
    · exact Or.inl (by simpa [q] using h)
    · refine Or.inr fun h0 => hne (Complex.ext ?_ h.symm)
      simp [q] at h0
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re, Complex.inv_re]
      linarith
  · exact (equivRealProdCLM.contDiff.contDiffAt.comp p
      ((((((contDiffAt_log hp).restrict_scalars ℝ).comp p hc.contDiffAt)).add
        contDiffAt_const).div_const _)).contDiffWithinAt
  · obtain ⟨him, hne⟩ := hsign p hp
    simp only [holoMap, g, q, turnStrip, cornerInv, ofReal_zero, zero_mul, zero_add,
      cexp_neg_eq_inv_cornerExp]
    rw [← log_eq_log_neg_I_mul him hne]

/-- The exponential at the origin of a turned point. -/
theorem cornerExp_zero_holoMap_turnStrip {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) :
    cornerExp 0 (equivRealProdCLM.symm (holoMap (turnStrip k) x)) =
      1 - (Real.exp (-(π * k)) : ℂ) / cornerExp 0 (equivRealProdCLM.symm x) := by
  rw [holoMap, ContinuousLinearEquiv.symm_apply_apply,
    cornerExp_zero_turnStrip (cornerExp_ne_one_of_mem hx (by simp)), cornerExp_eq_mul k, mul_inv,
    ← ofReal_inv, ← Real.exp_neg, div_eq_mul_inv]

/-- A point of the closed strip with real exponential lies on an edge, at the height given by it. -/
theorem edge_of_cornerExp_eq_ofReal {w : ℝ × ℝ} {r : ℝ} (hw : w.1 ∈ Icc (0 : ℝ) 1)
    (h : cornerExp 0 (equivRealProdCLM.symm w) = r) :
    (r < 0 → w.1 = 1) ∧ (0 < r → w.1 = 0 ∧ r = Real.exp (-(π * w.2))) := by
  have him := congrArg Complex.im h
  rw [im_cornerExp, ofReal_im] at him
  have hre := congrArg Complex.re h
  rw [cornerExp_eq, re_ofReal_mul, exp_ofReal_mul_I_re, ofReal_re] at hre
  simp only [equivRealProdCLM_symm_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at him hre
  have hpos := Real.exp_pos (-(π * w.2))
  have hs : Real.sin (π * w.1) = 0 := (mul_eq_zero.1 him).resolve_left hpos.ne'
  obtain hw0 | hw0 : w.1 = 0 ∨ w.1 = 1 := by
    by_contra hc
    rw [not_or] at hc
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (lt_of_le_of_ne hw.1 (Ne.symm hc.1)))
      (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne hw.2 hc.2))).ne' hs
  · rw [hw0, mul_zero, Real.cos_zero, mul_one] at hre
    exact ⟨fun hr => absurd (hre ▸ hr) (not_lt.2 hpos.le), fun _ => ⟨hw0, hre.symm⟩⟩
  · rw [hw0, mul_one, Real.cos_pi] at hre
    exact ⟨fun _ => hw0, fun hr => by linarith⟩

/-- **The turn permutes the four parts of the edges cyclically.** -/
theorem turnStrip_edges (hk : 0 < k) {t : ℝ} :
    ((holoMap (turnStrip k) (1, t)).1 = 0 ∧ (holoMap (turnStrip k) (1, t)).2 < 0) ∧
    (((0, t) : ℝ × ℝ) ∈ puncturedStrip ({0, k} : Finset ℝ) →
      (t < 0 → (holoMap (turnStrip k) (0, t)).1 = 0 ∧
        0 < (holoMap (turnStrip k) (0, t)).2 ∧
          (holoMap (turnStrip k) (0, t)).2 < dualHeight k) ∧
      (0 < t → t < k → (holoMap (turnStrip k) (0, t)).1 = 0 ∧
        dualHeight k < (holoMap (turnStrip k) (0, t)).2) ∧
      (k < t → (holoMap (turnStrip k) (0, t)).1 = 1)) := by
  have hd := exp_neg_dualHeight hk
  have hlt : ∀ {u v : ℝ}, Real.exp (-(π * u)) < Real.exp (-(π * v)) → v < u := fun {u v} h => by
    have := Real.exp_lt_exp.1 h
    nlinarith [Real.pi_pos]
  have hval : ∀ {s : ℝ} {σ : ℝ}, ((s, t) : ℝ × ℝ) ∈ puncturedStrip ({0, k} : Finset ℝ) →
      cexp ((π * s : ℝ) * I) = σ → (σ = 1 ∨ σ = -1) →
      cornerExp 0 (equivRealProdCLM.symm (holoMap (turnStrip k) (s, t))) =
        ((1 - σ * Real.exp (π * (t - k)) : ℝ) : ℂ) := by
    intro s σ hx hσ hσ'
    rw [cornerExp_zero_holoMap_turnStrip hx, cornerExp_eq]
    simp only [equivRealProdCLM_symm_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
      I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, hσ]
    rw [show π * (t - k) = -(π * k) + π * t by ring, Real.exp_add, ← neg_neg (π * t),
      Real.exp_neg (-(π * t))]
    rcases hσ' with rfl | rfl <;> push_cast <;> field_simp
  have hm := fun {x : ℝ × ℝ} (hx : x ∈ puncturedStrip ({0, k} : Finset ℝ)) =>
    (puncturedStrip_subset (mapsTo_turnStrip_puncturedStrip hk hx)).1
  constructor
  · have hx : ((1, t) : ℝ × ℝ) ∈ puncturedStrip ({0, k} : Finset ℝ) := by
      rw [← rectangleStrip_eq, mem_rectangleStrip]
      exact ⟨⟨zero_le_one, le_rfl⟩, fun h => absurd h one_ne_zero⟩
    have he := hval hx (σ := -1) (by simp [exp_pi_mul_I]) (Or.inr rfl)
    have hr : 1 < 1 - (-1) * Real.exp (π * (t - k)) := by
      linarith [Real.exp_pos (π * (t - k))]
    obtain ⟨h1, h2⟩ := (edge_of_cornerExp_eq_ofReal (hm hx) he).2 (zero_lt_one.trans hr)
    refine ⟨h1, hlt ?_⟩
    rw [← h2, mul_zero, neg_zero, Real.exp_zero]
    exact hr
  intro hx
  have he := hval hx (σ := 1) (by simp) (Or.inl rfl)
  rw [one_mul] at he
  have hE := edge_of_cornerExp_eq_ofReal (hm hx) he
  refine ⟨fun ht => ?_, fun ht htk => ?_, fun ht => hE.1 ?_⟩
  · have h1 : Real.exp (π * (t - k)) < Real.exp (-(π * k)) :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    have h0 := Real.exp_pos (π * (t - k))
    obtain ⟨e1, e2⟩ := hE.2 (by linarith [exp_neg_pi_mul_lt_one hk])
    exact ⟨e1, hlt (by rw [← e2, mul_zero, neg_zero, Real.exp_zero]; linarith),
      hlt (by rw [← e2, hd]; linarith)⟩
  · have h1 : Real.exp (-(π * k)) < Real.exp (π * (t - k)) :=
      Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
    obtain ⟨e1, e2⟩ := hE.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])))
    exact ⟨e1, hlt (by rw [← e2, hd]; linarith)⟩
  · exact sub_neg.2 (Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos]))

/-- The size of a point of the half plane. -/
theorem norm_cornerExp_prod (c : ℝ) (x : ℝ × ℝ) :
    ‖cornerExp c (equivRealProdCLM.symm x)‖ = Real.exp (-(π * (x.2 - c))) := by
  rw [cornerExp_eq, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  simp [equivRealProdCLM_symm_apply]

/-- **The heights of a turned point in the coordinates at the ends.** -/
theorem turnStrip_heights (hk : 0 < k) {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    (holoMap (cornerMap 0) (holoMap (turnStrip k) x)).2 = x.2 - k ∧
      (holoMap (turnStrip k) x).2 = k - x.2 - (holoMap (cornerMap k) x).2 ∧
      (holoMap (cornerMap (dualHeight k)) (holoMap (turnStrip k) x)).2 =
        (holoMap (cornerMap 0) x).2 + x.2 - k + dualHeight k := by
  have hz := mem_interior_strip_iff.1 hx
  have hxs : x ∈ puncturedStrip ({0, k} : Finset ℝ) := interior_strip_subset hx
  have h2 : ∀ (c : ℝ) (y : ℝ × ℝ), (holoMap (cornerMap c) y).2 =
      Real.log ‖cornerExp c (equivRealProdCLM.symm y) - 1‖ / π := fun c y => by
    rw [holoMap, equivRealProdCLM_apply, im_cornerMap]
  refine ⟨?_, ?_, ?_⟩
  · simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, turnStrip,
      cornerMap_cornerInv (sub_mul_I_mem hz k)]
    simp [equivRealProdCLM_apply, equivRealProdCLM_symm_apply]
  · have hn := norm_cornerExp_prod 0 (holoMap (turnStrip k) x)
    rw [sub_zero, holoMap, ContinuousLinearEquiv.symm_apply_apply,
      cornerExp_zero_turnStrip (cornerExp_ne_one_of_mem hxs (by simp))] at hn
    have hE : cornerExp k (equivRealProdCLM.symm x) ≠ 0 := Complex.exp_ne_zero _
    rw [show (1 : ℂ) - (cornerExp k (equivRealProdCLM.symm x))⁻¹ =
      (cornerExp k (equivRealProdCLM.symm x) - 1) / cornerExp k (equivRealProdCLM.symm x) by
        field_simp, norm_div, norm_cornerExp_prod] at hn
    have hne : 0 < ‖cornerExp k (equivRealProdCLM.symm x) - 1‖ :=
      norm_pos_iff.2 (cornerExp_sub_one_ne_zero hz)
    have hl := congrArg Real.log hn
    rw [Real.log_div hne.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hl
    rw [h2]
    field_simp
    simp only [holoMap] at hl ⊢
    linarith
  · have hd := exp_neg_dualHeight hk
    have hd' := exp_neg_pi_mul_lt_one hk
    have hA : (Real.exp (π * dualHeight k) : ℂ) = (1 - (Real.exp (-(π * k)) : ℂ))⁻¹ := by
      rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, ← hd, Real.exp_neg, inv_inv]
    have h0 : cornerExp 0 (equivRealProdCLM.symm x) ≠ 0 := Complex.exp_ne_zero _
    have h1a : (1 : ℂ) - (Real.exp (-(π * k)) : ℂ) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
      linarith
    have key : cornerExp (dualHeight k) (equivRealProdCLM.symm (holoMap (turnStrip k) x)) - 1 =
        (Real.exp (-(π * k)) : ℂ) * (cornerExp 0 (equivRealProdCLM.symm x) - 1) /
          (((1 - Real.exp (-(π * k)) : ℝ) : ℂ) * cornerExp 0 (equivRealProdCLM.symm x)) := by
      rw [cornerExp_eq_mul, cornerExp_zero_holoMap_turnStrip hxs, hA, ofReal_sub, ofReal_one]
      generalize (Real.exp (-(π * k)) : ℂ) = a at h1a ⊢
      field_simp
      ring
    rw [h2, h2, key, norm_div, norm_mul, norm_mul, norm_cornerExp_prod, norm_real, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by linarith), ← hd,
      Real.log_div (mul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.2
        (cornerExp_sub_one_ne_zero hz))) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne',
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.2 (cornerExp_sub_one_ne_zero hz)),
      Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Real.log_exp, sub_zero]
    field_simp
    ring

/-- **The four ends go to the four ends.** -/
theorem exists_turnStrip_ends (hk : 0 < k) (T : ℝ) :
    ∃ S, T ≤ S ∧ ∀ x ∈ interior strip,
      (S < x.2 → (holoMap (turnStrip k) x).2 < -T) ∧
      (x.2 < -S → (holoMap (cornerMap 0) (holoMap (turnStrip k) x)).2 < -T) ∧
      ((holoMap (cornerMap k) x).2 < -S → T < (holoMap (turnStrip k) x).2) ∧
      ((holoMap (cornerMap 0) x).2 < -S →
        (holoMap (cornerMap (dualHeight k)) (holoMap (turnStrip k) x)).2 < -T) := by
  obtain ⟨R₀, -, hsep⟩ := exists_end_separation hk one_pos
  refine ⟨max (max T R₀) (|T| + k + dualHeight k + 1),
    (le_max_left _ _).trans (le_max_left _ _), fun x hx => ?_⟩
  have hh := dualHeight_pos hk
  have hT₁ := le_abs_self T
  have hT₂ := abs_nonneg T
  have hS₁ := le_max_right (max T R₀) (|T| + k + dualHeight k + 1)
  have hS₂ : R₀ ≤ max (max T R₀) (|T| + k + dualHeight k + 1) :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hS₀ : T ≤ max (max T R₀) (|T| + k + dualHeight k + 1) :=
    (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨e0, e1, e2⟩ := turnStrip_heights hk hx
  have hxr : x ∈ rectangleStrip k := rectangleStrip_eq k ▸ interior_strip_subset hx
  obtain ⟨s0, s1⟩ := hsep x hxr
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [e1]
    by_cases hk1 : k + 1 ≤ x.2
    · have hle : Real.exp (-(π * (x.2 - k))) ≤ 1 / 2 := by
        refine ((Real.exp_le_exp.2 (show -(π * (x.2 - k)) ≤ -1 by
          nlinarith [Real.pi_gt_three])).trans ?_)
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos ((by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1))
      have hlow : (1 : ℝ) / 2 ≤ ‖cornerExp k (equivRealProdCLM.symm x) - 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (cornerExp k (equivRealProdCLM.symm x))
        rw [norm_one, norm_cornerExp_prod, norm_sub_rev] at this
        linarith
      have hlog : -1 ≤ (holoMap (cornerMap k) x).2 := by
        rw [holoMap, equivRealProdCLM_apply, im_cornerMap, le_div_iff₀ Real.pi_pos]
        have h' := Real.log_le_log (by norm_num) hlow
        rw [one_div, Real.log_inv] at h'
        nlinarith [Real.log_two_lt_d9, Real.pi_gt_three]
      linarith
    · linarith
  · rw [e0]
    linarith
  · rw [e1]
    have hs := (s1 (by rw [cornerCoordAt_eq]; linarith)).2.2.2
    have hx2 := (abs_lt.1 hs).2
    linarith
  · rw [e2]
    have hs := (s0 (by rw [show cornerCoord x = holoMap (cornerMap 0) x from rfl]; linarith)).2.2.2
    have hx2 := (abs_lt.1 hs).2
    linarith

/-- **The abscissas at the turned points have derivatives below a multiple of the weight.** -/
theorem exists_scale_mul_norm_fderiv_comp_turn (hk : 0 < k) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ x ∈ interior strip, ∀ f : ℝ × ℝ → ℝ,
      DifferentiableAt ℝ f (holoMap (turnStrip k) x) →
      scale ({0, dualHeight k} : Finset ℝ) (holoMap (turnStrip k) x) *
          ‖fderiv ℝ f (holoMap (turnStrip k) x)‖ ≤ 2 →
      DifferentiableAt ℝ (fun y => f (holoMap (turnStrip k) y)) x ∧
        scale ({0, k} : Finset ℝ) x * ‖fderiv ℝ (fun y => f (holoMap (turnStrip k) y)) x‖ ≤ K := by
  obtain ⟨K, hK⟩ := (isWeightChange_turnStrip hk).exists_norm_changeFactor_le
  refine ⟨4 * K + 2, by linarith [K.coe_nonneg], fun x hx f hf hf2 => ?_⟩
  have hT := hasFDerivAt_holoMap (hasDerivAt_turnStrip (k := k) (mem_interior_strip_iff.1 hx))
  have hd := hf.hasFDerivAt.comp x hT
  refine ⟨hd.differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun y => f (holoMap (turnStrip k) y)) x = _ from hd.fderiv]
  set y := holoMap (turnStrip k) x
  have hκ := hK x hx
  obtain ⟨hs0, -, -⟩ := scale_spec ({0, k} : Finset ℝ) x
  obtain ⟨hy0, -, hy1⟩ := scale_spec ({0, dualHeight k} : Finset ℝ) y
  rw [changeFactor, norm_mul, norm_real, Real.norm_of_nonneg (mul_nonneg hs0.le
    (show 0 ≤ unscale ({0, dualHeight k} : Finset ℝ) (holoMap (turnStrip k) x) from
      Real.sqrt_nonneg _))] at hκ
  refine le_trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_planeMul_le _) (norm_nonneg _))) hs0.le) ?_
  calc scale ({0, k} : Finset ℝ) x *
        (‖fderiv ℝ f y‖ * (2 * ‖turnDeriv k (equivRealProdCLM.symm x)‖))
      = 2 * (scale ({0, dualHeight k} : Finset ℝ) y * ‖fderiv ℝ f y‖) *
        (‖turnDeriv k (equivRealProdCLM.symm x)‖ *
          (scale ({0, k} : Finset ℝ) x * unscale ({0, dualHeight k} : Finset ℝ) y)) := by
        linear_combination (-2 * ‖fderiv ℝ f y‖ * ‖turnDeriv k (equivRealProdCLM.symm x)‖ *
          scale ({0, k} : Finset ℝ) x) * hy1
    _ ≤ 2 * 2 * K := mul_le_mul (mul_le_mul_of_nonneg_left hf2 zero_le_two) hκ
        (mul_nonneg (norm_nonneg _) (mul_nonneg hs0.le (Real.sqrt_nonneg _))) (by norm_num)
    _ ≤ 4 * K + 2 := by linarith

end FloerTheory.RectangleSigns

end
