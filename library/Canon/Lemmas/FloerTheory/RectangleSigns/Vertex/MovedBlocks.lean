/-
Blocks of the strip at a moving time of an infinite end.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerMoves
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerPatched
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndBlocks

/-!
# Blocks at a moving time

When the strip is moved in time along the end while the window of the patching keeps its length,
the inserted vectors move continuously in `L^p` and the evaluations at the moved points move
continuously as forms.  So borders of both pieces have continuous blocks of the moving patchings.

## Main results

* `FloerTheory.RectangleSigns.exists_norm_pointEval_sub_le`: evaluations at close points off the
  times of the punctures are close.
* `FloerTheory.RectangleSigns.continuous_stripMove`: right-hand sides move continuously.
* `FloerTheory.RectangleSigns.hasBlocks_main_moving`,
  `FloerTheory.RectangleSigns.hasBlocks_strip_moving`: the blocks along moving patchings.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C} {σ : ℤˣ}

/-- **Evaluations at close points off the times of the punctures are close.** -/
theorem exists_norm_pointEval_sub_le (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ strip, ∀ y ∈ strip, (∀ c ∈ C, 1 ≤ |x.2 - c|) →
      (∀ c ∈ C, 1 ≤ |y.2 - c|) →
      ‖pointEval (d := d) (hC := hC) hp hp' y - pointEval hp hp' x‖ ≤
        K * ‖y - x‖ ^ (1 - 2 / p.toReal) := by
  obtain ⟨K, hK, hb⟩ := LP.exists_bound_of_mem_sobolevSpace (V := Fin d → ℂ) hp hp'
  set P : PuncturedSections d hC p →L[ℝ] _ := Punctured.mainPart (d := d) (p := p) (hC := hC)
  refine ⟨K * ‖P‖, by positivity, fun x hx y hy hx1 hy1 => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) fun ξ => ?_
  have hrep : ∀ z ∈ strip, (∀ c ∈ C, 1 ≤ |z.2 - c|) →
      Punctured.rep ξ z = CR.rep (Punctured.mainPart ξ) z := fun z hz h => by
    have hc : ∀ c ∈ C, 1 / 4 ≤ cornerSize c (Complex.equivRealProdCLM.symm z) := fun c hc => by
      by_contra hlt
      have := abs_sub_lt_of_cornerSize_lt (not_le.1 hlt)
      simp [Complex.equivRealProdCLM_symm_apply] at this
      linarith [h c hc]
    have hm : z ∈ puncturedStrip C :=
      ⟨hz, fun c hc' => ne_of_gt (lt_of_lt_of_le (by norm_num) (hc c hc'))⟩
    rw [Punctured.rep_apply ξ hm, show mainCut Punctured.hole C z = 1 from
        Punctured.mainCut_eq_one (a := 1 / 128) (b := 1 / 64) (by norm_num) (by norm_num) hc,
      one_smul, Finset.sum_eq_zero fun c _ => by
        rw [show punctureCut Punctured.outer (c : ℝ) z = 0 from
          profile_of_ge (by norm_num) (by linarith [hc c c.2]), zero_smul], add_zero]
  rw [sub_apply, pointEval_apply, pointEval_apply, hrep y hy hy1, hrep x hx hx1]
  refine (((hb (CR.jet (P ξ)) (P ξ).2.1 _ (CR.continuousOn_rep _) (CR.rep_ae_eq _)).2 x hx y
    hy).trans (mul_le_mul_of_nonneg_left (P.le_opNorm ξ) ?_)).trans_eq (by ring)
  exact mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _)

/-- Moves in time are cut-offs of the strip without punctures. -/
theorem isShiftCut_stripMove (τ : ℝ) : IsShiftCut (∅ : Finset ℝ) ∅ (fun _ => (1 : ℝ)) τ :=
  isShiftCut_strip ⟨contDiff_const, fun _ => (abs_one).le, 0, fun t => by simp⟩ τ

/-- **Right-hand sides of the strip move continuously in time.** -/
theorem continuous_stripMove (hp' : p ≠ ⊤)
    (G : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) :
    Continuous fun τ : ℝ => shiftValue (isShiftCut_stripMove τ) G := by
  let g : ℝ → C(ℝ × ℝ, ℝ × ℝ) := fun τ =>
    ⟨moveTime τ, continuous_fst.prodMk (continuous_snd.sub continuous_const)⟩
  have hmp : ∀ τ, MeasurePreserving (g τ) stripVolume stripVolume := fun τ =>
    measurePreserving_moveTime τ
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).sub continuous_fst))
  have h := ((stripTargetEquiv (d := d) (p := p)).continuous.comp
    (((continuous_const (y := (stripTargetEquiv (d := d) (p := p)).symm G)).compMeasurePreservingLp
      hg hmp hp')))
  refine h.congr fun τ => Lp.ext ?_
  filter_upwards [coeFn_stripTargetEquiv (Lp.compMeasurePreserving (g τ) (hmp τ)
      ((stripTargetEquiv (d := d) (p := p)).symm G)),
    ae_empty_iff.2 (Lp.coeFn_compMeasurePreserving
      ((stripTargetEquiv (d := d) (p := p)).symm G) (hmp τ)),
    coeFn_shiftValue_empty (isShiftCut_stripMove τ) G,
    ae_moveTime (coeFn_stripTargetEquiv ((stripTargetEquiv (d := d) (p := p)).symm G)) ∅ τ]
    with x e₁ e₂ e₃ e₄
  rw [ContinuousLinearEquiv.apply_symm_apply] at e₄
  rw [Function.comp_apply, e₁, e₂, e₃, one_smul, e₄]
  rfl

variable {U W : ℝ}

/-- A cut-off that is one from early in the window on, and zero near the punctures. -/
theorem isShiftCut_deepInsert (hW : 16 ≤ W) (hF : IsFarBelow C (W / 4)) :
    IsShiftCut (∅ : Finset ℝ) C (sideCut σ (W / 4) (W / 4) true) 0 :=
  isShiftCut_of_empty (isCutoff_side (isCutoff_insCut _ true) σ _) 0 fun _ hc _ ht =>
    (end_near le_rfl (by linarith) hF hc ht).2.1

/-- The window of length `W` in the time of the strip. -/
theorem isShiftCut_windowCut (W : ℝ) :
    IsShiftCut (∅ : Finset ℝ) ∅ (sideCut σ 0 W true) 0 :=
  isShiftCut_strip (isCutoff_side (isCutoff_insCut _ true) σ _) 0

/-- The strip inserted at a time is the strip cut by the window, moved in time and inserted by one
cut-off. -/
theorem cutE_strip_eq (hU : W ≤ U) (hW : 16 ≤ W) (hW4 : 4 ≤ W) (hF : IsFarBelow C (W / 4))
    (hFW : IsFarBelow C W) (e : Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))) :
    shiftValue (isShiftCut_endCut_strip (σ := σ) hU hW4 hFW) e =
      shiftValue (isShiftCut_deepInsert (σ := σ) hW hF)
        (shiftValue (isShiftCut_stripMove (sideShift σ U))
          (shiftValue (isShiftCut_windowCut (σ := σ) W) e)) := by
  have h' : IsShiftCut (∅ : Finset ℝ) ∅
      (fun t => sideCut σ 0 W true (t - sideShift σ U)) (sideShift σ U) :=
    isShiftCut_strip (by
      have := isCutoff_side (isCutoff_insCut W true) σ (2 * (U - W))
      convert this using 2 with t
      simp only [sideCut, mul_sub, mul_sideShift]
      congr 1
      ring) _
  rw [shiftValue_comp (isShiftCut_windowCut (σ := σ) W) (isShiftCut_stripMove (sideShift σ U)) h'
    (fun t => (one_mul _).symm) (zero_add _).symm e]
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftValue_smul (isShiftCut_endCut_strip (σ := σ) hU hW4 hFW) e,
    coeFn_shiftValue_smul (isShiftCut_deepInsert (σ := σ) hW hF) (shiftValue h' e),
    ae_moveTime (coeFn_shiftValue_empty h' e) C 0] with x e₁ e₂ e₃
  simp only [show moveTime 0 x = x by simp [moveTime]] at e₂ e₃
  rw [e₁, e₂, e₃]
  have hr : Punctured.scaleRatio (∅ : Finset ℝ) C 0 x =
      Punctured.scaleRatio (∅ : Finset ℝ) C (sideShift σ U) x := by
    simp [Punctured.scaleRatio, unscale, puncturedDensity]
  have harg : sideCut σ 0 W true (x.2 - sideShift σ U) = sideCut σ U W true x.2 := by
    simp only [sideCut, mul_sub, mul_sideShift]
    congr 1
    ring
  have hcut : sideCut σ (W / 4) (W / 4) true x.2 * sideCut σ U W true x.2 =
      sideCut σ U W true x.2 := by
    by_cases h0 : sideCut σ U W true x.2 = 0
    · simp [h0]
    have h1 := (side_support hW4).2.1 h0
    rw [(side_of_gt (σ := σ) (U := W / 4) (T := W / 4) (by linarith) (by linarith)).2.1, one_mul]
  rw [hr, harg]
  simp only [smul_smul]
  congr 1
  linear_combination -Punctured.scaleRatio (∅ : Finset ℝ) C (sideShift σ U) x * hcut

/-- A vector of the punctured strip is nearly its insertion for long windows. -/
theorem exists_norm_cutE_main_sub_le (hp' : p ≠ ⊤) (e : Lp (Fin d → ℂ) p (puncturedMeasure C))
    {a : ℝ} (ha : 0 < a) : ∃ L : ℝ, ∀ (σ : ℤˣ) (U T : ℝ), L ≤ T → ∀ (hU : T ≤ U) (hT : 4 ≤ T)
      (hF : IsFarBelow C T), ‖e - (endPatching d p σ hC hU hT hF).cutE e‖ ≤ a := by
  obtain ⟨r, -, hr⟩ := exists_norm_tail_le hp' e (half_pos ha)
  refine ⟨2 * r, fun σ U T hTL hU hT hF => ?_⟩
  obtain ⟨u, hu, hue⟩ := hr (T / 2) (by linarith)
  have hfar : ∀ t : ℝ, 2 * U - 3 * T / 2 ≤ ((σ : ℤ) : ℝ) * t → T / 2 ≤ |t| := fun t ht => by
    rw [← one_mul |t|, ← abs_coe_units σ, ← abs_mul]
    exact le_trans (by linarith) (le_abs_self _)
  rw [norm_sub_rev]
  exact (norm_shiftValue_sub_le (isShiftCut_endCut_main (σ := σ) hU hT hF) rfl
    (hue.mono fun y hy h => hy (hfar _ (not_lt.1 fun hlt => h (side_of_lt hT hlt).1)))).trans
      (by linarith)

section Realised

variable {U₁ T₁ ι : Type*} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup T₁] [Module ℝ T₁]
  {U0₁ : Submodule ℝ U₁} {T0₁ : Submodule ℝ T₁} {Q0₁ : Set (U₁ → ℝ)}
  {l : Filter ι} {Uk : ι → ℝ → ℝ} {Wk : ι → ℝ} (hU : ∀ k τ, Wk k ≤ Uk k τ) (hT : ∀ k, 4 ≤ Wk k)
  (hF : ∀ k, IsFarBelow C (Wk k)) (hlim : Tendsto Wk l atTop)

include hlim

/-- **Borders of the punctured strip have blocks along moving patchings.** -/
theorem hasBlocks_main_moving (hp : 2 < p) (hp' : p ≠ ⊤)
    (R₁ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d hC p)
      (Lp (Fin d → ℂ) p (puncturedMeasure C)))
    (hQ : ∀ q ∈ Q0₁, ∃ x ∈ puncturedStrip C, ∃ a : (Fin d → ℂ) →L[ℝ] ℝ,
      ∀ u : U0₁, q u = a (rep (R₁.emb u) x)) :
    HasBlocks (fun k τ => endPatching d p σ hC (hU k τ) (hT k) (hF k)) l R₁
      (fun _ => pointRealisation d hC hp hp') := by
  intro m n ψ Q hψ hQi
  choose x hx a ha using fun i => hQ _ (hQi i)
  refine ⟨fun i => (a i).comp (pointEval hp hp' (x i)), fun i u => ha i u, fun δ hδ => ?_⟩
  obtain ⟨b, hb, L, hL⟩ := exists_isBlock_main (hC := hC) hp hp'
    (fun j => R₁.tgt ⟨ψ j, hψ j⟩) hx a hδ
  choose M hM using fun j => exists_norm_cutE_main_sub_le (hC := hC) hp' (R₁.tgt ⟨ψ j, hψ j⟩) hb
  filter_upwards [hlim.eventually_ge_atTop (max L (∑ j, |M j|))] with k hk
  refine ⟨fun _ j => R₁.tgt ⟨ψ j, hψ j⟩, fun _ u i => a i (rep u (x i)),
    fun _ j => R₁.tgt ⟨ψ j, hψ j⟩, fun _ i => (a i).comp (pointEval hp hp' (x i)),
    continuousOn_const, continuousOn_const, fun τ _ => ⟨?_, fun j _ => rfl⟩⟩
  refine ⟨hψ, fun j => trivial, fun i => ⟨_, hx i, a i, rfl⟩, fun i u => rfl, ?_⟩
  exact hL σ (Uk k τ) (Wk k) ((le_max_left _ _).trans hk) (hU k τ) (hT k) (hF k) _ fun j =>
    hM j σ (Uk k τ) (Wk k) ((((le_abs_self _).trans (Finset.single_le_sum (f := fun j => |M j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j))).trans (le_max_right _ _)).trans hk)
      (hU k τ) (hT k) (hF k)

variable (hc : ∀ k, ContinuousOn (Uk k) (Icc 0 1))

include hc

/-- **Borders of the strip have blocks along moving patchings.** -/
theorem hasBlocks_strip_moving (hp : 2 < p) (hp' : p ≠ ⊤)
    (R₂ : Realisation U0₁ T0₁ Q0₁ (PuncturedSections d isSpaced_empty p)
      (Lp (Fin d → ℂ) p (puncturedMeasure (∅ : Finset ℝ))))
    (hQ : ∀ q ∈ Q0₁, ∃ x ∈ strip, ∃ a : (Fin d → ℂ) →L[ℝ] ℝ,
      ∀ u : U0₁, q u = a (rep (R₂.emb u) x)) :
    HasBlocks (fun k τ => (endPatching d p σ hC (hU k τ) (hT k) (hF k)).swap) l R₂
      (fun _ => pointRealisation d hC hp hp') := by
  intro m n ψ Q hψ hQi
  choose x hx a ha using fun i => hQ _ (hQi i)
  refine ⟨fun i => (a i).comp (pointEval hp hp' (x i)), fun i u => ha i u, fun δ hδ => ?_⟩
  obtain ⟨b, hb, L, hL⟩ := exists_isBlock_strip (hC := hC) hp hp'
    (fun j => R₂.tgt ⟨ψ j, hψ j⟩) hx a hδ
  obtain ⟨K, -, hK⟩ := exists_norm_pointEval_sub_le (d := d) (hC := hC) hp hp'
  filter_upwards [hlim.eventually_ge_atTop (max L (4 * ∑ i, |(x i).2|)),
    hlim.eventually (eventually_ge_atTop 16),
    (hlim.atTop_div_const (by norm_num : (0 : ℝ) < 4)).eventually (eventually_isFarBelow C)]
    with k hk hk16 hk4
  have hxW : ∀ i, |(x i).2| ≤ Wk k / 4 := fun i => by
    have := Finset.single_le_sum (f := fun i => |(x i).2|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith [(le_max_right L _).trans hk]
  have hz := fun τ i => moved_mem_puncturedStrip (σ := σ) (hU k τ) (hT k) (hF k) (hx i) (hxW i)
  refine ⟨fun τ j => (endPatching d p σ hC (hU k τ) (hT k) (hF k)).cutE' (R₂.tgt ⟨ψ j, hψ j⟩),
    fun τ u i => a i (rep u ((x i).1, (x i).2 + sideShift σ (Uk k τ))),
    fun τ j => (endPatching d p σ hC (hU k τ) (hT k) (hF k)).cutE' (R₂.tgt ⟨ψ j, hψ j⟩),
    fun τ i => (a i).comp (pointEval hp hp' ((x i).1, (x i).2 + sideShift σ (Uk k τ))),
    continuousOn_pi.2 fun j => ?_, continuousOn_pi.2 fun i => ?_,
    fun τ _ => ⟨?_, fun j _ => rfl⟩⟩
  · refine ContinuousOn.congr ?_ fun τ _ => cutE_strip_eq (hU k τ) hk16 (hT k) hk4 (hF k) _
    exact (shiftValue (isShiftCut_deepInsert (σ := σ) hk16 hk4)).continuous.comp_continuousOn
      ((continuous_stripMove hp' _).comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.mul (hc k))))
  · have hfar : ∀ τ, ∀ c ∈ C, 1 ≤ |(x i).2 + sideShift σ (Uk k τ) - c| := fun τ c hcC => by
      have h1 := (hz τ i).2
      have h2 : ((σ : ℤ) : ℝ) * c ≤ |c| :=
        (le_abs_self _).trans_eq (by rw [abs_mul, abs_coe_units, one_mul])
      have h3 := hF k c hcC
      have h4 := hU k τ
      have h5 := le_abs_self (((σ : ℤ) : ℝ) * ((x i).2 + sideShift σ (Uk k τ) - c))
      rw [abs_mul, abs_coe_units, one_mul, mul_sub] at h5
      linarith [hT k]
    have hs : ContinuousOn (fun τ => sideShift σ (Uk k τ)) (Icc 0 1) :=
      continuousOn_const.mul (continuousOn_const.mul (hc k))
    suffices hcE : ContinuousOn (fun τ => pointEval (d := d) (hC := hC) hp hp'
        ((x i).1, (x i).2 + sideShift σ (Uk k τ))) (Icc 0 1) from
      (ContinuousLinearMap.compL ℝ _ _ _ (a i)).continuous.comp_continuousOn hcE
    intro τ _
    refine (tendsto_iff_norm_sub_tendsto_zero (E := PuncturedSections d hC p →L[ℝ] Fin d → ℂ)
      (f := fun τ => pointEval hp hp' ((x i).1, (x i).2 + sideShift σ (Uk k τ)))).2 ?_
    refine squeeze_zero (fun τ' => ContinuousLinearMap.opNorm_nonneg _)
      (fun τ' => hK ((x i).1, (x i).2 + sideShift σ (Uk k τ)) ⟨(hx i).1, mem_univ _⟩
        ((x i).1, (x i).2 + sideShift σ (Uk k τ')) ⟨(hx i).1, mem_univ _⟩ (hfar τ) (hfar τ')) ?_
    have h1 : Tendsto (fun τ' => ‖((x i).1, (x i).2 + sideShift σ (Uk k τ')) -
        ((x i).1, (x i).2 + sideShift σ (Uk k τ))‖) (𝓝[Icc 0 1] τ) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.add (hs τ ‹_›)))
    have h0 : 0 < 1 - 2 / p.toReal := by
      have h2 : 2 < p.toReal := by
        simpa using (ENNReal.toReal_lt_toReal (by norm_num) hp').2 hp
      rw [sub_pos, div_lt_one (by linarith)]
      exact h2
    have h2 := ((Real.continuousAt_rpow_const 0 (1 - 2 / p.toReal) (Or.inr h0.le)).tendsto.comp
      h1).const_mul K
    rw [Real.zero_rpow h0.ne', mul_zero] at h2
    exact h2
  · refine ⟨hψ, fun j => trivial, fun i => ⟨_, (hz τ i).1, a i, rfl⟩, fun i u => rfl, ?_⟩
    exact hL σ (Uk k τ) (Wk k) ((le_max_left _ _).trans hk) (hU k τ) (hT k) (hF k) _
      fun j => le_of_eq_of_le ((congrArg norm (sub_self _)).trans norm_zero) hb.le

end Realised

end FloerTheory.RectangleSigns

end
