/-
The solutions of a Cauchy-Riemann equation after a full turn of its boundary condition.
-/
import Canon.Lemmas.KnotContact.SourceCapping.AddedSolutions
import Canon.Lemmas.KnotContact.SourceCapping.FullTurn
import Canon.Lemmas.KnotContact.SourceCapping.LocalSolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StableSigns

/-!
# Solutions after a full turn

A full turn of the boundary condition adds the solutions of a complex line.  A solution for the
turned condition whose value at `i` vanishes in the direction of the turn is the image of one for
the old condition, and the value is arbitrary.  So the real and the imaginary part of this value
complete a framing of the old operator to one of the new.

## Main definitions

* `KnotContact.axisValue e`: the two equations of a full turn.

## Main results

* `KnotContact.hasAddedSolutions_fullTurn`: the solutions of the turned operator.
* `KnotContact.EndProblem.IsFramed.withFullTurn`, `KnotContact.SourceCapping.isFramed_completed`:
  framings.
-/

open Set Filter Topology Metric SingularInstanton
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

variable (e : Module.Basis (Fin 3) ℂ Vec)

/-- The real and the imaginary part of the value at `i` in the direction of the turn. -/
def axisValue : (ℂ → Vec) →ₗ[ℝ] Fin 2 → ℝ where
  toFun ξ := ![(e.coord 1 (ξ I)).re, (e.coord 1 (ξ I)).im]
  map_add' ξ η := by simp
  map_smul' c ξ := by simp

theorem ball_I_subset {z : ℂ} (hz : z ∈ ball I 1) : z ∈ upperHalf ∧ ‖z‖ < 3 := by
  have h1 := (Complex.abs_im_le_norm (z - I)).trans_lt (mem_ball_iff_norm.1 hz)
  have h2 := norm_le_norm_add_norm_sub' z I
  rw [Complex.sub_im, Complex.I_im, abs_lt] at h1
  rw [Complex.norm_I] at h2
  exact ⟨show 0 ≤ z.im by linarith [h1.1], by linarith [mem_ball_iff_norm.1 hz]⟩

/-- A section whose value at `i` vanishes in the direction of the turn, and whose image is carried
by the turn, is carried by the turn. -/
theorem exists_fullTurn_eq {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {r : Vec}
    (hF : ∀ (s : ℝ) v, F' s v = fullTurn e s (F s v)) {η g : ℂ → Vec}
    (hη : η ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F' r) (h0 : e.coord 1 (η I) = 0)
    (hg : g ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (hD : dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential (fun z => (fullTurn e z).inverse) 0)
      η = frameMul (fullTurn e) g) :
    ∃ ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r, frameMul (fullTurn e) ξ = η ∧
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 ξ = g := by
  have hs : ContDiffOn ℝ ∞ η upperHalf := puncturedHalf_elim0 ▸ hη.2.1
  have hgs : ContDiffOn ℝ ∞ g upperHalf := puncturedHalf_elim0 ▸ hg.2.1
  have hI : I ∈ ball I 1 := mem_ball_self one_pos
  have hsub : ball I 1 ⊆ upperHalf := fun z hz => (ball_I_subset hz).1
  have hp : ContDiff ℝ ∞ fun v : Vec => e.coord 1 v :=
    ((e.coord 1).toContinuousLinearMap.restrictScalars ℝ).contDiff
  obtain ⟨w, hw, hηw⟩ := exists_eq_sub_mul (u := fun z => e.coord 1 (η z))
    (h := fun z => (z + I)⁻¹ * e.coord 1 (g z)) isOpen_ball hI (hp.comp_contDiffOn (hs.mono hsub))
    (((contDiffOn_id.add contDiffOn_const).inv fun z hz => add_I_ne_zero_of_mem (hsub hz)).mul
      (hp.comp_contDiffOn (hgs.mono hsub))) (fun z hz => by
      have hn : upperHalf ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) hsub
      have h1 := ((hs.differentiableOn (by simp) z (hsub hz)).hasFDerivWithinAt).hasFDerivAt hn
      have h2 : fderiv ℝ (fun z => e.coord 1 (η z)) z = _ :=
        (((e.coord 1).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp z h1).fderiv
      have h3 := congrArg (e.coord 1) (congrFun hD z)
      rw [dbarOperator_apply _ _ (hsub hz), gaugePotential_fullTurn_of_lt e (hsub hz)
        (ball_I_subset hz).2, frameMul_apply, coord_fullTurn,
        turnFactor_of_le (hsub hz) (ball_I_subset hz).2.le, map_add, map_add, map_smul] at h3
      rw [h2]
      simp at h3 ⊢
      rw [h3]
      ring) h0
  have hi {z : ℂ} (hz : z ∈ upperHalf) (hza : z ≠ I) := isInvertible_fullTurn e hz hza
  set ξ : ℂ → Vec := fun z => if z = I then η I + (2 * I * w I) • e 1 else
    (fullTurn e z).inverse (η z) with hξ
  have hξa (z : ℂ) (hza : z ≠ I) : ξ z = (fullTurn e z).inverse (η z) := if_neg hza
  have hball (z : ℂ) (hz : z ∈ ball I 1) :
      ξ z = η z + ((z + I) * w z - e.coord 1 (η z)) • e 1 := by
    rcases eq_or_ne z I with rfl | hza
    · rw [hξ]
      simp only [if_true, h0]
      congr 2
      ring
    · rw [hξa z hza, fullTurn_inverse_apply e (hsub hz) hza,
        turnFactor_of_le (hsub hz) (ball_I_subset hz).2.le, hηw z hz]
      congr 2
      field_simp [sub_ne_zero.2 hza]
  have hmul : frameMul (fullTurn e) ξ = η := by
    funext z
    by_cases hz : z ∈ upperHalf
    · rcases eq_or_ne z I with rfl | hza
      · rw [frameMul_apply, hball I hI, fullTurn_apply, map_add, map_smul, h0,
          turnFactor_of_le hz (ball_I_subset hI).2.le]
        simp
      · rw [frameMul_apply, hξa z hza, (hi hz hza).self_apply_inverse]
    · have h1 : η z = 0 := hη.1 z (by rwa [puncturedHalf_elim0])
      have h2 : z ≠ I := fun h => hz (h ▸ hsub hI)
      rw [frameMul_apply, hξa z h2, h1, map_zero, map_zero]
  have hξs : ContDiffOn ℝ ∞ ξ upperHalf := fun z hz => by
    by_cases hzb : z ∈ ball I 1
    · have h1 : ContDiffOn ℝ ∞ (fun z => η z + ((z + I) * w z - e.coord 1 (η z)) • e 1)
          (ball I 1) := (hs.mono hsub).add ((((contDiffOn_id.add contDiffOn_const).mul hw).sub
            (hp.comp_contDiffOn (hs.mono hsub))).smul contDiffOn_const)
      refine ((h1.contDiffAt (isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [isOpen_ball.mem_nhds hzb] with w hw using hball w hw
    · have hza : z ≠ I := fun h => hzb (h ▸ hI)
      have h1 : ContDiffWithinAt ℝ ∞ (fun z => (fullTurn e z).inverse (η z)) (upperHalf \ {I}) z :=
        contDiffOn_frame_apply (contDiffOn_frame_inverse ((contDiffOn_fullTurn e).mono sdiff_subset)
          fun w hw => bijective_fullTurn e hw.1 hw.2) (hs.mono sdiff_subset) z ⟨hz, hza⟩
      have hn : upperHalf \ {I} ∈ 𝓝[upperHalf] z :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hza))
      refine (h1.mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq ?_ (hξa z hza)
      filter_upwards [hn] with w hw using hξa w hw.2
  have hmem : ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r := by
    obtain ⟨R, hR⟩ := isIdFarOut_fullTurn e
    obtain ⟨h1, -, h2, -, b, hb⟩ := hη
    refine ⟨fun z hz => ?_, puncturedHalf_elim0 ▸ hξs, fun s hs => ?_, fun i => i.elim0, b, ?_⟩
    · rw [hξa z fun h => hz (by rw [puncturedHalf_elim0, h]; exact hsub hI), h1 z hz, map_zero]
    · have hsU : (s : ℂ) ∈ upperHalf := le_of_eq (Complex.ofReal_im s).symm
      have hsa : (s : ℂ) ≠ I := fun h => by simpa using congrArg Complex.im h
      obtain ⟨w, hw⟩ := h2 s hs
      exact ⟨w, by rw [hξa _ hsa, ← hw, hF, (hi hsU hsa).inverse_apply_self]⟩
    · refine hb.congr_of_lt (R := max R 1) fun w hw hwR => ?_
      rw [one_mul, max_lt_iff] at hwR
      have h3 := Real.add_one_le_exp w.re
      rw [← Complex.norm_exp] at h3
      have h4 : Complex.exp w ≠ I := fun h => by
        rw [h, Complex.norm_I] at h3
        linarith
      rw [hξa _ h4, hR _ (mapsTo_exp_upperHalf hw) (by linarith), ContinuousLinearMap.inverse_id,
        ContinuousLinearMap.id_apply]
  refine ⟨ξ, hmem, hmul, ?_⟩
  rw [← hmul, dbarOperator_fullTurn e hξs] at hD
  have hDs : ContDiffOn ℝ ∞ (dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 ξ) upperHalf := by
    have := contDiffOn_dbarOperator (x := (Fin.elim0 : Fin 0 → ℝ)) (B := 0) (ξ := ξ)
      contDiffOn_const (puncturedHalf_elim0 ▸ hξs)
    rwa [puncturedHalf_elim0] at this
  have hoff (z : ℂ) (hz : z ∈ upperHalf) (hza : z ≠ I) :
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 ξ z = g z :=
    (bijective_fullTurn e hz hza).1 (congrFun hD z)
  funext z
  by_cases hz : z ∈ upperHalf
  · rcases eq_or_ne z I with rfl | hza
    · have hn : upperHalf ∈ 𝓝 I := mem_of_superset (isOpen_ball.mem_nhds hI) hsub
      refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] I)
        ((hDs.continuousOn.continuousAt hn).tendsto.mono_left nhdsWithin_le_nhds)
        ((hgs.continuousOn.continuousAt hn).tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with w hw hw'
      exact hoff w hw' hw
    · exact hoff z hz hza
  · have hz' : z ∉ puncturedHalf (Fin.elim0 : Fin 0 → ℝ) := by rwa [puncturedHalf_elim0]
    rw [hg.1 z hz', dbarOperator, if_neg hz']

/-- A right-hand side that vanishes near `i` is carried by the turn. -/
theorem exists_fullTurn_eq_target {q : ℂ → Vec} (hq : q ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (h0 : ∀ᶠ z in 𝓝 I, q z = 0) :
    ∃ g ∈ discTargets (Fin.elim0 : Fin 0 → ℝ), frameMul (fullTurn e) g = q := by
  obtain ⟨R, hR⟩ := isIdFarOut_fullTurn e
  obtain ⟨h1, h2, -, h3⟩ := hq
  rw [puncturedHalf_elim0] at h1 h2
  refine ⟨fun z => (fullTurn e z).inverse (q z), ⟨fun z hz => ?_, ?_, fun i => i.elim0, ?_⟩,
    funext fun z => ?_⟩
  · simp only [h1 z (by rwa [puncturedHalf_elim0] at hz), map_zero]
  · rw [puncturedHalf_elim0]
    intro z hz
    rcases eq_or_ne z I with rfl | hza
    · refine ((contDiffAt_const (c := (0 : Vec))).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [h0] with w hw
      rw [hw, map_zero]
    · have h4 : ContDiffWithinAt ℝ ∞ (fun z => (fullTurn e z).inverse (q z)) (upperHalf \ {I}) z :=
        contDiffOn_frame_apply (contDiffOn_frame_inverse ((contDiffOn_fullTurn e).mono sdiff_subset)
          fun w hw => bijective_fullTurn e hw.1 hw.2) (h2.mono sdiff_subset) z ⟨hz, hza⟩
      exact h4.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hza)))
  · refine h3.congr_of_lt (R := R) fun w hw hwR => ?_
    dsimp only
    rw [hR _ (mapsTo_exp_upperHalf hw) (by
      rw [Complex.norm_exp]
      linarith [Real.add_one_le_exp w.re]), ContinuousLinearMap.inverse_id,
      ContinuousLinearMap.id_apply]
  · rw [frameMul_apply]
    by_cases hz : z ∈ upperHalf
    · rcases eq_or_ne z I with rfl | hza
      · rw [h0.self_of_nhds, map_zero, map_zero]
      · exact (isInvertible_fullTurn e hz hza).self_apply_inverse _
    · rw [h1 z hz, map_zero, map_zero]

/-- A right-hand side is, up to one carried by the turn, the image of a section near `i` with a
given value there in the direction of the turn. -/
theorem exists_value_eq (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (r : Vec) {f : ℂ → Vec}
    (hf : f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) (y : Fin 2 → ℝ) :
    ∃ η ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r, axisValue e η = y ∧
      ∃ g ∈ discTargets (Fin.elim0 : Fin 0 → ℝ), f = dbarOperator (Fin.elim0 : Fin 0 → ℝ)
        (gaugePotential (fun z => (fullTurn e z).inverse) 0) η + frameMul (fullTurn e) g := by
  have hI : I ∈ ball I 1 := mem_ball_self one_pos
  have hsub : ball I 1 ⊆ upperHalf := fun z hz => (ball_I_subset hz).1
  have hfs : ContDiffOn ℝ ∞ f upperHalf := puncturedHalf_elim0 ▸ hf.2.1
  have hv (i : Fin 3) := exists_dbar_eq_near (f := fun z => f z i) isOpen_ball hI
    ((contDiff_apply _ _ i).comp_contDiffOn (hfs.mono hsub))
  choose v hv hvf using hv
  let χ : ContDiffBump I := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχ : tsupport χ ⊆ ball I 1 := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by show (1 / 2 : ℝ) < 1; norm_num)
  set c : Vec := (y 0 + y 1 * I - e.coord 1 fun i => v i I) • e 1
  set u : ℂ → Vec := fun z i => v i z + c i with hu
  have hus : ContDiff ℝ ∞ u := contDiff_pi.2 fun i => (hv i).add contDiff_const
  set η : ℂ → Vec := fun z => χ z • u z with hη
  have hηs : ContDiff ℝ ∞ η := χ.contDiff.smul hus
  have hη0 (z : ℂ) (hz : z ∉ ball I 1) : η z = 0 := by
    rw [hη]
    simp only [image_eq_zero_of_notMem_tsupport fun h' => hz (hχ h'), zero_smul]
  have hmem : η ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r := by
    refine ⟨fun z hz => hη0 z fun h1 => hz (puncturedHalf_elim0 ▸ hsub h1), hηs.contDiffOn,
      fun s _ => ⟨0, ?_⟩, fun i => i.elim0, 0, ?_⟩
    · rw [map_zero, hη0]
      exact fun h1 => by
        have h2 := (Complex.abs_im_le_norm (s - I)).trans_lt (mem_ball_iff_norm.1 h1)
        simp at h2
    · refine (isExpDecaying_zero 1).congr_of_lt (R := 3) fun w _ hw => ?_
      rw [hη0 _ fun h1 => ?_, zero_smul, sub_zero]
      have h2 := (ball_I_subset h1).2
      rw [Complex.norm_exp] at h2
      linarith [Real.add_one_le_exp w.re]
  set D : ℂ → Vec := dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 η with hD
  have hDt : D ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
    refine mem_discTargets_of_isCompact ?_ χ.hasCompactSupport (puncturedHalf_elim0 ▸ hχ.trans hsub)
      fun z hz => ?_
    · exact contDiffOn_dbarOperator (B := 0) contDiffOn_const hηs.contDiffOn
    · have h1 : η =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
        simp only [hη, image_eq_zero_of_notMem_tsupport hw, zero_smul]
      rw [hD, dbarOperator]
      split_ifs
      · rw [(h1.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h1.self_of_nhds]
        simp
      · rfl
  have hnear : ∀ᶠ z in 𝓝 I, (f - D) z = 0 := by
    filter_upwards [χ.eventuallyEq_one.eventually_nhds, isOpen_ball.mem_nhds hI, hvf 0, hvf 1,
      hvf 2] with z h1 hz e0 e1 e2
    have h2 : η =ᶠ[𝓝 z] u := by
      filter_upwards [h1] with w hw
      simp only [hη, hw, Pi.one_apply, one_smul]
    have hn : upperHalf ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) hsub
    have h3 (w : ℂ) (i : Fin 3) : fderiv ℝ u z w i = fderiv ℝ (v i) z w := by
      have h4 : fderiv ℝ (fun z => u z i) z = _ :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt.comp z
          (hus.differentiable (by simp) z).hasFDerivAt).fderiv
      have h5 : fderiv ℝ (fun z => u z i) z = fderiv ℝ (v i) z := fderiv_add_const _
      rw [← h5, h4]
      rfl
    rw [Pi.sub_apply, hD, dbarOperator_apply _ _ (hsub hz),
      (h2.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h2.self_of_nhds,
      fderivWithin_of_mem_nhds hn]
    funext i
    simp [h3]
    fin_cases i
    · exact sub_eq_zero.2 e0.symm
    · exact sub_eq_zero.2 e1.symm
    · exact sub_eq_zero.2 e2.symm
  obtain ⟨g, hg, hgf⟩ := exists_fullTurn_eq_target e
    ((discTargetSpace (Fin.elim0 : Fin 0 → ℝ)).sub_mem hf hDt) hnear
  refine ⟨η, hmem, ?_, g, hg, ?_⟩
  · have h1 : χ I = 1 := χ.eventuallyEq_one.self_of_nhds
    have h2 : η I = (fun i => v i I) + c := by
      rw [hη]
      simp only [h1, one_smul]
      rfl
    have h3 : e.coord 1 (η I) = y 0 + y 1 * I := by
      rw [h2, map_add, map_smul]
      simp
    funext i
    fin_cases i <;> simp [axisValue, h3, -Module.Basis.coord_apply]
  · rw [hgf]
    have h1 : dbarOperator (Fin.elim0 : Fin 0 → ℝ)
        (gaugePotential (fun z => (fullTurn e z).inverse) 0) η = D := funext fun z => by
      by_cases hz : z ∈ upperHalf
      · rw [hD, dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz]
        by_cases hzb : z ∈ ball I 1
        · rw [gaugePotential_fullTurn_of_lt e hz (ball_I_subset hzb).2]
          rfl
        · rw [hη0 z hzb, map_zero, map_zero]
      · have hz' : z ∉ puncturedHalf (Fin.elim0 : Fin 0 → ℝ) := by rwa [puncturedHalf_elim0]
        rw [hD, dbarOperator, dbarOperator, if_neg hz', if_neg hz']
    rw [h1, add_sub_cancel]

/-- **The solutions after a full turn**: those of the old operator, and further ones told apart by
their values at `i` in the direction of the turn. -/
theorem hasAddedSolutions_fullTurn {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    (hF : ∀ (s : ℝ) v, F' s v = fullTurn e s (F s v)) (r : Vec) :
    HasAddedSolutions (dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0)
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (gaugePotential (fun z => (fullTurn e z).inverse) 0))
      (discSectionSpace Fin.elim0 F r) (discTargetSpace Fin.elim0) (discSectionSpace Fin.elim0 F' r)
      (discTargetSpace Fin.elim0) (frameMul (fullTurn e)) (frameMul (fullTurn e))
      (axisValue e) where
  isLinearMap := isLinearMap_dbarOperator
  incl_mem _ hu := gauge_mem_discSections (contDiffOn_fullTurn e) (isIdFarOut_fullTurn e) hF hu
  inclTarget_mem _ hf := gauge_mem_discTargets (contDiffOn_fullTurn e) (isIdFarOut_fullTurn e) hf
  map_incl u hu := dbarOperator_fullTurn e (puncturedHalf_elim0 ▸ hu.2.1)
  value_incl u _ := by
    have h1 : e.coord 1 (frameMul (fullTurn e) u I) = 0 := by
      rw [frameMul_apply, coord_fullTurn, turnFactor_of_le (show 0 ≤ I.im by simp) (by simp)]
      simp
    funext i
    fin_cases i <;> simp [axisValue, h1, -Module.Basis.coord_apply]
  exists_rest f hf y := exists_value_eq e F' r hf y
  exists_incl w hw hwe g hg h := exists_fullTurn_eq e hF hw (Complex.ext (congrFun hwe 0)
    (congrFun hwe 1)) hg h

/-- **Framings after a full turn.** -/
theorem EndProblem.IsFramed.withFullTurn {E : EndProblem} {r : Vec} (h : E.IsFramed r)
    (h0 : E.potential = 0)
    (hE : ∀ i, ∀ ξ η : ℂ → Vec, (∀ z ≠ I, ξ z = η z) → E.form i ξ = E.form i η) :
    (E.withFullTurn e).IsFramed r := by
  obtain ⟨F, B, u, ψ, n, q⟩ := E
  obtain rfl : B = 0 := h0
  let E : EndProblem := ⟨F, 0, u, ψ, n, q⟩
  let Ψ : ℂ → Vec →L[ℂ] Vec := fun z => (fullTurn e z).inverse
  let Q0 : Set ((ℂ → Vec) → ℝ) := {l | l ∈ discForms (Fin.elim0 : Fin 0 → ℝ) ∧
    ∀ ξ η : ℂ → Vec, (∀ z ≠ I, ξ z = η z) → l ξ = l η}
  have hb : addValues (FarFloer.Signs.carryBorder (frameMul (fullTurn e)) (frameMul Ψ) E.border)
      (axisValue e) = (E.withFullTurn e).border := by
    refine congrArg₂ (fun Q M => (⟨u, n + 2, fun j => frameMul (fullTurn e) (ψ j), Q, M⟩ :
      Border (ℂ → Vec) (ℂ → Vec))) (funext₂ fun ξ i => ?_) (Matrix.ext fun i j => ?_)
    · change Fin (n + 2) at i
      show Fin.append (fun i => q i fun z => (fullTurn e z).inverse (ξ z)) (axisValue e ξ) i =
        Fin.append (fun i ξ => q i fun z => (fullTurn e z).inverse (ξ z)) _ i ξ
      induction i using Fin.addCases with
      | left i => simp only [Fin.append_left]
      | right i =>
        simp only [Fin.append_right]
        fin_cases i <;> rfl
    · show addRows 2 0 i j = 0
      induction i using Fin.addCases <;> simp [addRows]
  rw [IsFramed, ← hb]
  refine (hasAddedSolutions_fullTurn e (F := F) (F' := (E.withFullTurn e).frame) (fun s v => rfl)
    r).isFraming (Q0 := Q0) (fun l hl => ⟨?_, ?_, fun u hu => hl.2 _ _ fun z hz => ?_⟩)
    (fun l => ?_) ⟨h.1, fun l => ⟨h.2.1 l, hE l⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · obtain ⟨N, z, l', -, hl'⟩ := mem_discForms_iff.1 hl.1
    exact ⟨fun ξ η => by simp [hl', Finset.sum_add_distrib], fun c ξ => by
      simp [hl', Finset.mul_sum]⟩
  · obtain ⟨N, z, l', hz, hl'⟩ := mem_discForms_iff.1 hl.1
    exact mem_discForms_iff.2 ⟨N, z, fun k => (l' k).comp ((Ψ (z k)).restrictScalars ℝ), hz,
      fun ξ => hl' _⟩
  · show Ψ z (fullTurn e z (u z)) = u z
    by_cases hz' : z ∈ upperHalf
    · exact (isInvertible_fullTurn e hz' hz).inverse_apply_self _
    · rw [hu.1 z fun h => hz' (puncturedHalf_elim0 ▸ h), map_zero, map_zero]
  · refine mem_discForms_iff.2 ⟨1, fun _ => I, fun _ => (![Complex.reCLM, Complex.imCLM] l).comp
      ((e.coord 1).toContinuousLinearMap.restrictScalars ℝ), fun _ => show 0 ≤ I.im by simp,
      fun ξ => ?_⟩
    fin_cases l <;> simp [axisValue]

/-- The completed capping operator of the source is framed. -/
theorem SourceCapping.isFramed_completed {E : CappingEnds} (S : SourceCapping E) :
    S.completed.IsFramed E.radial := by
  rw [SourceCapping.completed]
  cases E.hasFullTurn
  · exact S.isFramed
  · exact S.isFramed.withFullTurn S.axis rfl S.form_congr

end KnotContact

end
