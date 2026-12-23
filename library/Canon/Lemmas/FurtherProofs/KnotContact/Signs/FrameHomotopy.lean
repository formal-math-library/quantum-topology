/-
Framed problems with one end, moved into the frame of the operator at the end.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignRule

/-!
# Moving problems into the frame at the end

A change of frame of the half plane that is the identity far out is moved upwards until it is the
identity.  So a framed problem is joined to one that has the boundary condition of the operator at
its end.

## Main results

* `KnotContact.EndProblem.IsComparable.exists_family`: the family of problems.
-/

open Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A change of frame of the half plane that is the identity far out is moved upwards until it is
the identity. -/
theorem exists_frame_family {Φ : ℂ → Vec →L[ℂ] Vec} (hΦ : ContDiffOn ℝ ∞ Φ upperHalf)
    (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z)) (hfar : IsIdFarOut Φ) :
    ∃ (Θ : ℝ → ℂ → Vec →L[ℂ] Vec) (ρ : ℝ),
      ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => Θ x.1 x.2) (univ ×ˢ upperHalf) ∧
      (∀ t, ∀ z ∈ upperHalf, Function.Bijective (Θ t z)) ∧
      (∀ t, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → Θ t z = .id ℂ Vec) ∧
      Θ 0 = Φ ∧ ∀ z ∈ upperHalf, Θ 1 z = .id ℂ Vec := by
  obtain ⟨ρ, hρ⟩ := hfar
  have hρ0 : 0 ≤ |ρ| := abs_nonneg ρ
  let σ : ℝ → ℂ → ℂ := fun t z => z + (|ρ| * Real.smoothTransition t : ℝ) * Complex.I
  have hσ (t : ℝ) (z : ℂ) :
      (σ t z).re = z.re ∧ (σ t z).im = z.im + |ρ| * Real.smoothTransition t := by simp [σ]
  have hσz (t : ℝ) {z : ℂ} (hz : z ∈ upperHalf) : σ t z ∈ upperHalf ∧ ‖z‖ ≤ ‖σ t z‖ := by
    have h : 0 ≤ |ρ| * Real.smoothTransition t := mul_nonneg hρ0 (Real.smoothTransition.nonneg t)
    have hz' : 0 ≤ z.im := hz
    refine ⟨(add_nonneg hz' h).trans_eq (hσ t z).2.symm,
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, (hσ t z).1,
      (hσ t z).2]
    nlinarith
  have hσs : ContDiff ℝ ∞ fun x : ℝ × ℂ => σ x.1 x.2 :=
    contDiff_snd.add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp contDiff_fst))).mul contDiff_const)
  refine ⟨fun t z => Φ (σ t z), ρ, hΦ.comp hσs.contDiffOn fun x hx => (hσz x.1 hx.2).1,
    fun t z hz => hb _ (hσz t hz).1, fun t z hz h => hρ _ (hσz t hz).1 (h.trans (hσz t hz).2),
    funext fun z => by simp [σ], fun z hz => hρ _ (hσz 1 hz).1 ?_⟩
  refine (le_abs_self ρ).trans (le_trans ?_ (Complex.abs_im_le_norm _))
  have hz' : 0 ≤ z.im := hz
  rw [(hσ 1 z).2, Real.smoothTransition.one, mul_one]
  exact (le_add_of_nonneg_left hz').trans (le_abs_self _)

/-- The problems of a family are the operator at the end far out. -/
theorem EndFamily.isOver {top : EndOperator} (Z : EndFamily top) (t : ℝ) : (Z.at t).IsOver top :=
  ⟨Z.contDiff_frame.comp (contDiff_const.prodMk contDiff_id), Z.totallyReal t,
    Z.contDiffOn_potential.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hz => ⟨mem_univ _, hz⟩, Z.radius, Z.frame_far t, Z.potential_far t⟩

/-- **Frames.**  A comparable problem is joined by comparable ones to a problem with the boundary
condition of the operator at its end. -/
theorem EndProblem.IsComparable.exists_family {P : EndProblem} {top : EndOperator} {r : Vec}
    (htop : top.IsFramed r) (hP : P.IsComparable top r) : ∃ Z : EndFamily top,
      (∀ t, (Z.at t).IsComparable top r) ∧ Z.at 0 = P ∧ (Z.at 1).frame = top.frame := by
  classical
  obtain ⟨Φ, hΦ⟩ := hP.exists_gauge
  obtain ⟨Θ, ρ₀, hΘ, hΘb, hΘfar, hΘ0, hΘ1⟩ := exists_frame_family hΦ.1 hΦ.2.1 hΦ.2.2.1
  obtain ⟨ρ₁, h₁⟩ := hΦ.2.2.1
  obtain ⟨ρ₂, h₂⟩ := hP.isOver.eq_top
  obtain ⟨ρ₃, h₃⟩ := hP.image_far
  obtain ⟨ρ, hρ₀, hρ₁, hρ₂, hρ₃⟩ : ∃ ρ : ℝ, ρ₀ ≤ ρ ∧ ρ₁ ≤ ρ ∧ ρ₂ ≤ ρ ∧ ρ₃ ≤ ρ :=
    ⟨max ρ₀ (max ρ₁ (max ρ₂ ρ₃)), by simp, by simp, by simp, by simp⟩
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ upperHalf := fun s => (Complex.ofReal_im s).ge
  let Ψ : ℝ → ℂ → Vec →L[ℂ] Vec := fun t z => (Φ z).comp (Θ t z).inverse
  have hΨ : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => Ψ x.1 x.2) (univ ×ˢ upperHalf) :=
    contDiffOn_comp (hΦ.1.comp contDiff_snd.contDiffOn fun _ h => h.2)
      (contDiffOn_frame_inverse hΘ fun x hx => hΘb x.1 x.2 hx.2)
  have hΨb : ∀ t, ∀ z ∈ upperHalf, Function.Bijective (Ψ t z) := fun t z hz =>
    (hΦ.2.1 z hz).comp (isInvertible_of_bijective (hΘb t z hz)).inverse.bijective
  have hΨfar : ∀ t, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → Ψ t z = .id ℂ Vec := fun t z hz h => by
    simp only [Ψ, hΘfar t z hz (hρ₀.trans h), h₁ z hz (hρ₁.trans h),
      ContinuousLinearMap.inverse_id, ContinuousLinearMap.comp_id]
  let F : ℝ → ℝ → (Fin 3 → ℝ) →L[ℝ] Vec := fun t s =>
    ((Θ t s).restrictScalars ℝ).comp (top.frame s)
  have hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 x.2 := by
    have h : ContDiff ℝ ∞ fun x : ℝ × ℝ => Θ x.1 x.2 :=
      hΘ.comp_contDiff (contDiff_fst.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_snd))
        fun x => ⟨mem_univ _, hreal x.2⟩
    exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp h).clm_comp
      (htop.1.comp contDiff_snd)
  have hpot : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => gaugePotential (Ψ x.1) P.potential x.2)
      (univ ×ˢ upperHalf) := contDiffOn_gaugePotential (B := fun _ => P.potential) hΨ hΨb
        (hP.isOver.contDiffOn_potential.comp contDiff_snd.contDiffOn fun _ h => h.2)
  let Z : EndFamily top :=
    { unknowns := P.unknowns
      equations := P.equations
      frame := F
      potential := fun t z =>
        if z ∈ upperHalf then gaugePotential (Ψ t) P.potential z else P.potential z
      image := fun t j z => (Ψ t z).inverse (P.image j z)
      form := fun t i ξ => P.form i fun z => Ψ t z (ξ z)
      radius := ρ + 1
      contDiff_frame := hF
      totallyReal := fun t s => (htop.2.1 s).map' (Θ t s).toLinearMap
        (LinearMap.ker_eq_bot.2 (hΘb t s (hreal s)).1)
      contDiffOn_potential := hpot.congr fun x hx => if_pos hx.2
      continuousOn_image := fun j => (contDiffOn_frame_inverse hΨ fun x hx =>
        hΨb x.1 x.2 hx.2).continuousOn.clm_apply ((puncturedHalf_elim0 ▸
          (hP.isFramed.1 j).2.1).continuousOn.comp continuousOn_snd fun _ h => h.2)
      isContinuousForm := fun i =>
        (isContinuousForm_const (hP.isFramed.2.1 i)).comp_frame hΨ.continuousOn
      frame_far := fun t s hs => by
        have h : Θ t s = .id ℂ Vec := hΘfar t s (hreal s) (by
          rw [Complex.norm_real, Real.norm_eq_abs]
          linarith)
        simp only [F, h]
        rfl
      potential_far := fun t z hz h => by
        rw [if_pos hz, gaugePotential_of_eventuallyEq hz, h₂.2 z hz (by linarith)]
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (continuous_norm.continuousAt.eventually_const_lt (show ρ < ‖z‖ by linarith))]
          with w hw hw'
        exact hΨfar t w hw hw'.le
      image_far := fun t j z hz h => by rw [h₃ j z hz (by linarith), map_zero] }
  have hslice {Φ : ℝ → ℂ → Vec →L[ℂ] Vec} (t : ℝ)
      (hΦ : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => Φ x.1 x.2) (univ ×ˢ upperHalf)) :
      ContDiffOn ℝ ∞ (Φ t) upperHalf :=
    hΦ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz => ⟨mem_univ _, hz⟩
  refine ⟨Z, fun t => ⟨Z.isOver t, ?_, ⟨Θ t, hslice t hΘ, hΘb t, ⟨ρ₀, hΘfar t⟩, fun _ _ => rfl⟩,
    Z.radius, Z.image_far t⟩, ?_, ?_⟩
  · let top' : EndOperator := ⟨F t, top.2⟩
    have hg : P.IsGauge top' (Ψ t) := ⟨hslice t hΨ, hΨb t, ⟨ρ, hΨfar t⟩, fun s v =>
      (hΦ.2.2.2 s v).trans (congrArg (Φ s)
        ((isInvertible_of_bijective (hΘb t s (hreal s))).inverse_apply_self _).symm)⟩
    have h := hP.isFramed.gauge hg
    rw [← dbarOperator_eq_of_forall (B := (Z.at t).potential) fun z hz => if_pos hz] at h
    exact h
  · have hΨ0 : ∀ z ∈ upperHalf, Ψ 0 z = .id ℂ Vec := fun z hz => by
      simp only [Ψ, hΘ0]
      exact (isInvertible_of_bijective (hΦ.2.1 z hz)).self_comp_inverse
    have key : ∀ {F B ψ q}, F = P.frame → B = P.potential → ψ = P.image → q = P.form →
        (⟨F, B, P.unknowns, ψ, P.equations, q⟩ : EndProblem) = P := by
      rintro _ _ _ _ rfl rfl rfl rfl
      rfl
    refine key (funext fun s => ContinuousLinearMap.ext fun v => ?_) (funext fun z => ?_)
      (funext₂ fun j z => ?_) (funext₂ fun i ξ => ?_)
    · rw [hΦ.2.2.2, ← hΘ0]
      rfl
    · change (if z ∈ upperHalf then gaugePotential (Ψ 0) P.potential z else P.potential z) = _
      split_ifs with hz
      · exact gaugePotential_of_eventuallyEq hz (eventually_mem_nhdsWithin.mono hΨ0)
      · rfl
    · change (Ψ 0 z).inverse (P.image j z) = P.image j z
      by_cases hz : z ∈ upperHalf
      · rw [hΨ0 z hz, ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply]
      · have h : P.image j z = 0 := (hP.isFramed.1 j).1 z fun hz' => hz hz'.1
        rw [h, map_zero]
    · obtain ⟨N, z, l, hz, hq⟩ := mem_discForms_iff.1 (hP.isFramed.2.1 i)
      refine (hq _).trans ((Finset.sum_congr rfl fun k _ => ?_).trans (hq ξ).symm)
      rw [hΨ0 _ (hz k), ContinuousLinearMap.id_apply]
  · refine funext fun s => ContinuousLinearMap.ext fun v => ?_
    change Θ 1 s (top.frame s v) = top.frame s v
    rw [hΘ1 _ (hreal s), ContinuousLinearMap.id_apply]

end KnotContact

end
