/-
Solutions of the linearised equation of a disc that vanish on an open set.
-/
import Canon.Lemmas.FloerAnalysis.TR.UniqueContinuation
import Canon.Lemmas.KnotContact.HalfPlane.Solution
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SymmetrySolutions

/-!
# Unique continuation along discs

A solution of the linearised equation of a disc, with its added unknowns, is a solution of the
homogeneous equation off the punctures.  If it vanishes on an open set, it vanishes there.  Near a
puncture the sections decay, the variation that scales covectors does not, and the one that moves
the puncture grows.  So none of the unknowns occurs.

## Main results

* `KnotContact.eqOn_zero_of_dbarOperator_eq_zero`: the homogeneous equation.
* `KnotContact.IsDisc.eq_zero_of_eqOn`, `KnotContact.Cobordism.Disc.eq_zero_of_eqOn`: the linearised
  equations of discs.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- **Unique continuation** for solutions of the homogeneous equation. -/
theorem eqOn_zero_of_dbarOperator_eq_zero {k : ℕ} {x : Fin k → ℝ} {B : ℂ → Vec →L[ℝ] Vec}
    {η : ℂ → Vec} (hB : ContDiffOn ℝ ∞ B (puncturedHalf x))
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf x)) (h : dbarOperator x B η = 0) {O : Set ℂ}
    (hO : IsOpen O) (hne : (O ∩ upperHalf).Nonempty) (h0 : ∀ z ∈ O ∩ puncturedHalf x, η z = 0) :
    EqOn η 0 (puncturedHalf x) := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hsub : {z : ℂ | 0 < z.im} ⊆ puncturedHalf x := fun z (hz : 0 < z.im) =>
    ⟨hz.le, fun i hi => hz.ne' (by rw [hi, Complex.ofReal_im])⟩
  obtain ⟨z₀, hz₀, hz₀'⟩ : (O ∩ {z : ℂ | 0 < z.im}).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hne
    exact mem_closure_iff.1 (closure_upperOpen.symm ▸ hz') O hO hz
  let J : ℂ → Vec →L[ℝ] Vec := fun _ => (Complex.I • .id ℂ Vec : Vec →L[ℂ] Vec).restrictScalars ℝ
  have hη2 : ContDiffOn ℝ 2 η {z : ℂ | 0 < z.im} := contDiffOn_infty.1 (hη.mono hsub) 2
  have key := FloerAnalysis.eqOn_zero_of_dbar_le hU (convex_halfSpace_im_gt 0).isPreconnected
    (J := J) contDiffOn_const (fun z _ v => ?_) hη2 (fun z hz => ?_)
    hz₀' (mem_of_superset ((hO.inter hU).mem_nhds ⟨hz₀, hz₀'⟩) fun z hz => h0 z ⟨hz.1, hsub hz.2⟩)
  · intro z hz
    have h1 : ContinuousWithinAt η {z : ℂ | 0 < z.im} z := (hη.continuousOn z hz).mono hsub
    have : NeBot (𝓝[{z : ℂ | 0 < z.im}] z) := mem_closure_iff_nhdsWithin_neBot.1
      (closure_upperOpen.symm ▸ hz.1)
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun w hw => (key hw).symm))
  · change Complex.I • Complex.I • v = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  · have h1 : ContinuousAt B z := (hB.continuousOn.mono hsub).continuousAt (hU.mem_nhds hz)
    refine ⟨‖B z‖ + 1, ?_⟩
    filter_upwards [hU.mem_nhds hz, h1.norm.eventually_lt_const (lt_add_one _)] with w hw hB'
    have h2 := congrFun h w
    have h3 : upperHalf ∈ 𝓝 w := mem_of_superset (hU.mem_nhds hw) fun z hz => (hsub hz).1
    rw [dbarOperator, if_pos (hsub hw), fderivWithin_of_mem_nhds h3] at h2
    change ‖fderiv ℝ η w 1 + Complex.I • fderiv ℝ η w Complex.I‖ ≤ _
    rw [eq_neg_of_add_eq_zero_left h2, norm_neg]
    exact ((B w).le_opNorm _).trans (mul_le_mul_of_nonneg_right hB'.le (norm_nonneg _))

variable {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin k → ℝ} {u top : ℂ → Phase}
  {ends : Fin k → ℂ → Phase}

/-- **The variations at the punctures do not decay**: a section that decays at the punctures is not
a combination of them. -/
theorem IsDisc.eq_zero_of_sum_endVariation (hu : IsDisc L T.acs x u top ends)
    {κ : Fin k → ℝ} (hends : ∀ i, κ i ≠ 0 ∧ IsCylinderMap (ends i) (κ i) ∧
      ∃ (F : Phase → Vec →L[ℝ] Phase) (R : ℝ), IsInvariantFrame F ∧ ∀ w ∈ endStrip,
        R ≤ -1 * w.re → T.frame (u (x i + Complex.exp w)) = F (u (x i + Complex.exp w)))
    {ξ : ℂ → Vec} (hξ : ∀ i, IsExpDecaying (-1) fun w => ξ (x i + Complex.exp w))
    {v : Fin (k * 2) → ℝ}
    (h : ∀ z ∈ puncturedHalf x, ξ z + ∑ j, v j • T.endVariation x u j z = 0) : v = 0 := by
  have hx := hu.strictMono.injective
  have hr := FramedTarget.cutoffRadius_pos hx
  have hv (j : Fin (k * 2)) : v j = if (j.modNat : ℕ) = 0 then v (finProdFinEquiv (j.divNat, 0))
      else v (finProdFinEquiv (j.divNat, 1)) := by
    have h1 : finProdFinEquiv (j.divNat, j.modNat) = j := finProdFinEquiv.apply_symm_apply j
    conv_lhs => rw [← h1]
    generalize j.modNat = e
    fin_cases e <;> simp
  have hw (t : ℝ) : (-t : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  have ht : Tendsto (fun t : ℝ => (-t : ℂ)) atTop (Compactness.stripEnd (-1)) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp),
      tendsto_principal.2 (.of_forall hw)⟩
  have key (i : Fin k) : v (finProdFinEquiv (i, 0)) = 0 ∧ v (finProdFinEquiv (i, 1)) = 0 := by
    obtain ⟨hκ, hU, F, Q, hF, hFQ⟩ := hends i
    obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp (x i) (σ := -1) (by simp)
    set ρ : Vec := (F (ends i 0)).inverse (0, (ends i 0).2) with hρ
    have hi {y : Phase} (hy : y.2 ≠ 0) := isInvertible_of_bijective (hF.bijective y hy)
    have hρ0 : ρ ≠ 0 := fun h0 => by
      have h1 := (hi (hU.2.1 0)).inverse_apply_eq.1 h0
      rw [map_zero] at h1
      exact hU.2.1 0 (congrArg Prod.snd h1)
    set z : ℝ → ℂ := fun t => x i + Complex.exp (-t) with hz
    have hR' : ∀ᶠ t : ℝ in atTop, z t ∈ puncturedHalf x ∧ T.frame (u (z t)) = F (u (z t)) := by
      filter_upwards [eventually_ge_atTop R, eventually_ge_atTop Q] with t h1 h2
      exact ⟨hR _ (hw t) (by simpa using h1), hFQ _ (hw t) (by simpa using h2)⟩
    have hlim (b c : ℝ) : Tendsto (fun t => (b * Real.exp (-t)) • T.translationField x u (z t) +
        c • T.radialField x u (z t)) atTop (𝓝 ((b * κ i + c) • ρ)) := by
      have h1 := (hF.isExpDecaying_velocity hU (.inr rfl) hus (hu.asymptotic i) b c
        (isExpDecaying_zero (-1)) contDiffOn_const).tendsto.1.comp ht
      refine (tendsto_sub_nhds_zero_iff.1 (h1.congr' ?_))
      filter_upwards [hR'] with t h2
      have h3 : Complex.exp (-t) * (b + 0) = (b * Real.exp (-t)) • (1 : ℂ) := by
        simp [mul_comm]
      simp only [Function.comp_apply]
      rw [h3, FramedTarget.translationField, FramedTarget.radialField, FramedTarget.field,
        FramedTarget.field, if_pos h2.1, if_pos h2.1, h2.2, map_smul, map_add, map_smul, map_smul]
      simp [hρ, hz]
    have h0 : ∀ᶠ t in atTop, ξ (z t) + (v (finProdFinEquiv (i, 0)) • T.radialField x u (z t) +
        v (finProdFinEquiv (i, 1)) • T.translationField x u (z t)) = 0 := by
      filter_upwards [hR', eventually_ge_atTop (-Real.log (FramedTarget.cutoffRadius x))]
        with t h1 h2
      have h3 : ‖z t - x i‖ ≤ FramedTarget.cutoffRadius x := by
        rw [hz, add_sub_cancel_left, Complex.norm_exp, ← Real.le_log_iff_exp_le hr]
        simpa using neg_le.1 h2
      rw [← h _ h1.1, ← FramedTarget.sum_endVariation hx (fun i => v (finProdFinEquiv (i, 0)))
        (fun i => v (finProdFinEquiv (i, 1))) h3]
      simp only [← hv]
    have hξ0 : Tendsto (fun t => ξ (z t)) atTop (𝓝 0) := (hξ i).tendsto.1.comp ht
    set a := v (finProdFinEquiv (i, 0))
    set b := v (finProdFinEquiv (i, 1))
    have hrad : Tendsto (fun t => T.radialField x u (z t)) atTop (𝓝 ρ) := by
      simpa using hlim 0 1
    have hb : b = 0 := by
      have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.smul (hξ0.add (hrad.const_smul a))).neg
      rw [zero_smul, neg_zero] at h1
      have h2 := tendsto_nhds_unique (hlim b 0) (h1.congr' (h0.mono fun t h2 => ?_))
      · simpa [hκ, hρ0] using h2
      · rw [← add_assoc] at h2
        rw [eq_neg_of_add_eq_zero_left h2]
        module
    refine ⟨?_, hb⟩
    have h1 := tendsto_nhds_unique (hξ0.add (hrad.const_smul a))
      ((tendsto_const_nhds (x := (0 : Vec))).congr' (h0.mono fun t h2 => ?_))
    · simpa [hρ0] using h1
    · rw [hb, zero_smul, add_zero] at h2
      exact h2.symm
  exact funext fun j => by rw [hv, (key _).1, (key _).2, ite_self, Pi.zero_apply]

/-- **Unique continuation** for the linearised equation of a disc whose frames are invariant near
the punctures. -/
theorem IsDisc.eq_zero_of_eqOn_of_isInvariantFrame (hu : IsDisc L T.acs x u top ends)
    (hT : T.IsComplex) {κ : Fin k → ℝ} (hends : ∀ i, κ i ≠ 0 ∧ IsCylinderMap (ends i) (κ i) ∧
      ∃ (F : Phase → Vec →L[ℝ] Phase) (R : ℝ), IsInvariantFrame F ∧ ∀ w ∈ endStrip,
        R ≤ -1 * w.re → T.frame (u (x i + Complex.exp w)) = F (u (x i + Complex.exp w)))
    {O : Set ℂ} (hO : IsOpen O) (hne : (O ∩ upperHalf).Nonempty)
    (hfar : ∀ z ∈ O, ∀ i, 2 * FramedTarget.cutoffRadius x < ‖z - x i‖) {ξ : ℂ → Vec} {r : Vec}
    (hξ : ξ ∈ (T.problem x u r).sections) {v : Fin (k * 2) → ℝ}
    (h : dbarOperator x (T.potential u) ξ + ∑ j, v j • (T.problem x u r).image j = 0)
    (h0 : ∀ z ∈ O ∩ upperHalf, ξ z = 0) : ξ = 0 ∧ v = 0 := by
  obtain ⟨hS, hS'⟩ := dbarOperator_sum (B := T.potential u) (s := Finset.univ)
    (fun j => hu.contDiffOn_endVariation hT j) v
  have h1 : EqOn (ξ + ∑ j, v j • T.endVariation x u j) 0 (puncturedHalf x) := by
    refine eqOn_zero_of_dbarOperator_eq_zero
      (hT.contDiffOn_potential hu.contDiffOn hu.fibre_ne_zero) (hξ.2.1.add hS)
      ((dbarOperator_add hξ.2.1 hS).trans ((congrArg _ hS').trans h)) hO hne fun z hz => ?_
    rw [Pi.add_apply, h0 z ⟨hz.1, hz.2.1⟩, zero_add, Finset.sum_apply]
    exact Finset.sum_eq_zero fun j _ => (congrArg (v j • ·) (FramedTarget.endVariation_eq_zero
      hu.strictMono.injective (hfar z hz.1 _).le)).trans (smul_zero _)
  have hv : v = 0 := hu.eq_zero_of_sum_endVariation hends hξ.2.2.2.1 fun z hz => by
    simpa [Finset.sum_apply] using h1 hz
  refine ⟨funext fun z => ?_, hv⟩
  by_cases hz : z ∈ puncturedHalf x
  · simpa [hv] using h1 hz
  · exact hξ.1 z hz

/-- **Unique continuation for discs.**  No solution of the linearised equation of a disc vanishes on
an open set away from the cut-offs. -/
theorem IsDisc.eq_zero_of_eqOn {K : SpaceKnot} {p : Space} {top : LinkChord K p}
    {c : Fin k → LinkChord K p} {b : Fin k → Bool} (hT : T.frame = complexFrame T.acs)
    (hJ : IsCylindrical T.acs)
    (hu : IsDisc L T.acs x u (top.cylinder false) fun i => (c i).cylinder (b i)) {O : Set ℂ}
    (hO : IsOpen O) (hne : (O ∩ upperHalf).Nonempty)
    (hfar : ∀ z ∈ O, ∀ i, 2 * FramedTarget.cutoffRadius x < ‖z - x i‖) {ξ : ℂ → Vec}
    (hξ : ξ ∈ (T.problem x u (top.radial T.acs)).sections) {v : Fin (k * 2) → ℝ}
    (h : dbarOperator x (T.potential u) ξ + ∑ j, v j • (T.problem x u 0).image j = 0)
    (h0 : ∀ z ∈ O ∩ upperHalf, ξ z = 0) : ξ = 0 ∧ v = 0 :=
  have hF := (isComplex_linkTarget (K := K) (p := p) hJ)
  hu.eq_zero_of_eqOn_of_isInvariantFrame (hF.congr rfl hT) (fun i => ⟨(c i).growth_ne_zero (b i),
    (c i).isCylinderMap _, _, 0, hF.isInvariantFrame (isInvariant_linkTarget hJ), fun _ _ _ =>
      congrFun hT _⟩) hO hne hfar hξ h h0

/-- **Unique continuation for discs of cobordisms.**  No solution of the linearised equation of a
disc of a cobordism vanishes on an open set away from the cut-offs. -/
theorem Cobordism.Disc.eq_zero_of_eqOn {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc)
    (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁) {O : Set ℂ}
    (hO : IsOpen O) (hne : (O ∩ upperHalf).Nonempty)
    (hfar : ∀ z ∈ O, ∀ i, 2 * FramedTarget.cutoffRadius D.puncture < ‖z - D.puncture i‖)
    {ξ : ℂ → Vec} (hξ : ξ ∈ D.problem.sections) {v : Fin (D.arity * 2) → ℝ}
    (h : D.problem.operator ξ + ∑ j, v j • D.problem.image j = 0)
    (h0 : ∀ z ∈ O ∩ upperHalf, ξ z = 0) : ξ = 0 ∧ v = 0 :=
  D.isDisc.eq_zero_of_eqOn_of_isInvariantFrame (T := C.target) (C.isComplex_target hC)
    (D.exists_isInvariantFrame hJ₀ hJ₁) hO hne hfar hξ h h0

end KnotContact

end
