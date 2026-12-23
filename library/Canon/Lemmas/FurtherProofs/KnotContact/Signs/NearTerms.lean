/-
The linearised equations of near curves are near.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Join
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ZeroTerm
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TameTarget

/-!
# Near curves have near linear problems

The coefficients of the linearised equation at a map are functions of its values and derivatives,
and for a tame target they do not see the scale of covectors that are short, or long.  So they are
uniformly continuous in the cylindrical metric.

## Main results

* `KnotContact.FramedTarget.IsTame.exists_potential_sub_le`: terms of order zero and boundary
  conditions.
* `KnotContact.FramedTarget.IsTame.exists_inverse_sub_le`: velocities of symmetries.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.FramedTarget

open Compactness (IsCurve fibreScaling gradientSize)
open Gluing (jetDist)

/-- The multiplication of covectors by `c`, for points and for derivatives. -/
private def scaleJet (c : ℝ) (a : Phase × (ℂ →L[ℝ] Phase)) : Phase × (ℂ →L[ℝ] Phase) :=
  (fibreScaling c a.1, (fibreScaling c).comp a.2)

/-- Covectors of length `a` and `c * a` are both short, or both long. -/
private def IsFar (ρ c a : ℝ) : Prop :=
  a < ρ ∧ c * a < ρ ∨ ρ⁻¹ < a ∧ ρ⁻¹ < c * a

private theorem continuous_scaleJet :
    Continuous fun p : ℝ × Phase × (ℂ →L[ℝ] Phase) => scaleJet p.1 p.2 := by
  have h : Continuous fibreScaling := continuous_clm_apply.2 fun x =>
    (continuous_const (y := x.1)).prodMk (continuous_id.smul (continuous_const (y := x.2)))
  exact ((h.comp continuous_fst).clm_apply continuous_snd.fst).prodMk
    ((h.comp continuous_fst).clm_comp continuous_snd.snd)

private theorem scaleJet_scaleJet (c d : ℝ) (a : Phase × (ℂ →L[ℝ] Phase)) :
    scaleJet c (scaleJet d a) = scaleJet (c * d) a := by
  have h (x : Phase) : fibreScaling c (fibreScaling d x) = fibreScaling (c * d) x :=
    Prod.ext rfl (smul_smul c d x.2)
  exact Prod.ext (h _) (ContinuousLinearMap.ext fun v => h _)

private theorem scaleJet_one (a : Phase × (ℂ →L[ℝ] Phase)) : scaleJet 1 a = a := by
  have h (x : Phase) : fibreScaling 1 x = x := Prod.ext rfl (one_smul ℝ x.2)
  exact Prod.ext (h _) (ContinuousLinearMap.ext fun v => h _)

/-- **Functions that do not see the scale** of short covectors and of long ones are uniformly
continuous at the scale. -/
private theorem exists_norm_sub_le {F : Type*} [NormedAddCommGroup F]
    {G : Phase × (ℂ →L[ℝ] Phase) → F} (hG : ContinuousOn G {a | a.1.2 ≠ 0}) {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ (c : ℝ) (a : Phase × (ℂ →L[ℝ] Phase)), 0 < c → a.1.2 ≠ 0 → IsFar ρ c ‖a.1.2‖ →
      G (scaleJet c a) = G a) (R C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (r : ℝ) (u u' : ℂ → Phase) (z : ℂ), 0 < r → (u z).2 ≠ 0 → ‖(u z).1‖ ≤ R →
      r * gradientSize upperHalf u z ≤ C → jetDist r u u' z ≤ ε →
        ‖G (u' z, r • fderivWithin ℝ u' upperHalf z) - G (u z, r • fderivWithin ℝ u upperHalf z)‖ ≤
          η := by
  set K : Set (Phase × (ℂ →L[ℝ] Phase)) := (closedBall 0 R ×ˢ sphere 0 1) ×ˢ closedBall 0 C
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).prod (isCompact_closedBall _ _)
  have ho : IsOpen {a : Phase × (ℂ →L[ℝ] Phase) | a.1.2 ≠ 0} :=
    isOpen_ne_fun continuous_fst.snd continuous_const
  have hpos : 0 < min (ρ / 4) (4 / ρ) := by positivity
  have hc : ∀ p ∈ uIcc (ρ / 4) (4 / ρ) ×ˢ K, ContinuousAt (fun p => G (scaleJet p.1 p.2)) p := by
    rintro ⟨t, a⟩ ⟨ht, ⟨-, ha⟩, -⟩
    have h1 : a.1.2 ≠ 0 := ne_zero_of_mem_unit_sphere (⟨_, ha⟩ : sphere (0 : Space) 1)
    exact (hG.continuousAt (ho.mem_nhds (smul_ne_zero (hpos.trans_le ht.1).ne' h1))).comp
      continuous_scaleJet.continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := mem_uniformity_dist.1
    ((isCompact_uIcc.prod hK).uniformContinuousAt_of_continuousAt _ hc (dist_mem_uniformity hη))
  refine ⟨min (δ / 2) (1 / 2), by positivity, fun r u u' z hr h0 hR hC hε => ?_⟩
  set N := ‖(u z).2‖
  have hN : 0 < N := norm_pos_iff.2 h0
  set a : Phase × (ℂ →L[ℝ] Phase) := (u z, r • fderivWithin ℝ u upperHalf z)
  set a' : Phase × (ℂ →L[ℝ] Phase) := (u' z, r • fderivWithin ℝ u' upperHalf z)
  -- a scale at which the covectors are neither short nor long
  obtain ⟨t, ht, hGt⟩ : ∃ t ∈ uIcc (ρ / 4) (4 / ρ), ∀ a : Phase × (ℂ →L[ℝ] Phase),
      N / 2 ≤ ‖a.1.2‖ → ‖a.1.2‖ ≤ 3 / 2 * N → G (scaleJet t (scaleJet N⁻¹ a)) = G a := by
    have h1 (t : ℝ) (ht : 0 < t) (h2 : ∀ m, N / 2 ≤ m → m ≤ 3 / 2 * N → IsFar ρ (t * N⁻¹) m)
        (a : Phase × (ℂ →L[ℝ] Phase)) (h3 : N / 2 ≤ ‖a.1.2‖) (h4 : ‖a.1.2‖ ≤ 3 / 2 * N) :
        G (scaleJet t (scaleJet N⁻¹ a)) = G a := by
      rw [scaleJet_scaleJet]
      exact h _ _ (by positivity) (norm_pos_iff.1 ((half_pos hN).trans_le h3)) (h2 _ h3 h4)
    have hρ' : 4 / ρ = 4 * ρ⁻¹ := div_eq_mul_inv _ _
    have hρ0 : 0 < ρ⁻¹ := inv_pos.2 hρ
    rcases lt_or_ge N (ρ / 4) with hN1 | hN1
    · refine ⟨ρ / 4, left_mem_uIcc, h1 _ (by positivity) fun m h2 h3 => .inl ⟨by linarith, ?_⟩⟩
      have h4 : N⁻¹ * m ≤ 3 / 2 := (inv_mul_le_iff₀ hN).2 (by linarith)
      nlinarith
    · rcases lt_or_ge (4 / ρ) N with hN2 | hN2
      · refine ⟨4 / ρ, right_mem_uIcc, h1 _ (by positivity) fun m h2 h3 => .inr ⟨by linarith, ?_⟩⟩
        have h4 : 1 / 2 ≤ N⁻¹ * m := (le_inv_mul_iff₀ hN).2 (by linarith)
        rw [hρ']
        nlinarith
      · refine ⟨N, Icc_subset_uIcc ⟨hN1, hN2⟩, fun a _ _ => ?_⟩
        rw [scaleJet_scaleJet, mul_inv_cancel₀ hN.ne', scaleJet_one]
  have h1 := (Gluing.norm_fibreScaling_le_jetDist hr.le h0).trans hε
  have h2 : dist (scaleJet N⁻¹ a) (scaleJet N⁻¹ a') ≤ min (δ / 2) (1 / 2) := by
    rw [dist_comm]
    refine max_le ?_ ?_
    · rw [dist_eq_norm]
      exact (le_add_of_nonneg_right (by positivity)).trans h1
    · have h5 : (fibreScaling N⁻¹).comp a'.2 - (fibreScaling N⁻¹).comp a.2 =
          r • ((fibreScaling N⁻¹).comp (fderivWithin ℝ u' upperHalf z) -
            (fibreScaling N⁻¹).comp (fderivWithin ℝ u upperHalf z)) := by
        ext v : 1
        simp [a, a', smul_sub]
      change dist ((fibreScaling N⁻¹).comp a'.2) ((fibreScaling N⁻¹).comp a.2) ≤ _
      rw [dist_eq_norm, h5, norm_smul, Real.norm_of_nonneg hr.le]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans h1
  have h3 : scaleJet N⁻¹ a ∈ K := by
    refine ⟨⟨mem_closedBall_zero_iff.2 hR, mem_sphere_zero_iff_norm.2 ?_⟩,
      mem_closedBall_zero_iff.2 (le_trans ?_ hC)⟩
    · change ‖N⁻¹ • (u z).2‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
    · have h5 : (scaleJet N⁻¹ a).2 = r • ((ContinuousLinearMap.fst ℝ Space Space).comp
          (fderivWithin ℝ u upperHalf z)).prod (N⁻¹ • (ContinuousLinearMap.snd ℝ Space Space).comp
            (fderivWithin ℝ u upperHalf z)) := by
        ext v : 1
        exact Prod.ext rfl (smul_comm N⁻¹ r _)
      rw [h5, norm_smul, Real.norm_of_nonneg hr.le, ContinuousLinearMap.opNorm_prod]
      refine mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (by positivity)) ?_) hr.le
      rw [norm_smul, norm_inv, norm_norm]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have h4 : |‖a'.1.2‖ - N| ≤ N / 2 := by
    refine (abs_norm_sub_norm_le (u' z).2 (u z).2).trans ?_
    have h5 : ‖N⁻¹ • (u' z).2 - N⁻¹ • (u z).2‖ ≤ 1 / 2 :=
      (le_max_right _ _).trans ((le_add_of_nonneg_right (by positivity)).trans
        (h1.trans (min_le_right _ _)))
    rw [← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hN] at h5
    linarith
  rw [abs_le] at h4
  rw [← hGt a (by linarith) (by linarith), ← hGt a' (by linarith) (by linarith), ← dist_eq_norm,
    dist_comm]
  refine (@hδ' (t, scaleJet N⁻¹ a) (t, scaleJet N⁻¹ a') ?_ ⟨ht, h3⟩).le
  rw [Prod.dist_eq, dist_self]
  exact max_lt hδ ((h2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))

private theorem eventually_isFar {ρ c : ℝ} {x : Phase} (h : IsFar ρ c ‖x.2‖) :
    ∀ᶠ y : Phase in 𝓝 x, IsFar ρ c ‖y.2‖ := by
  have h1 : Tendsto (fun y : Phase => ‖y.2‖) (𝓝 x) (𝓝 ‖x.2‖) := continuous_snd.norm.tendsto x
  rcases h with h | h
  · filter_upwards [h1.eventually_lt_const h.1, (h1.const_mul c).eventually_lt_const h.2]
      with y h2 h3 using .inl ⟨h2, h3⟩
  · filter_upwards [h1.eventually_const_lt h.1, (h1.const_mul c).eventually_const_lt h.2]
      with y h2 h3 using .inr ⟨h2, h3⟩

variable {T : FramedTarget} {L : Set Phase}

/-- The inverse of a frame that is invariant at a point. -/
private theorem inverse_scale (hT : T.IsComplex) {c : ℝ} (hc : 0 < c) {y : Phase} (hy : y.2 ≠ 0)
    (h : ∀ ζ, T.frame (scaleFibre c y) ζ = scaleFibre c (T.frame y ζ)) (v : Phase) :
    (T.frame (scaleFibre c y)).inverse (scaleFibre c v) = (T.frame y).inverse v :=
  (hT.isInvertible (smul_ne_zero hc.ne' hy)).inverse_apply_eq.2 <| by
    rw [h, (hT.isInvertible hy).self_apply_inverse]

namespace IsTame

/-- **Near curves have near linear problems.**  The terms of order zero and the boundary conditions
of the linearised equations of two curves with near derivatives are near, at the scale `r`. -/
theorem exists_potential_sub_le (hT : T.IsTame L) (R C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (r : ℝ) (u u' : ℂ → Phase) (D : Set ℂ), 0 < r → IsCurve T.acs L upperHalf D u →
      IsCurve T.acs L upperHalf D u' → ∀ z ∈ D ∩ upperHalf, ‖(u z).1‖ ≤ R →
        r * gradientSize upperHalf u z ≤ C → jetDist r u u' z ≤ ε →
          r * ‖T.potential u' z - T.potential u z‖ ≤ η ∧ ∀ s : ℝ, z = s →
            ‖T.boundaryFrame u' s - T.boundaryFrame u s‖ ≤ η ∧
              r * ‖deriv (T.boundaryFrame u') s - deriv (T.boundaryFrame u) s‖ ≤ η := by
  obtain ⟨B, hB, hBL, ρ, hρ, hi⟩ := hT.exists_boundary
  have ho : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  -- the term of order zero
  obtain ⟨ε₀, hε₀, h₀⟩ := exists_norm_sub_le
    (G := fun a => T.zeroTerm a.1 a.2 (a.2 Complex.I)) (hT.contDiffOn_zeroTerm
      contDiff_fst.contDiffOn (fun a ha => ha) contDiff_snd.contDiffOn
        (contDiff_snd.clm_apply contDiff_const).contDiffOn).continuousOn hρ (fun c a hc ha h => by
      have h1 := (eventually_isFar h).and (ho.mem_nhds ha)
      exact hT.zeroTerm_scale_of_eventually hc ha (h1.mono fun x hx => (hi c x hc hx.2 hx.1).1)
        (h1.mono fun x hx => (hi c x hc hx.2 hx.1).2.1) a.2 (a.2 Complex.I)) R C hη
  -- the boundary condition
  set H : Phase → (Fin 3 → ℝ) →L[ℝ] Vec := fun y => (T.frame y).inverse.comp (B y)
  have hH : ContDiffOn ℝ ∞ H {x | x.2 ≠ 0} :=
    (hT.contDiffOn_inverse contDiffOn_id fun _ hz => hz).clm_comp hB
  have hHs {c : ℝ} {y : Phase} (hc : 0 < c) (hy : y.2 ≠ 0) (h : IsFar ρ c ‖y.2‖) :
      H (fibreScaling c y) = H y := ContinuousLinearMap.ext fun e => by
    obtain ⟨-, h1, h2⟩ := hi c y hc hy h
    exact (congrArg _ (h2 e)).trans (inverse_scale hT.toIsComplex hc hy h1 _)
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_norm_sub_le (G := fun a => H a.1)
    (hH.continuousOn.comp continuous_fst.continuousOn fun a ha => ha) hρ
      (fun c a hc ha h => hHs hc ha h) R C hη
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_norm_sub_le (G := fun a => fderiv ℝ H a.1 (a.2 1))
    (((hH.continuousOn_fderiv_of_isOpen ho (by simp)).comp continuous_fst.continuousOn
      fun a ha => ha).clm_apply (continuous_snd.clm_apply continuous_const).continuousOn) hρ
      (fun c a hc ha h => by
        have h1 : HasFDerivAt (fun x => H (fibreScaling c x)) _ a.1 :=
          HasFDerivAt.comp (g := H) a.1 ((hH.contDiffAt (ho.mem_nhds
            (smul_ne_zero hc.ne' ha))).differentiableAt (by simp)).hasFDerivAt
              (fibreScaling c).hasFDerivAt
        have h2 := (((hH.contDiffAt (ho.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
          ).congr_of_eventuallyEq (((eventually_isFar h).and (ho.mem_nhds ha)).mono fun x hx =>
            hHs hc hx.2 hx.1)
        exact DFunLike.congr_fun (h1.unique h2) (a.2 1)) R C hη
  refine ⟨min ε₀ (min ε₁ ε₂), by positivity, fun r u u' D hr hu hu' z hz hR hC hε => ?_⟩
  have hd {v : ℂ → Phase} (hv : IsCurve T.acs L upperHalf D v) :
      DifferentiableWithinAt ℝ v upperHalf z :=
    ((hv.contDiffOn z hz).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hv.isOpen.mem_nhds hz.1)) self_mem_nhdsWithin)
  have hS : UniqueDiffWithinAt ℝ upperHalf z := uniqueDiffWithinAt_upper hz.2
  have h0 := hu.mapsTo hz
  refine ⟨?_, ?_⟩
  · have h1 {v : ℂ → Phase} (hv : IsCurve T.acs L upperHalf D v) : r • T.potential v z =
        T.zeroTerm (v z) (r • fderivWithin ℝ v upperHalf z)
          ((r • fderivWithin ℝ v upperHalf z) Complex.I) := by
      rw [T.potential_eq, hT.termOn_eq hS (hd hv) (hv.mapsTo hz)]
      ext ζ : 1
      simp only [zeroTerm, _root_.smul_apply, map_smul, ContinuousLinearMap.comp_apply,
        _root_.add_apply, map_add, smul_add, ContinuousLinearMap.flip_apply]
    refine le_of_eq_of_le ?_ (h₀ r u u' z hr h0 hR hC (hε.trans (min_le_left _ _)))
    simp only [← h1 hu, ← h1 hu']
    exact (norm_smul_of_nonneg hr.le _).symm.trans (congrArg _ (smul_sub _ _ _))
  · rintro s rfl
    have h1 {v : ℂ → Phase} (hv : IsCurve T.acs L upperHalf D v) {t : ℝ} (ht : (t : ℂ) ∈ D) :
        T.boundaryFrame v t = H (v t) := by
      have h2 : (t : ℂ) ∈ frontier upperHalf := by
        rw [upperHalf, Complex.frontier_setOfPred_le_im]
        exact Complex.ofReal_im t
      rw [boundaryFrame, hBL (hv.boundary ⟨ht, h2⟩)]
    have h2 {v : ℂ → Phase} (hv : IsCurve T.acs L upperHalf D v) : deriv (T.boundaryFrame v) s =
        fderiv ℝ H (v s) (fderivWithin ℝ v upperHalf s 1) := by
      have h3 : T.boundaryFrame v =ᶠ[𝓝 s] fun t => H (v t) := by
        filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds
          (hv.isOpen.mem_nhds hz.1)] with t ht using h1 hv ht
      have h4 : HasDerivAt (fun t : ℝ => v t)
          (fderivWithin ℝ v upperHalf s (Complex.ofRealCLM 1)) s :=
        hasDerivWithinAt_univ.1 <| HasFDerivWithinAt.comp_hasDerivWithinAt (t := upperHalf) s
          (hd hv).hasFDerivWithinAt Complex.ofRealCLM.hasDerivAt.hasDerivWithinAt
            fun t _ => (Complex.ofReal_im t).ge
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h4
      rw [h3.deriv_eq]
      exact (((hH.contDiffAt (ho.mem_nhds (hv.mapsTo hz))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s h4).deriv
    refine ⟨?_, ?_⟩
    · rw [h1 hu hz.1, h1 hu' hz.1]
      exact h₁ r u u' s hr h0 hR hC (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    · refine le_of_eq_of_le ?_ (h₂ r u u' s hr h0 hR hC (hε.trans ((min_le_right _ _).trans
        (min_le_right _ _))))
      simp only [h2 hu, h2 hu', _root_.smul_apply, map_smul]
      exact (norm_smul_of_nonneg hr.le _).symm.trans (congrArg _ (smul_sub _ _ _))

/-- The velocities of scaling and of translation of two curves with near derivatives are near in the
complex frame. -/
theorem exists_inverse_sub_le (hT : T.IsTame L) (R C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (r : ℝ) (u u' : ℂ → Phase) (D : Set ℂ), 0 < r → IsCurve T.acs L upperHalf D u →
      IsCurve T.acs L upperHalf D u' → ∀ z ∈ D ∩ upperHalf, ‖(u z).1‖ ≤ R →
        r * gradientSize upperHalf u z ≤ C → jetDist r u u' z ≤ ε →
          ‖(T.frame (u' z)).inverse (0, (u' z).2) - (T.frame (u z)).inverse (0, (u z).2)‖ ≤ η ∧
            r * ‖(T.frame (u' z)).inverse (fderivWithin ℝ u' upperHalf z 1) -
              (T.frame (u z)).inverse (fderivWithin ℝ u upperHalf z 1)‖ ≤ η := by
  obtain ⟨B, -, -, ρ, hρ, hi⟩ := hT.exists_boundary
  have h (V : Phase × (ℂ →L[ℝ] Phase) → Phase) (hV : Continuous V)
      (hV' : ∀ c a, V (scaleJet c a) = scaleFibre c (V a)) := exists_norm_sub_le
    (G := fun a => (T.frame a.1).inverse (V a)) ((hT.contDiffOn_inverse contDiff_fst.contDiffOn
      fun a ha => ha).continuousOn.clm_apply hV.continuousOn) hρ (fun c a hc ha h => by
        rw [hV']
        exact inverse_scale hT.toIsComplex hc ha (hi c _ hc ha h).2.1 _) R C hη
  obtain ⟨ε₁, hε₁, h₁⟩ := h (fun a => (0, a.1.2)) (by fun_prop) fun c a => rfl
  obtain ⟨ε₂, hε₂, h₂⟩ := h (fun a => a.2 1) (by fun_prop) fun c a => rfl
  refine ⟨min ε₁ ε₂, by positivity, fun r u u' D hr hu hu' z hz hR hC hε =>
    ⟨h₁ r u u' z hr (hu.mapsTo hz) hR hC (hε.trans (min_le_left _ _)), le_of_eq_of_le ?_
      (h₂ r u u' z hr (hu.mapsTo hz) hR hC (hε.trans (min_le_right _ _)))⟩⟩
  simp only [_root_.smul_apply, map_smul]
  exact (norm_smul_of_nonneg hr.le _).symm.trans (congrArg _ (smul_sub _ _ _))

end IsTame

end KnotContact.FramedTarget

end
