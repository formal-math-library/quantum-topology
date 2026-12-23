/-
A handle read in the radial coordinates of its attaching region.
-/
import Canon.Lemmas.Analysis.FadeToId
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists.RadialTube
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists.SeamInverse

/-!
# The germ of a handle at its attaching region

Read through the extended inverse of the 0-handle and the radial coordinates, the map of a handle
becomes a smooth map `M` near the torus `‖w‖ = 1`, `‖z‖ < 1`, which fixes the torus and crosses it
positively.

## Main result

* `Lasagna.IsHandleMaps.exists_radialGerm`: the germ.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Lasagna.IsHandleMaps

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The radial coordinates are a local diffeomorphism on their domain. -/
theorem isLocalDiffeomorphAt_radialTube (i : Fin m) {q : ℂ × ℂ} (hq : q ∈ radialDomain) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (radialTube T i) q := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [isOpen_radialDomain.mem_nhds hq] with y hy
      using (contDiffAt_radialTube hy).contMDiffAt
  · rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_radialTube hq

/-- **The germ of a handle in radial coordinates.** -/
theorem exists_radialGerm (h : IsHandleMaps o T g η) (i : Fin m) {V : Set W}
    {Lg : W → EuclideanSpace ℝ (Fin 4)} (hV : IsOpen V)
    (hLg : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ Lg V)
    (hmemV : ∀ x, (𝓡∂ 4).IsInteriorPoint x →
      x ∉ g '' (⋃ j, Subtype.val '' T.boundaryTorus j) → x ∈ V)
    (hinv : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g p ∈ V → Lg (g p) = p)
    (hseam : ∀ (i : Fin m) (t : ℝ) (b : ℂ), ‖b‖ < 1 → g (T i (t, b)) ∈ V ∧
      IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ Lg (g (T i (t, b)))) :
    ∃ (Ω : Set (ℂ × ℂ)) (M : ℂ × ℂ → ℂ × ℂ), IsOpen Ω ∧ ContDiffOn ℝ ∞ M Ω ∧
      (∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → (a, b) ∈ Ω) ∧
      (∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → M (a, b) = (a, b)) ∧
      (∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 →
        0 < ⟪a, (fderiv ℝ M (a, b) (a, 0)).1⟫_ℝ) ∧
      ∀ q ∈ Ω, ‖q.1‖ ≤ 1 → η i q ∈ V ∧ M q ∈ radialDomain ∧
        Lg (η i q) = radialTube T i (M q) := by
  classical
  set R := radialTube T i with hR
  set D : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 with hD
  set V' : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ ‖q.2‖ < 1} with hV'
  have hV'o : IsOpen V' := (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  set ρ : ℂ × ℂ → ℝ := fun q => 1 - ‖q.1‖ ^ 2 with hρdef
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have hmemD : ∀ {q : ℂ × ℂ}, ‖q.1‖ ≤ 1 → ‖q.2‖ < 1 → q ∈ D := fun h1 h2 =>
    ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2.le⟩
  have hηV : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 → ‖q.2‖ < 1 → η i q ∈ V := fun q h1 h2 =>
    hmemV _ (h.isInteriorPoint_handle i h1 h2) fun ⟨p, hp, e⟩ => by
      obtain ⟨-, rfl⟩ := (h.ball_eq_handle_iff (norm_of_mem_tori hp).le (hmemD h1 h2)).1 e
      exact tube_notMem_tori i _ h2 hp
  have hsmooth : ContDiffOn ℝ ∞ (Lg ∘ η i) (V' ∩ {q | 0 ≤ ρ q}) := by
    rintro q ⟨⟨-, hq2⟩, hq1⟩
    have hq1' : ‖q.1‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (sub_nonneg.1 hq1)
    refine (contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hLg.contMDiffAt (hV.mem_nhds (hηV q hq1' hq2))).comp_contMDiffWithinAt q
        ((h.eventually_handle_diffeo i hq2).self_of_nhds (hmemD hq1' hq2)).1)).mono ?_
    rintro y ⟨⟨-, hy2⟩, hy1⟩
    exact hmemD ((sq_le_one_iff₀ (norm_nonneg _)).1 (sub_nonneg.1 hy1)) hy2
  obtain ⟨Λ, hΛ, hΛeq⟩ := Manifold.exists_contMDiffOn_eqOn_of_local (I := 𝓘(ℝ, ℂ × ℂ)) hV'o
    (C := V' ∩ {q | ‖q.1‖ ≤ 1}) inter_subset_left (fun q hq hqc => ⟨hq,
      (isClosed_le continuous_fst.norm continuous_const).closure_subset
        (closure_mono inter_subset_right hqc)⟩) (f := Lg ∘ η i)
    (by
      rintro q ⟨hq, -⟩
      obtain ⟨F, O, hO, hqO, hF, hFf⟩ := SeeleyExtension.exists_contDiffOn_extension_of_regular
        hV'o hq hρ.contDiffOn (v := (q.1, 0)) (by
          rw [hρdef, fderiv_one_sub_norm_fst_sq]
          simpa using hq.1) (hV'o.mem_nhds hq) hsmooth
      exact ⟨O, hO.mem_nhds hqO, F, contMDiffOn_iff_contDiffOn.2 hF, fun y hy => hFf y hy.1
        (sub_nonneg.2 ((sq_le_one_iff₀ (norm_nonneg _)).2 hy.2.2))⟩)
  have hΛd : ∀ q ∈ V', ContDiffAt ℝ ∞ Λ q := fun q hq =>
    (contMDiffOn_iff_contDiffOn.1 hΛ).contDiffAt (hV'o.mem_nhds hq)
  have htV : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → (a, b) ∈ V' := fun a b ha hb =>
    ⟨fun h0 => by
      have h0' : a = 0 := h0
      simp [h0'] at ha, hb⟩
  have htR : ∀ a b : ℂ, ‖a‖ = 1 → (a, b) ∈ radialDomain := fun a b ha =>
    ⟨fun h0 => by
      have h0' : a = 0 := h0
      simp [h0'] at ha, by show ‖a‖ < 2; rw [ha]; norm_num⟩
  have hgT : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → η i (a, b) = g (T i (Complex.arg a, b)) := by
    intro a b ha hb
    exact ((h.ball_eq_handle_iff (mem_sphere_zero_iff_norm.1 (T i (Complex.arg a, b)).2).le
      (hmemD ha.le hb)).2 ⟨ha, rfl⟩).symm
  have htΛ : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → Λ (a, b) = R (a, b) := fun a b ha hb => by
    rw [hΛeq ⟨htV a b ha hb, ha.le⟩, hR, radialTube_of_norm_eq_one T i ha]
    show Lg (η i (a, b)) = _
    rw [hgT a b ha hb]
    exact hinv _ (sphere_subset_closedBall (T i (Complex.arg a, b)).2) (hseam i _ b hb).1
  have hRo : IsOpen (R '' radialDomain) :=
    Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt isOpen_radialDomain
      fun q hq => isLocalDiffeomorphAt_radialTube i hq
  have hRinj : InjOn R radialDomain := fun q hq q' hq' e =>
    ((radialTube_eq_iff T i hq hq').1 e).2
  set Ω : Set (ℂ × ℂ) := V' ∩ Λ ⁻¹' (R '' radialDomain) with hΩdef
  have hΩo : IsOpen Ω :=
    (contMDiffOn_iff_contDiffOn.1 hΛ).continuousOn.isOpen_inter_preimage hV'o hRo
  set M : ℂ × ℂ → ℂ × ℂ := invFunOn R radialDomain ∘ Λ with hMdef
  have hMR : ∀ q ∈ Ω, M q ∈ radialDomain ∧ R (M q) = Λ q := fun q hq =>
    ⟨invFunOn_mem hq.2, invFunOn_eq hq.2⟩
  have hMc : ∀ q ∈ Ω, ContDiffAt ℝ ∞ M q := fun q hq => by
    obtain ⟨y, hy, hye⟩ := hq.2
    refine ContDiffAt.comp q ?_ (hΛd q hq.1)
    rw [← hye]
    exact contMDiffAt_iff_contDiffAt.1 (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_radialDomain
      hRinj hy (isLocalDiffeomorphAt_radialTube i hy)).contMDiffAt
  have htΩ : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → (a, b) ∈ Ω := fun a b ha hb =>
    ⟨htV a b ha hb, ⟨(a, b), htR a b ha, (htΛ a b ha hb).symm⟩⟩
  have hfix : ∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ < 1 → M (a, b) = (a, b) := fun a b ha hb => by
    show invFunOn R radialDomain (Λ (a, b)) = (a, b)
    rw [htΛ a b ha hb]
    exact hRinj.leftInvOn_invFunOn (htR a b ha)
  refine ⟨Ω, M, hΩo, fun q hq => (hMc q hq).contDiffWithinAt, htΩ, hfix, fun a b ha hb => ?_,
    fun q hq hq1 => ⟨hηV q hq1 hq.1.2, (hMR q hq).1,
      (hΛeq ⟨hq.1, hq1⟩).symm.trans (hMR q hq).2.symm⟩⟩
  set q₀ : ℂ × ℂ := (a, b) with hq₀def
  have hq₀ : q₀ ∈ Ω := htΩ a b ha hb
  have hMd : DifferentiableAt ℝ M q₀ := (hMc q₀ hq₀).differentiableAt (by simp)
  -- the differential is bijective
  obtain ⟨hx₀V, hx₀⟩ := hseam i (Complex.arg a) b hb
  rw [← hgT a b ha hb] at hx₀ hx₀V
  have hΛbij : Bijective (fderiv ℝ Λ q₀) := by
    obtain ⟨-, A, hA, hAb⟩ :=
      (h.eventually_handle_diffeo i (q := q₀) hb).self_of_nhds (hmemD ha.le hb)
    set dL := mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Lg (η i q₀)
    have hdL : Bijective dL := by
      have hb' := (hx₀.mfderivToContinuousLinearEquiv (by simp)).bijective
      have e := hx₀.mfderivToContinuousLinearEquiv_coe (by simp)
      convert! hb' using 1
    obtain ⟨A', hA', hA'w⟩ : ∃ A' : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4),
        HasFDerivWithinAt (Lg ∘ η i) A' D q₀ ∧ ∀ w, A' w = dL (A w) :=
      ⟨dL.comp A, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        ((hx₀.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt q₀ hA),
        fun _ => rfl⟩
    have heq : (Lg ∘ η i) =ᶠ[𝓝[D] q₀] Λ := by
      filter_upwards [nhdsWithin_le_nhds (hV'o.mem_nhds hq₀.1), self_mem_nhdsWithin] with y hy hyD
        using (hΛeq ⟨hy, mem_closedBall_zero_iff.1 hyD.1⟩).symm
    have hud : UniqueDiffWithinAt ℝ D q₀ := uniqueDiffOn_bidisc q₀ (hmemD ha.le hb)
    rw [show fderiv ℝ Λ q₀ = A' from hud.eq
      ((hΛd q₀ hq₀.1).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      (hA'.congr_of_eventuallyEq heq.symm (hΛeq ⟨hq₀.1, ha.le⟩))]
    rw [show ⇑A' = dL ∘ A from funext hA'w]
    exact hdL.comp hAb
  have hMbij : Bijective (fderiv ℝ M q₀) := by
    have hc : fderiv ℝ Λ q₀ = (fderiv ℝ R (M q₀)).comp (fderiv ℝ M q₀) := by
      refine ((Filter.EventuallyEq.fderiv_eq ?_).symm.trans (fderiv_comp q₀
        ((contDiffAt_radialTube (hMR q₀ hq₀).1).differentiableAt (by simp)) hMd))
      filter_upwards [hΩo.mem_nhds hq₀] with y hy using (hMR y hy).2
    rw [hc, ContinuousLinearMap.coe_comp] at hΛbij
    exact ⟨hΛbij.1.of_comp,
      LinearMap.injective_iff_surjective.1 (show Injective (fderiv ℝ M q₀) from hΛbij.1.of_comp)⟩
  -- inner points go to inner points
  have hside : ∀ᶠ q in 𝓝 q₀, ‖q.1‖ < 1 → ‖(M q).1‖ < 1 := by
    obtain ⟨Φ, hΦx, hΦ⟩ := hx₀
    obtain ⟨O₁, hO₁, hO₁eq⟩ := (continuousOn_iff'.1 (h.continuousOn_handle i)) (Φ.source ∩ V)
      (Φ.open_source.inter hV)
    obtain ⟨O₂, hO₂, hO₂eq⟩ := (continuousOn_iff'.1 h.continuousOn_ball) (Φ.source ∩ V)
      (Φ.open_source.inter hV)
    have hgp : g (R q₀) = η i q₀ := by
      rw [hR, radialTube_of_norm_eq_one T i ha, hgT a b ha hb]
    have hq₀O : q₀ ∈ O₁ :=
      ((Set.ext_iff.1 hO₁eq q₀).1 ⟨⟨hΦx, hx₀V⟩, hmemD ha.le hb⟩).1
    have hp₀O : Λ q₀ ∈ O₂ := by
      rw [show Λ q₀ = R q₀ from htΛ a b ha hb]
      refine ((Set.ext_iff.1 hO₂eq (R q₀)).1 ⟨?_, ?_⟩).1
      · show g (R q₀) ∈ Φ.source ∩ V
        rw [hgp]; exact ⟨hΦx, hx₀V⟩
      · rw [hR, radialTube_of_norm_eq_one T i ha]
        exact sphere_subset_closedBall (T i (Complex.arg a, b)).2
    filter_upwards [hΩo.mem_nhds hq₀, hO₁.mem_nhds hq₀O,
      (hΛd q₀ hq₀.1).continuousAt.preimage_mem_nhds (hO₂.mem_nhds hp₀O)] with q hq hqO₁ hqO₂ hq1
    by_contra hge
    have hn : ‖Λ q‖ ≤ 1 := by
      rw [← (hMR q hq).2, hR, norm_radialTube T i (hMR q hq).1.2.le]
      linarith [not_lt.1 hge]
    have hpB : Λ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_closedBall_zero_iff.2 hn
    have hgΛ := ((Set.ext_iff.1 hO₂eq (Λ q)).2 ⟨hqO₂, hpB⟩).1
    have hηq := ((Set.ext_iff.1 hO₁eq q).2 ⟨hqO₁, hmemD hq1.le hq.1.2⟩).1
    refine h.ball_ne_handle hn (hmemD hq1.le hq.1.2) hq1 (Φ.injOn hgΛ.1 hηq.1 ?_)
    rw [← hΦ hgΛ.1, ← hΦ hηq.1, hinv _ hpB hgΛ.2]
    exact hΛeq ⟨hq.1, hq1.le⟩
  set μ := ⟪a, (fderiv ℝ M q₀ (a, 0)).1⟫_ℝ with hμ
  have hμ0 : 0 ≤ μ := by
    have hl : HasDerivAt (fun t : ℝ => q₀ + t • (-(a, (0 : ℂ)))) (-(a, (0 : ℂ))) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-(a, (0 : ℂ)))).const_add q₀
    have hφ : HasDerivAt (fun t : ℝ => ⟪a, (M (q₀ + t • (-(a, (0 : ℂ))))).1⟫_ℝ) (-μ) 0 := by
      have := ((innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 0
        (hMd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp))
      refine this.congr_deriv ?_
      simp [hμ, inner_neg_right, -Prod.neg_mk]
    refine neg_nonpos.1 (le_of_tendsto hφ.tendsto_slope_zero_right ?_)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(q₀ + t • (-(a, (0 : ℂ)))).1‖ < 1 →
        ‖(M (q₀ + t • (-(a, (0 : ℂ))))).1‖ < 1 :=
      nhdsWithin_le_nhds (hl.continuousAt.tendsto.eventually
        (p := fun q : ℂ × ℂ => ‖q.1‖ < 1 → ‖(M q).1‖ < 1) (by simpa using hside))
    filter_upwards [hev, Ioo_mem_nhdsGT one_pos] with t ht ht01
    have hin : ‖(q₀ + t • (-(a, (0 : ℂ)))).1‖ < 1 := by
      have : (q₀ + t • (-(a, (0 : ℂ)))).1 = ((1 - t : ℝ) : ℂ) * a := by
        simp [q₀]
        ring
      rw [this, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht01.1, ht01.2]
    have h1 : ⟪a, (M q₀).1⟫_ℝ = 1 := by
      rw [hfix a b ha hb, real_inner_self_eq_norm_sq, ha, one_pow]
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul, h1]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht01.1.le) (sub_nonpos.2 ?_)
    exact (real_inner_le_norm _ _).trans (by rw [ha, one_mul]; exact (ht hin).le)
  refine lt_of_le_of_ne hμ0 fun h0 => ?_
  -- otherwise the differential would miss the radial direction
  obtain ⟨v, hv⟩ := hMbij.2 (a, 0)
  have hN := fderiv_apply_of_zero_on_torus (N := fun q => M q - q) (hMd.sub differentiableAt_fun_id)
    (fun a b ha hb => by simp [hfix a b ha hb]) ha hb v
  rw [fderiv_fun_sub hMd differentiableAt_fun_id, fderiv_fun_id] at hN
  simp only [sub_apply, ContinuousLinearMap.id_apply] at hN
  have h2 := congrArg (fun x : ℂ × ℂ => ⟪a, x.1⟫_ℝ) hN
  simp only [Prod.fst_sub, Prod.smul_fst, inner_sub_right, real_inner_smul_right, hv,
    real_inner_self_eq_norm_sq, ha, one_pow] at h2
  rw [← hμ, ← h0] at h2
  linarith

end Lasagna.IsHandleMaps

end
