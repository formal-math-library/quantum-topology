/-
Readings under a cone map and under a map supported off the surface.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellSquare
import Canon.Lemmas.Lasagna.GlTwo.TrackFacts
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# Readings under cone maps and invisible maps

Composing a map of the shell with the cone over a diffeomorphism of the sphere and moving the
chart back gives the same readings.  A map of the shell that is the identity outside an open set
off the surface, whose moved directions at the outer sphere lie far out in the chart, has readings
that agree with those of the identity: the upper charts are joined by scaling the map in.

## Main results

* `FloerLinks.Ball.ShellFrame.IsShellReading.comp_coneMap`: cone maps.
* `FloerLinks.Ball.ShellFrame.agree_of_fixed_outside`: invisible maps.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- The cone over a map of the sphere moves the directions at every height. -/
theorem coneMap_shellAt (k : S₃ → S₃) (p : S₃) {t : ℝ} (ht : -1 < t) :
    coneMap k (shellAt p t) = shellAt (k p) t := by
  rw [coneMap, radialDir_shellAt p ht, norm_shellAt p ht.le]
  rfl

/-- A chart of the sphere after a positive diffeomorphism of space is a chart. -/
theorem isSphereChart_comp {q : S₃} {τ : R3 → S₃} (hτ : IsSphereChart q τ) {φ : R3 → R3}
    (hφ : ContDiff ℝ ∞ φ) (hb : Bijective φ)
    (hdet : ∀ x, 0 < LinearMap.det (fderiv ℝ φ x : R3 →ₗ[ℝ] R3)) :
    IsSphereChart q (τ ∘ φ) := by
  refine ⟨hτ.1.comp hφ.contMDiff, hτ.2.1.comp hb.1,
    by rw [hb.2.range_comp]; exact hτ.2.2.1, fun x => ?_⟩
  refine (hτ.2.2.2 (φ x)).comp (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_)
    (hτ.1.mdifferentiable (by simp) _) (hφ.contMDiff.mdifferentiable (by simp) x)
  exact lt_of_lt_of_eq (hdet x) (Manifold.Orientation.basisFun_det_apply_single _).symm

/-- A chart of the sphere followed by a positive diffeomorphism of the sphere is a chart. -/
theorem isSphereChart_diffeomorph_comp {q : S₃} {τ : R3 → S₃} (hτ : IsSphereChart q τ)
    (k : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃)
    (hk : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) k) :
    IsSphereChart (k q) (k ∘ τ) :=
  ⟨k.contMDiff.comp hτ.1, k.injective.comp hτ.2.1,
    by rw [range_comp, hτ.2.2.1, image_compl_eq (f := ⇑k) k.bijective, image_singleton],
    fun x => (hk (τ x)).comp (hτ.2.2.2 x) (k.contMDiff.mdifferentiable (by simp) _)
      (hτ.1.mdifferentiable (by simp) x)⟩

/-- A map equal to the identity near the origin, scaled in, is smooth in the scale and the
point, the identity once the scale is not positive. -/
theorem contDiff_scaledIn {h : R3 → R3} (hh : ContDiff ℝ ∞ h) {ρ : ℝ} (hρ : 0 < ρ)
    (hfix : ∀ y, ‖y‖ < ρ → h y = y) :
    ContDiff ℝ ∞ fun p : ℝ × R3 => if p.1 ≤ 0 then p.2 else p.1⁻¹ • h (p.1 • p.2) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.1 ≤ 0
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    set c := ρ / (‖p.2‖ + 1)
    have hc : 0 < c := by positivity
    filter_upwards [continuous_fst.continuousAt.eventually_mem
        (Iio_mem_nhds (show p.1 < c by linarith)),
      continuous_snd.norm.continuousAt.eventually_mem
        (Iio_mem_nhds (show ‖p.2‖ < ‖p.2‖ + 1 by linarith))] with w hw hw'
    split_ifs with h0
    · rfl
    · rw [not_le] at h0
      rw [hfix, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
      rw [norm_smul, Real.norm_of_nonneg h0.le]
      calc w.1 * ‖w.2‖ ≤ w.1 * (‖p.2‖ + 1) := mul_le_mul_of_nonneg_left (le_of_lt hw') h0.le
        _ < ρ := by
          have := mul_lt_mul_of_pos_right hw (show (0 : ℝ) < ‖p.2‖ + 1 by positivity)
          rwa [div_mul_cancel₀ _ (show ‖p.2‖ + 1 ≠ 0 by positivity)] at this
  · rw [not_le] at hp
    refine ((contDiffAt_fst.inv hp.ne').smul
      (hh.contDiffAt.comp p (contDiffAt_fst.smul contDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually_mem (Ioi_mem_nhds hp)] with w hw
    exact if_neg (not_le.2 hw)

namespace ShellFrame

variable {X Y : BallLink} {R : ShellFrame X Y} {D E : E₄ → E₄} {q : S₃} {τ : R3 → S₃}

/-- **A cone map moves the chart.** -/
theorem IsShellReading.comp_coneMap {a : LinkChart X} {b : LinkChart Y}
    {T : Knot.LinkCobordism a.link b.link} (h : R.IsShellReading D q τ T)
    (k : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃)
    (hk : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) k)
    (hkm : IsShellMap (coneMap k)) :
    R.IsShellReading (D ∘ coneMap k) (k.symm q) (k.symm ∘ τ) T := by
  obtain ⟨hD, hτ, hq, hab, hT⟩ := h
  have hD' : IsShellMap (D ∘ coneMap k) := hD.comp hkm
  have hτ' := isSphereChart_diffeomorph_comp hτ k.symm hk.diffeomorph_symm
  have e : ∀ p t, -1 < t → (D ∘ coneMap k) (shellAt (k.symm p) t) = D (shellAt p t) :=
    fun p t ht => by rw [comp_apply, coneMap_shellAt _ _ ht, k.apply_symm_apply]
  have he : ∀ p, ∀ t, t = 0 ∨ t = 1 → endMap (D ∘ coneMap k) t (k.symm p) = endMap D t p :=
    fun p t ht => congrArg LinkedBall.radialDir (e p t (by rcases ht with rfl | rfl <;> norm_num))
  have hq' : R.SegmentOff (D ∘ coneMap k) (k.symm q) := fun t ht => by
    rw [e q t (by linarith [ht.1])]
    exact hq t ht
  refine ⟨hD', hτ', hq', ⟨by rw [he q 0 (Or.inl rfl)]; exact hab.1,
    fun x => by rw [comp_apply, he _ 0 (Or.inl rfl)]; exact hab.2.1 x,
    by rw [he q 1 (Or.inr rfl)]; exact hab.2.2.1,
    fun x => by rw [comp_apply, he _ 1 (Or.inr rfl)]; exact hab.2.2.2 x⟩,
    hT.congr (isTransversal_restProfile hD.isShellFamily hτ ⟨le_rfl, zero_le_one⟩ hq)
      (isTransversal_restProfile hD'.isShellFamily hτ' ⟨le_rfl, zero_le_one⟩ hq')
      (agreeAlong_pulledFamily contDiff_const contDiff_restProfile
        (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => ⟨le_rfl, zero_le_one⟩) restProfile_mem_Icc
        fun x t => e _ _ (by linarith [(restProfile_mem_Icc t).1]))⟩

variable {N : ℕ} {k : Type} [CommRing k]
variable (hM : HasLinkMaps N k) (hP : HasChartPaths) (hind : IsPathIndependent N k)
include hM hP hind

/-- **A map supported off the surface is invisible.** -/
theorem agree_of_fixed_outside {U : Set E₄} (hfix : ∀ y ∈ roundShell \ U, E y = y)
    (hoff : Disjoint (closure U) R.cone) (hin : ∀ y ∈ U, 1 / 2 < ‖y‖)
    (hqU : ∀ t ∈ Icc (0 : ℝ) 1, shellAt q t ∉ closure U) {a a' : LinkChart X} {b b' : LinkChart Y}
    {T : Knot.LinkCobordism a.link b.link} {T' : Knot.LinkCobordism a'.link b'.link}
    (hT : R.IsShellReading id q τ T) (hT' : R.IsShellReading E q τ T') {r : ℝ} (hr : 0 < r)
    (hlink : ∀ x ∈ b.link.carrier, ‖x‖ < r) (hfar : ∀ x, ‖x‖ < r → shellAt (τ x) 1 ∉ U) :
    Agree N k T T' := by
  obtain ⟨hI, hτ, hq, hab, hTc⟩ := hT
  obtain ⟨hE, _, hq', hab', hTc'⟩ := hT'
  have hsh : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, shellAt p t ∈ roundShell := fun p t ht =>
    shellAt_mem_roundShell p ht
  have hend : ∀ p t, t = 0 ∨ t = 1 → shellAt p t ∉ U → endMap E t p = p := fun p t ht hp => by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    rw [endMap, hfix _ ⟨hsh p t htI, hp⟩, radialDir_shellAt p (by linarith [htI.1])]
  have hend' : ∀ p t, t = 0 ∨ t = 1 → endMap id t p = p := fun p t ht =>
    radialDir_shellAt p (by rcases ht with rfl | rfl <;> norm_num)
  have hlow : ∀ p, shellAt p 0 ∉ U := fun p h => by
    have := hin _ h
    rw [norm_shellAt p (by norm_num : (-1 : ℝ) ≤ 0)] at this
    linarith
  have hq0 : shellAt q 1 ∉ U := fun h => hqU 1 ⟨zero_le_one, le_rfl⟩ (subset_closure h)
  -- one lower chart and one upper link
  obtain rfl : a' = a := linkChart_ext
    (by rw [hab'.1, hab.1, hend q 0 (Or.inl rfl) (hlow q), hend' q 0 (Or.inl rfl)])
    (funext fun x => by
      rw [hab'.2.1, hab.2.1, hend _ 0 (Or.inl rfl) (hlow _), hend' _ 0 (Or.inl rfl)])
  have hbij := hE.bijective_endMap (Or.inr rfl : (1 : ℝ) = 0 ∨ (1 : ℝ) = 1)
  have hne : ∀ x, endMap E 1 (τ x) ≠ q := fun x e => by
    have h1 : τ x = q := hbij.1 (e.trans (hend q 1 (Or.inr rfl) hq0).symm)
    exact (hτ.2.2.1.le (mem_range_self x) : τ x ∈ ({q}ᶜ : Set S₃)) h1
  set h : R3 → R3 := fun x => invFun τ (endMap E 1 (τ x)) with hh
  have hτh : ∀ x, τ (h x) = endMap E 1 (τ x) := fun x => apply_invFun_sphereChart hτ (hne x)
  have hhid : ∀ x, ‖x‖ < r → h x = x := fun x hx => by
    rw [hh]
    dsimp only
    rw [hend _ 1 (Or.inr rfl) (hfar x hx), leftInverse_invFun hτ.2.1 x]
  have hhs : ContDiff ℝ ∞ h := contMDiff_iff_contDiff.1
    ((contMDiffOn_invFun_sphereChart hτ).comp_contMDiff
      ((hE.contMDiff_endMap ⟨zero_le_one, le_rfl⟩).comp hτ.1) hne)
  have hhb : Bijective h := by
    refine ⟨fun x y e => hτ.2.1 (hbij.1 ?_), fun y => ?_⟩
    · rw [← hτh, ← hτh, e]
    · obtain ⟨p, hp⟩ := hbij.2 (τ y)
      have hpq : p ≠ q := fun e => by
        rw [e, hend q 1 (Or.inr rfl) hq0] at hp
        exact (hτ.2.2.1.le (mem_range_self y) : τ y ∈ ({q}ᶜ : Set S₃)) hp.symm
      obtain ⟨x, rfl⟩ := hτ.2.2.1.ge hpq
      exact ⟨x, hτ.2.1 ((hτh x).trans hp)⟩
  have hchart : ∀ x, b'.toFun x = b.toFun (h x) := fun x => by
    rw [hab'.2.2.2, hab.2.2.2, hτh, hend' _ 1 (Or.inr rfl)]
  have hdet : ∀ x, 0 < LinearMap.det (fderiv ℝ h x : R3 →ₗ[ℝ] R3) := fun x =>
    det_pos_of_comp_charts b'.isChart' b.isChart' (hhs.differentiable (by simp) x)
      (Eventually.of_forall fun y => (hchart y).symm)
  have hpoint : b'.point = b.point := by
    rw [hab'.2.2.1, hab.2.2.1, hend q 1 (Or.inr rfl) hq0, hend' q 1 (Or.inr rfl)]
  have hlinkeq : b'.link = b.link := by
    refine link_eq_of_isLinkInChart b'.isChart' b'.isLinkInChart' ⟨⟨_, b'.isChart'⟩, fun i s => ?_⟩
    rw [hchart, hhid _ (hlink _ (mem_iUnion.2 ⟨i, s, rfl⟩))]
    exact b.isLinkInChart'.2 i s
  have hb'top : ∀ x, b'.toFun x = R.top (τ (h x)) := fun x => by
    rw [hchart, hab.2.2.2, hend' _ 1 (Or.inr rfl)]
  have hab₁ : ∀ x, b.toFun x = R.top (τ x) := fun x => by
    rw [hab.2.2.2, hend' _ 1 (Or.inr rfl)]
  have hab₂ : b.point = R.top q := by rw [hab.2.2.1, hend' q 1 (Or.inr rfl)]
  -- the same levels with the same co-orientation
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hTE := hTc.congr (isTransversal_restProfile hI.isShellFamily hτ I0 hq)
    (isTransversal_restProfile hE.isShellFamily hτ I0 hq')
    (agreeAlong_pulledFamily_of_eventuallyEq contDiff_const contDiff_restProfile (fun _ => I0)
      (fun _ => I0) restProfile_mem_Icc (fun x t => by
        have hy := hsh (τ x) _ (restProfile_mem_Icc t)
        show E (shellAt _ _) ∈ R.cone ↔ shellAt (τ x) (restProfile t) ∈ R.cone
        by_cases hu : shellAt (τ x) (restProfile t) ∈ U
        · refine iff_of_false (fun h => ?_) fun h => Set.disjoint_left.1 hoff (subset_closure hu) h
          by_cases hEu : E (shellAt (τ x) (restProfile t)) ∈ U
          · exact Set.disjoint_left.1 hoff (subset_closure hEu) h
          · have := hE.bijOn.injOn (hE.bijOn.mapsTo hy) hy (hfix _ ⟨hE.bijOn.mapsTo hy, hEu⟩)
            exact hEu (by rw [this]; exact hu)
        · rw [hfix _ ⟨hy, hu⟩])
      fun z hz => by
        have hc : Continuous fun w : R3 × ℝ => shellAt (τ w.1) (restProfile w.2) :=
          continuous_shellAt.comp ((hτ.1.continuous.comp continuous_fst).prodMk
            (contDiff_restProfile.continuous.comp continuous_snd))
        filter_upwards [hc.continuousAt.eventually_mem
          (isClosed_closure.isOpen_compl.mem_nhds fun h => Set.disjoint_left.1 hoff h hz)] with w hw
        exact hfix _ ⟨hsh _ _ (restProfile_mem_Icc _), fun h => hw (subset_closure h)⟩)
  obtain ⟨p', ψ', hψ', L', hL'⟩ := b'
  obtain rfl : L' = b.link := hlinkeq
  have hiso : T.IsotopicB T' := hTE.isotopicB hTc'
    (isTransversal_restProfile hE.isShellFamily hτ I0 hq')
  intro u u' g g' hu hu' hg hg'
  obtain rfl : u = LinearMap.id :=
    (exists_unique_isComparison hM hP hind _ _).unique hu (isComparison_refl hM _)
  -- scaling the map in joins the two upper charts without moving the link
  have hσ : ContDiff ℝ ∞ (fun p : ℝ × R3 =>
      if p.1 ≤ 0 then p.2 else p.1⁻¹ • h (p.1 • p.2)) :=
    contDiff_scaledIn hhs hr hhid
  set Φ : ℝ → R3 → R3 := fun s x => if s ≤ 0 then x else s⁻¹ • h (s • x) with hΦ
  have hΦfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ b.link.carrier, Φ s x = x := fun s hs x hx => by
    simp only [hΦ]
    split_ifs with h0
    · rfl
    · rw [hhid, smul_smul, inv_mul_cancel₀ (not_le.1 h0).ne', one_smul]
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (hlink x hx)
  have hΦs : ∀ s, ContDiff ℝ ∞ (Φ s) := fun s =>
    hσ.comp (contDiff_const.prodMk contDiff_id)
  have hΦc : ∀ s, Bijective (Φ s) ∧ ∀ x, 0 < LinearMap.det (fderiv ℝ (Φ s) x : R3 →ₗ[ℝ] R3) := by
    intro s
    rcases le_or_gt s 0 with h0 | h0
    · rw [show Φ s = id from funext fun x => if_pos h0]
      exact ⟨bijective_id, fun x => by simp⟩
    · have e : Φ s = (fun y => s⁻¹ • y) ∘ h ∘ fun x => s • x := funext fun x => if_neg h0.not_ge
      rw [e]
      refine ⟨(Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero h0.ne')).bijective.comp
        (hhb.comp (Homeomorph.smulOfNeZero s h0.ne').bijective), fun x => ?_⟩
      have hd : HasFDerivAt ((fun y => s⁻¹ • y) ∘ h ∘ fun x => s • x)
          (fderiv ℝ h (s • x)) x := by
        refine HasFDerivAt.congr_fderiv ((((hhs.differentiable (by simp) (s • x)).hasFDerivAt).comp
          x ((hasFDerivAt_id x).fun_const_smul s)).fun_const_smul s⁻¹) ?_
        ext v : 1
        simp [smul_smul, inv_mul_cancel₀ h0.ne']
      rw [hd.fderiv]
      exact hdet _
  have hpath : BallLink.IsChartPath b ⟨p', ψ', hψ', b.link, hL'⟩ (fun _ => R.top q)
      fun s x => R.top (τ (Φ (ramp s) x)) := by
    refine ⟨contMDiff_const, R.contMDiff_top'.comp (hτ.1.comp ?_), fun s => ?_,
      ⟨1 / 3, by norm_num, fun s hs => ?_⟩, 1 / 3, by norm_num, fun s hs => ?_⟩
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (hσ.comp ((contDiff_ramp.comp contDiff_fst).prodMk contDiff_snd)).contMDiff
    · refine isChart_comp_sphereChart R.contMDiff_top' R.isBoundary_top'
        (isSphereChart_comp hτ (hΦs _) (hΦc _).1 (hΦc _).2) ?_
      rw [← hab₂]
      exact b.isChart'.2.1
    · exact ⟨hab₂.symm, funext fun x => by simp [hΦ, ramp_of_le hs.le, hab₁]⟩
    · refine ⟨(hpoint.trans hab₂).symm, funext fun x => ?_⟩
      refine Eq.trans ?_ (hb'top x).symm
      simp [hΦ, ramp_of_ge (by linarith : 2 / 3 ≤ s), not_le.2 one_pos]
  have hu'' : IsComparison b ⟨p', ψ', hψ', b.link, hL'⟩ (LinearMap.id (R := k)) :=
    ⟨_, _, Knot.Link.Isotopy.refl b.link, Knot.LinkCobordism.cylinder b.link, hpath,
      fun s => ⟨⟨_, hpath.2.2.1 s⟩, fun i t => by
        show R.top (τ (Φ (ramp s) (b.link i t))) = _
        rw [hΦfix _ (ramp_mem s) _ (mem_iUnion.2 ⟨i, t, rfl⟩), ← hab₁]
        exact b.isLinkInChart'.2 i t⟩,
      isTrackOf_cylinder b.link, hM.cylinder b.link⟩
  obtain rfl := (exists_unique_isComparison hM hP hind _ _).unique hu' hu''
  rw [LinearMap.id_comp, LinearMap.comp_id]
  exact (hM.existsUnique T').unique (hM.isotopic hiso hg) hg'

end ShellFrame

end FloerLinks.Ball

end
