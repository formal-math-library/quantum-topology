/-
The targets of a cylindrical structure and their curves without energy.
-/
import Canon.Lemmas.KnotContact.LinkStrip
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ContactPart
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothLimits
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# The targets of a cylindrical structure

They are a family.  A curve without energy stays in the plane over one line of the Reeb flow, where
it is a holomorphic function; so on the plane and on the half plane it is constant, and on the half
plane without the origin it is constant or a cylinder over a chord.

## Main definition

* `KnotContact.Compactness.cylinderStart`: the beginning of a cylinder over a chord.

## Main results

* `KnotContact.Compactness.isFamily_cylindricalTargets`.
* `KnotContact.Compactness.exists_eq_of_density_eq_zero`,
  `KnotContact.Compactness.exists_eq_cylinder_of_density_eq_zero`: the curves without energy.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} {R : ℝ}

/-- The targets of a cylindrical structure are a family. -/
theorem isFamily_cylindricalTargets (hJ : IsCylindrical J) : IsFamily (cylindricalTargets J) where
  contDiffOn_acs T hT := hJ.contDiffOn.congr hT.1
  contDiffOn_weight T hT := by
    refine ContDiffOn.congr (fun x hx => ?_) hT.2
    exact ((contDiff_snd.contDiffAt.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).contDiffWithinAt
  apply_apply T hT x hx v := by
    rw [hT.1 hx, hJ.apply_apply x hx]
  liouvillePairing_pos T hT x hx v hv := by
    rw [hT.1 hx]
    exact hJ.liouvillePairing_pos hx hv
  area_nonneg T hT x hx v := by
    obtain ⟨c, hc, h⟩ := hJ.exists_le_liouvillePairing_contactPart ‖x.1‖
    rw [Target.area_eq hT hx, hT.1 hx]
    exact (by positivity : 0 ≤ c * ‖contactPart x v‖ ^ 2).trans (h x hx le_rfl v)
  scale_mem T hT c hc := by
    have h0 {x : Phase} (hx : x ∈ punctured) : scaleFibre c x ∈ punctured :=
      smul_ne_zero hc.ne' hx
    refine ⟨fun x hx => ContinuousLinearMap.ext fun v => ?_, fun x hx => ?_⟩
    · have h1 : T.acs (scaleFibre c x) (fibreScaling c v) = ((J x v).1, c • (J x v).2) := by
        rw [hT.1 (h0 hx)]
        exact hJ.apply_scale x c hx hc v
      show fibreScaling c⁻¹ (T.acs (scaleFibre c x) (fibreScaling c v)) = J x v
      rw [h1]
      exact Prod.ext rfl (inv_smul_smul₀ hc.ne' _)
    · show c * T.weight (scaleFibre c x) = ‖x.2‖⁻¹
      rw [hT.2 (h0 hx)]
      show c * ‖c • x.2‖⁻¹ = ‖x.2‖⁻¹
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, mul_inv_cancel_left₀ hc.ne']
  exists_limit T hT := by
    have key {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → Phase → F}
        (h : ∀ n, EqOn (f n) (f 0) punctured) :
        TendstoSmoothlyOn univ punctured (fun n => f n) (f 0) := by
      refine fun k => TendstoUniformlyOn.tendstoLocallyUniformlyOn fun U hU =>
        .of_forall fun n x hx => ?_
      have h1 : f n =ᶠ[𝓝[univ] x] f 0 := by
        rw [nhdsWithin_univ]
        exact (h n).eventuallyEq_of_mem (isOpen_punctured.mem_nhds hx.1)
      rw [h1.iteratedFDerivWithin_eq (h n hx.1)]
      exact refl_mem_uniformity hU
    exact ⟨T 0, hT 0, id, strictMono_id, key fun n => (hT n).1.trans (hT 0).1.symm,
      key fun n => (hT n).2.trans (hT 0).2.symm⟩

/-- A curve without energy stays in the plane over one line of the Reeb flow, where it is a
holomorphic function. -/
private theorem exists_line (hJ : IsCylindrical J) {T : Target} (hT : T ∈ cylindricalTargets J)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩ' : IsPreconnected Ω) (hne : Ω.Nonempty) {u : ℂ → Phase}
    (hu : DifferentiableOn ℝ u Ω) (hp : MapsTo u Ω punctured)
    (hol : ∀ z ∈ Ω, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z Complex.I) = 0)
    (h0 : ∀ z ∈ Ω, T.area (u z) (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) = 0) :
    ∃ x : Phase, ‖x.2‖ = 1 ∧
      (∀ z ∈ Ω, u z = (x.1 + ⟪(u z).1, x.2⟫ • x.2, ‖(u z).2‖ • x.2)) ∧
      DifferentiableOn ℂ (fun z => (Real.log ‖(u z).2‖ : ℂ) + (⟪(u z).1, x.2⟫ : ℝ) * Complex.I)
        Ω := by
  -- the contact part of the derivative vanishes
  have h1 (z : ℂ) (hz : z ∈ Ω) (v : ℂ) : contactPart (u z) (fderiv ℝ u z v) = 0 := by
    have hx : (u z).2 ≠ 0 := hp hz
    have h2 : fderiv ℝ u z 1 = (-1 : ℝ) • J (u z) (fderiv ℝ u z Complex.I) := by
      rw [neg_one_smul]
      exact eq_neg_of_add_eq_zero_left (hol z hz)
    obtain ⟨c, hc, h⟩ := hJ.exists_le_liouvillePairing_contactPart ‖(u z).1‖
    have h3 := h (u z) hx le_rfl (fderiv ℝ u z Complex.I)
    have h4 := h0 z hz
    rw [Target.area_eq hT hx, h2, contactPart_smul] at h4
    have h5 : contactPart (u z) (fderiv ℝ u z Complex.I) = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff]
      refine le_antisymm ?_ (sq_nonneg _)
      simp only [liouvillePairing, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
        real_inner_smul_right] at h3 h4
      nlinarith
    have h6 : contactPart (u z) (fderiv ℝ u z 1) = 0 := by
      rw [h2, contactPart_smul, hJ.contactPart_map hx, h5, map_zero, smul_zero]
    have h7 : fderiv ℝ u z v = v.re • fderiv ℝ u z 1 + v.im • fderiv ℝ u z Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]
      exact congrArg _ (by simp [Complex.re_add_im])
    rw [h7, contactPart_add, contactPart_smul, contactPart_smul, h5, h6, smul_zero, smul_zero,
      add_zero]
  have hd (z : ℂ) (hz : z ∈ Ω) : DifferentiableAt ℝ u z := hu.differentiableAt (hΩ.mem_nhds hz)
  obtain ⟨z₀, hz₀⟩ := hne
  have h2 (z : ℂ) (hz : z ∈ Ω) : orientedLine (u z) = orientedLine (u z₀) := by
    refine hΩ.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := orientedLine ∘ u) hΩ' (fun z hz => ?_)
      (fun z hz => ?_) hz hz₀
    · obtain ⟨D, hD, -⟩ := hasFDerivAt_orientedLine (hp hz)
      exact (hD.differentiableAt.comp z (hd z hz)).differentiableWithinAt
    · obtain ⟨D, hD, hD'⟩ := hasFDerivAt_orientedLine (hp hz)
      rw [(hD.comp z (hd z hz).hasFDerivAt).fderiv]
      ext v : 1
      rw [ContinuousLinearMap.comp_apply, hD', h1 z hz]
      simp
  refine ⟨orientedLine (u z₀), ?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact norm_smul_inv_norm (𝕜 := ℝ) (hp hz₀)
  · have hr : ‖(u z).2‖ ≠ 0 := norm_ne_zero_iff.2 (hp hz)
    rw [← h2 z hz]
    refine Prod.ext (sub_add_cancel _ _).symm ?_
    exact (smul_inv_smul₀ hr _).symm
  · have hx : (u z).2 ≠ 0 := hp hz
    have hr : ‖(u z).2‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have he : (orientedLine (u z₀)).2 = ‖(u z).2‖⁻¹ • (u z).2 := by
      rw [← h2 z hz]
      rfl
    have h3 := ((hasFDerivAt_norm_snd hx).comp z (hd z hz).hasFDerivAt).log hr
    have h4 := ((hasFDerivAt_fst (p := u z) (𝕜 := ℝ)).comp z (hd z hz).hasFDerivAt).inner ℝ
      (hasFDerivAt_const (orientedLine (u z₀)).2 z)
    have h5 := (Complex.ofRealCLM.hasFDerivAt.comp z h3).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z h4).mul_const Complex.I)
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨h5.differentiableAt, ?_⟩).differentiableWithinAt
    have h6 : fderiv ℝ u z 1 = -J (u z) (fderiv ℝ u z Complex.I) :=
      eq_neg_of_add_eq_zero_left (hol z hz)
    have h7 := hJ.inner_apply_fst hx (fderiv ℝ u z Complex.I)
    have h8 := hJ.inner_apply_snd hx (fderiv ℝ u z Complex.I)
    rw [h5.fderiv]
    simp [fderivInnerCLM_apply, h6, he, real_inner_smul_right, h8, real_inner_comm (u z).2, h7]
    have hr' : (‖(u z).2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    field_simp
    linear_combination (⟪(u z).2, (fderiv ℝ u z Complex.I).2⟫ : ℂ) * Complex.I_sq

/-- A bounded curve without energy on the plane is constant. -/
private theorem exists_eq_plane (hJ : IsCylindrical J) {T : Target}
    (hT : T ∈ cylindricalTargets J) {u : ℂ → Phase} (hu : IsBoundedCurve T L R univ univ u)
    (h : ∀ z, T.density univ u z = 0) : ∃ y, ∀ z, u z = y := by
  have hp (z : ℂ) : u z ∈ punctured := hu.mapsTo ⟨mem_univ z, mem_univ z⟩
  have hq (z : ℂ) : ‖(u z).1‖ ≤ R := hu.norm_le z ⟨mem_univ z, mem_univ z⟩
  obtain ⟨x, hx, hu1, hg⟩ := exists_line hJ hT isOpen_univ isPreconnected_univ univ_nonempty
    ((hu.contDiffOn.differentiableOn (by simp)).mono fun z _ => ⟨mem_univ z, mem_univ z⟩)
    (fun z _ => hp z)
    (fun z _ => by simpa [hT.1 (hp z)] using hu.holomorphic z ⟨mem_univ z, mem_univ z⟩)
    (fun z _ => by simpa [Target.density] using h z)
  set g := fun z => (Real.log ‖(u z).2‖ : ℂ) + (⟪(u z).1, x.2⟫ : ℝ) * Complex.I with hg'
  rw [differentiableOn_univ] at hg
  have hF : Differentiable ℂ fun z => Complex.exp (-Complex.I * g z) := (hg.const_mul _).cexp
  have h1 (z : ℂ) : deriv g z = 0 := by
    have h2 : IsBounded (range fun z => Complex.exp (-Complex.I * g z)) := by
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp R)).subset ?_
      rintro _ ⟨z, rfl⟩
      rw [mem_closedBall_zero_iff, Complex.norm_exp, Real.exp_le_exp]
      have h3 := (real_inner_le_norm (u z).1 x.2).trans_eq (by rw [hx, mul_one])
      simpa [hg'] using h3.trans (hq z)
    have h3 := ((hg z).hasDerivAt.const_mul (-Complex.I)).cexp
    have h4 := h3.unique ((hasDerivAt_const z
      (Complex.exp (-Complex.I * g z))).congr_of_eventuallyEq
        (.of_forall fun w => hF.apply_eq_apply_of_bounded h2 w z))
    simpa using h4
  refine ⟨u 0, fun z => ?_⟩
  have h2 := is_const_of_deriv_eq_zero hg h1 z 0
  have h3 : Real.log ‖(u z).2‖ = Real.log ‖(u 0).2‖ := by simpa [hg'] using congrArg Complex.re h2
  have h4 : ⟪(u z).1, x.2⟫ = ⟪(u 0).1, x.2⟫ := by simpa [hg'] using congrArg Complex.im h2
  have h5 := Real.log_injOn_pos (norm_pos_iff.2 (hp z)) (norm_pos_iff.2 (hp 0)) h3
  rw [hu1 z (mem_univ z), h4, h5, ← hu1 0 (mem_univ 0)]

/-- A holomorphic function on a strip whose imaginary part is bounded, and zero on the edges, has
real values. -/
private theorem im_eq_zero_of_strip {G : ℂ → ℂ}
    (hd : DiffContOnCl ℂ G (Complex.im ⁻¹' Ioo 0 Real.pi)) {B : ℝ}
    (hB : ∀ w ∈ endStrip, |(G w).im| ≤ B) (h0 : ∀ w : ℂ, w.im = 0 → (G w).im = 0)
    (hπ : ∀ w : ℂ, w.im = Real.pi → (G w).im = 0) {w : ℂ} (hw : w ∈ endStrip) : (G w).im = 0 := by
  have key (σ : ℝ) (hσ : |σ| = 1) : σ * (G w).im ≤ 0 := by
    have hn (w : ℂ) : ‖Complex.exp (-(σ * Complex.I) * G w)‖ = Real.exp (σ * (G w).im) := by
      rw [Complex.norm_exp]
      simp
    have h1 : ‖Complex.exp (-(σ * Complex.I) * G w)‖ ≤ 1 := by
      refine PhragmenLindelof.horizontal_strip (a := 0) (b := Real.pi)
        (f := fun w => Complex.exp (-(σ * Complex.I) * G w))
        ⟨(hd.1.const_mul _).cexp, (continuousOn_const.mul hd.2).cexp⟩
        ⟨0, by simp, 0, ?_⟩ (fun z hz => ?_) (fun z hz => ?_) hw.1 hw.2
      · refine Asymptotics.IsBigO.of_bound (Real.exp B) (mem_inf_of_right fun w hw => ?_)
        show ‖Complex.exp (-(σ * Complex.I) * G w)‖ ≤ _
        rw [hn]
        simp only [zero_mul, Real.exp_zero, norm_one, mul_one, Real.exp_le_exp]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, hσ, one_mul]
        exact hB w ⟨hw.1.le, hw.2.le⟩
      · rw [hn, h0 z hz, mul_zero, Real.exp_zero]
      · rw [hn, hπ z hz, mul_zero, Real.exp_zero]
    rwa [hn, Real.exp_le_one_iff] at h1
  have h1 := key 1 (by simp)
  have h2 := key (-1) (by simp)
  linarith

/-- A holomorphic function with real values is constant. -/
private theorem exists_eq_of_im_eq_zero {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩ' : IsPreconnected Ω)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G Ω) (h : ∀ z ∈ Ω, (G z).im = 0) :
    ∃ c, ∀ z ∈ Ω, G z = c := by
  refine hΩ.exists_is_const_of_deriv_eq_zero hΩ' hG fun z hz => ?_
  have h1 := (hG.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 := (Complex.imCLM.hasFDerivAt.comp z h1).unique
    ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) h))
  refine Complex.ext ?_ ?_
  · simpa using DFunLike.congr_fun h2 Complex.I
  · simpa using DFunLike.congr_fun h2 1

private theorem closure_openStrip : closure (Complex.im ⁻¹' Ioo 0 Real.pi) = endStrip := by
  rw [Complex.closure_preimage_im, closure_Ioo Real.pi_pos.ne]
  rfl

private theorem openStrip_subset : Complex.im ⁻¹' Ioo 0 Real.pi ⊆ endStrip :=
  fun _ hw => ⟨hw.1.le, hw.2.le⟩

private theorem exp_mem {w : ℂ} (hw : w ∈ endStrip) :
    Complex.exp w ∈ ({0}ᶜ : Set ℂ) ∩ upperHalf := by
  refine ⟨Complex.exp_ne_zero w, ?_⟩
  show 0 ≤ (Complex.exp w).im
  rw [Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hw.1 hw.2)

/-- A curve without energy on the half plane without the origin, in the coordinate of the strip. -/
private theorem exists_line_strip (hJ : IsCylindrical J) {T : Target}
    (hT : T ∈ cylindricalTargets J) {u : ℂ → Phase} (hu : IsBoundedCurve T L R upperHalf {0}ᶜ u)
    (h : ∀ z ∈ upperHalf, z ≠ 0 → T.density upperHalf u z = 0) : ∃ x : Phase, ‖x.2‖ = 1 ∧
      (∀ w ∈ endStrip, u (Complex.exp w) =
        (x.1 + ⟪(u (Complex.exp w)).1, x.2⟫ • x.2, ‖(u (Complex.exp w)).2‖ • x.2)) ∧
      DiffContOnCl ℂ (fun w => (Real.log ‖(u (Complex.exp w)).2‖ : ℂ) +
        (⟪(u (Complex.exp w)).1, x.2⟫ : ℝ) * Complex.I) (Complex.im ⁻¹' Ioo 0 Real.pi) := by
  have hp {z : ℂ} (hz : z ∈ {0}ᶜ ∩ upperHalf) : u z ∈ punctured := hu.mapsTo hz
  have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hHs {z : ℂ} (hz : 0 < z.im) : z ∈ ({0}ᶜ : Set ℂ) ∩ upperHalf :=
    ⟨fun h => by simp [mem_singleton_iff.1 h] at hz, hz.le⟩
  have hnhds {z : ℂ} (hz : 0 < z.im) : ({0}ᶜ : Set ℂ) ∩ upperHalf ∈ 𝓝 z :=
    mem_of_superset (hHo.mem_nhds hz) fun w hw => hHs hw
  have hd {z : ℂ} (hz : 0 < z.im) : fderivWithin ℝ u upperHalf z = fderiv ℝ u z :=
    fderivWithin_of_mem_nhds (mem_of_superset (hnhds hz) inter_subset_right)
  obtain ⟨x, hx, hu1, hg⟩ := exists_line hJ hT hHo (convex_halfSpace_im_gt 0).isPreconnected
    ⟨Complex.I, by simp⟩ (fun z hz => ((hu.contDiffOn.contDiffAt (hnhds hz)).differentiableAt
      (by simp)).differentiableWithinAt) (fun z hz => hp (hHs hz))
    (fun z hz => by
      rw [← hd hz, ← hT.1 (hp (hHs hz))]
      exact hu.holomorphic z (hHs hz))
    (fun z hz => by
      rw [← hd hz]
      exact h z (hHs hz).2 (hHs hz).1)
  have hexp {w : ℂ} (hw : w ∈ Complex.im ⁻¹' Ioo 0 Real.pi) : 0 < (Complex.exp w).im := by
    rw [Complex.exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hw)
  have hV : ContinuousOn (fun w => u (Complex.exp w)) endStrip :=
    hu.contDiffOn.continuousOn.comp Complex.continuous_exp.continuousOn fun w hw => exp_mem hw
  have ha : ContinuousOn (fun w => ⟪(u (Complex.exp w)).1, x.2⟫) endStrip :=
    hV.fst.inner continuousOn_const
  have hb : ContinuousOn (fun w => ‖(u (Complex.exp w)).2‖) endStrip := hV.snd.norm
  refine ⟨x, hx, ?_, hg.comp Complex.differentiable_exp.differentiableOn fun w hw => hexp hw, ?_⟩
  · have h1 : ContinuousOn (fun w => ((x.1 + ⟪(u (Complex.exp w)).1, x.2⟫ • x.2,
        ‖(u (Complex.exp w)).2‖ • x.2) : Phase)) endStrip :=
      ContinuousOn.prodMk (continuousOn_const.add (ha.smul continuousOn_const))
        (hb.smul continuousOn_const)
    have h2 : EqOn (fun w => u (Complex.exp w))
        (fun w => (x.1 + ⟪(u (Complex.exp w)).1, x.2⟫ • x.2, ‖(u (Complex.exp w)).2‖ • x.2))
        (Complex.im ⁻¹' Ioo 0 Real.pi) :=
      fun w hw => hu1 _ (hexp hw)
    exact h2.of_subset_closure hV h1 openStrip_subset closure_openStrip.ge
  · rw [closure_openStrip]
    exact (Complex.continuous_ofReal.comp_continuousOn (hb.log fun w hw =>
      norm_ne_zero_iff.2 (hp (exp_mem hw)))).add
        ((Complex.continuous_ofReal.comp_continuousOn ha).mul continuousOn_const)

/-- Along an edge the curve stays in `L` and does not move along its line. -/
private theorem edge_strip (hL : IsLagrangianCone L) {J : Phase → Phase →L[ℝ] Phase} {u : ℂ → Phase}
    (hu : IsCurve J L upperHalf {0}ᶜ u) {x : Phase}
    (hux : ∀ w ∈ endStrip, u (Complex.exp w) =
      (x.1 + ⟪(u (Complex.exp w)).1, x.2⟫ • x.2, ‖(u (Complex.exp w)).2‖ • x.2))
    {θ : ℝ} (hθ : θ = 0 ∨ θ = Real.pi) (t : ℝ) : u (Complex.exp (t + θ * Complex.I)) ∈ L ∧
      ⟪(u (Complex.exp (t + θ * Complex.I))).1, x.2⟫ =
        ⟪(u (Complex.exp (θ * Complex.I))).1, x.2⟫ := by
  have hw (t : ℝ) : (t + θ * Complex.I : ℂ) ∈ endStrip := by
    rcases hθ with rfl | rfl <;> simp [endStrip, Real.pi_pos.le]
  have h1 (t : ℝ) : u (Complex.exp (t + θ * Complex.I)) ∈ L := by
    refine hu.boundary ⟨(exp_mem (hw t)).1, ?_⟩
    rw [upperHalf, Complex.frontier_setOfPred_le_im]
    show (Complex.exp (t + θ * Complex.I)).im = 0
    rw [Complex.exp_im]
    rcases hθ with rfl | rfl <;> simp
  have h2 : ContDiff ℝ ∞ fun t : ℝ => u (Complex.exp (t + θ * Complex.I)) := by
    refine hu.contDiffOn.comp_contDiff (f := fun t : ℝ => Complex.exp (t + θ * Complex.I)) ?_
      fun t => exp_mem (hw t)
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.add contDiff_const)
  refine ⟨h1 t, ?_⟩
  have h3 : ContDiff ℝ ∞ fun t : ℝ => ⟪(u (Complex.exp (t + θ * Complex.I))).1, x.2⟫ :=
    h2.fst.inner ℝ contDiff_const
  have h4 (t : ℝ) : deriv (fun t : ℝ => ⟪(u (Complex.exp (t + θ * Complex.I))).1, x.2⟫) t = 0 := by
    have h5 := hL.inner_eq_zero _ h2 h1 t
    have h6 : HasDerivAt (fun t : ℝ => (u (Complex.exp (t + θ * Complex.I))).1)
        (deriv (fun t : ℝ => u (Complex.exp (t + θ * Complex.I))) t).1 t := by
      simpa using ((h2.differentiable (by simp)) t).hasDerivAt.hasFDerivAt.fst.hasDerivAt
    have h7 := (h6.inner ℝ (hasDerivAt_const t x.2)).deriv
    have h8 : ‖(u (Complex.exp (t + θ * Complex.I))).2‖ ≠ 0 :=
      norm_ne_zero_iff.2 (hu.mapsTo (exp_mem (hw t)))
    rw [congrArg Prod.snd (hux _ (hw t)), real_inner_smul_left] at h5
    rw [h7, inner_zero_right, zero_add, real_inner_comm]
    exact (mul_eq_zero.1 h5).resolve_left h8
  simpa using is_const_of_deriv_eq_zero (h3.differentiable (by simp)) h4 t 0

/-- A bounded curve without energy on the half plane without the origin is a cylinder over a
segment of the flow, of any length. -/
private theorem exists_eq_flowStrip (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    {T : Target} (hT : T ∈ cylindricalTargets J) {u : ℂ → Phase}
    (hu : IsBoundedCurve T L R upperHalf {0}ᶜ u)
    (h : ∀ z ∈ upperHalf, z ≠ 0 → T.density upperHalf u z = 0) :
    ∃ (x : Phase) (ℓ a : ℝ), ‖x.2‖ = 1 ∧ 0 < a ∧ x ∈ L ∧ reebFlow ℓ x ∈ L ∧
      ∀ z ∈ upperHalf, z ≠ 0 → u z = flowStrip x ℓ a 0 z := by
  obtain ⟨x, hx, hux, hg⟩ := exists_line_strip hJ hT hu h
  set s : ℂ → ℝ := fun w => ⟪(u (Complex.exp w)).1, x.2⟫ with hs
  set κ := (s (Real.pi * Complex.I) - s 0) / Real.pi with hκ
  have h0 (t : ℝ) : u (Complex.exp t) ∈ L ∧ s t = s 0 := by
    simpa [hs] using edge_strip hL hu.toIsCurve hux (.inl rfl) t
  have h1 (t : ℝ) : u (Complex.exp (t + Real.pi * Complex.I)) ∈ L ∧
      s (t + Real.pi * Complex.I) = s (Real.pi * Complex.I) :=
    edge_strip hL hu.toIsCurve hux (.inr rfl) t
  set G : ℂ → ℂ := fun w => (Real.log ‖(u (Complex.exp w)).2‖ : ℂ) + (s w : ℝ) * Complex.I -
    (κ * w + s 0 * Complex.I) with hGdef
  have hG : DiffContOnCl ℂ G (Complex.im ⁻¹' Ioo 0 Real.pi) := by
    refine hg.sub (Differentiable.diffContOnCl ?_)
    fun_prop
  have him (w : ℂ) : (G w).im = s w - (κ * w.im + s 0) := by
    simp [hGdef]
  have h2 {w : ℂ} (hw : w ∈ endStrip) : s w = κ * w.im + s 0 := by
    refine sub_eq_zero.1 ((him w).symm.trans (im_eq_zero_of_strip hG
      (B := R + (|κ| * Real.pi + |s 0|)) (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_) hw))
    · rw [him]
      have h3 : |s w| ≤ R := (abs_real_inner_le_norm _ _).trans
        ((by rw [hx, mul_one] : _ = _).trans_le (hu.norm_le _ (exp_mem hw)))
      have h4 : |κ * w.im| ≤ |κ| * Real.pi := by
        rw [abs_mul, abs_of_nonneg hw.1]
        exact mul_le_mul_of_nonneg_left hw.2 (abs_nonneg κ)
      exact (abs_sub _ _).trans (add_le_add h3 ((abs_add_le _ _).trans (add_le_add_left h4 _)))
    · have h3 : w = w.re := Complex.ext rfl (by simpa using hw)
      rw [him, h3, (h0 w.re).2]
      simp
    · have h3 : w = w.re + Real.pi * Complex.I := Complex.ext (by simp) (by simpa using hw)
      rw [him, h3, (h1 w.re).2, hκ]
      simp [Real.pi_ne_zero]
  obtain ⟨c, hc⟩ := exists_eq_of_im_eq_zero (isOpen_Ioo.preimage Complex.continuous_im)
    ((convex_Ioo 0 Real.pi).is_linear_preimage Complex.imLm.isLinear).isPreconnected hG.1
    fun w hw => by rw [him, h2 (openStrip_subset hw), sub_self]
  have h3 {w : ℂ} (hw : w ∈ endStrip) : Real.log ‖(u (Complex.exp w)).2‖ = κ * w.re + c.re := by
    have h4 : EqOn G (fun _ => c) (Complex.im ⁻¹' Ioo 0 Real.pi) := hc
    have h5 := congrArg Complex.re (h4.of_subset_closure hG.2 continuousOn_const subset_closure
      subset_rfl (closure_openStrip.ge hw))
    simp [hGdef] at h5
    linarith
  have h4 {w : ℂ} (hw : w ∈ endStrip) : u (Complex.exp w) =
      (x.1 + (κ * w.im + s 0) • x.2, (Real.exp c.re * Real.exp (κ * w.re)) • x.2) := by
    have h5 : 0 < ‖(u (Complex.exp w)).2‖ := norm_pos_iff.2 (hu.mapsTo (exp_mem hw))
    rw [← Real.exp_add, add_comm c.re, ← h3 hw, Real.exp_log h5, ← h2 hw]
    exact hux w hw
  have hI : (Real.pi * Complex.I : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  have h00 : (0 : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
  refine ⟨(x.1 + s 0 • x.2, x.2), κ * Real.pi, Real.exp c.re, hx, Real.exp_pos _, ?_, ?_,
    fun z hz hz0 => ?_⟩
  · have h5 := hL.scale_mem _ (h0 0).1 (Real.exp (-c.re)) (Real.exp_pos _)
    rw [Complex.ofReal_zero, h4 h00, scaleFibre, smul_smul] at h5
    simpa [← Real.exp_add] using h5
  · have h5 := hL.scale_mem _ (h1 0).1 (Real.exp (-c.re)) (Real.exp_pos _)
    rw [Complex.ofReal_zero, zero_add, h4 hI, scaleFibre, smul_smul] at h5
    simpa [← Real.exp_add, reebFlow, add_smul, add_comm, add_left_comm, add_assoc] using h5
  · have hw : Complex.log z ∈ endStrip := by
      constructor <;> rw [Complex.log_im]
      exacts [Complex.arg_nonneg_iff.2 hz, Complex.arg_le_pi z]
    have h5 := flowStrip_exp (x := (x.1 + s 0 • x.2, x.2)) (L := κ * Real.pi) (a := Real.exp c.re)
      (b := 0) hw.1 hw.2
    have h6 := h4 hw
    rw [Complex.exp_log hz0] at h5 h6
    rw [Complex.ofReal_zero, zero_add] at h5
    rw [h6, h5, mul_div_cancel_right₀ κ Real.pi_ne_zero, mul_comm κ Real.pi, ← mul_assoc,
      div_mul_cancel₀ _ Real.pi_ne_zero]
    refine Prod.ext ?_ rfl
    show x.1 + _ = x.1 + s 0 • x.2 + _ • x.2
    module

/-- The action of a cylinder over a segment of the flow is the length of the segment. -/
theorem halfAction_flowStrip {T : Target} (hT : T ∈ cylindricalTargets J) {x : Phase}
    (hx : ‖x.2‖ = 1) {ℓ a : ℝ} (ha : 0 < a) {u : ℂ → Phase}
    (hu : ∀ z ∈ upperHalf, z ≠ 0 → u z = flowStrip x ℓ a 0 z) {r : ℝ} (hr : 0 < r) :
    T.halfAction u 0 r = ℓ := by
  have key (t : ℝ) (ht : t ∈ uIcc 0 Real.pi) :
      T.form (u ((0 : ℝ) + r * Complex.exp (t * Complex.I)))
        (fderivWithin ℝ u upperHalf ((0 : ℝ) + r * Complex.exp (t * Complex.I))
          (r * Complex.exp (t * Complex.I) * Complex.I)) = ℓ / Real.pi := by
    rw [Complex.ofReal_zero, zero_add]
    set z := (r * Complex.exp (t * Complex.I) : ℂ)
    have hz0 : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)
    have hz : z ∈ upperHalf := by
      rw [uIcc_of_le Real.pi_pos.le] at ht
      show 0 ≤ (r * Complex.exp (t * Complex.I)).im
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hr.le (Real.sin_nonneg_of_mem_Icc ht)
    have hz0' : z ≠ (0 : ℝ) := by simpa using hz0
    have h1 : fderivWithin ℝ u upperHalf z = fderiv ℝ (flowStrip x ℓ a 0) z := by
      have h3 : u =ᶠ[𝓝[upperHalf] z] flowStrip x ℓ a 0 := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (isOpen_ne.mem_nhds hz0)] with w hw hw0 using hu w hw hw0
      rw [h3.fderivWithin_eq (hu z hz hz0)]
      exact fderivWithin_eq_fderiv (uniqueDiffWithinAt_upper hz)
        ((contDiffAt_flowStrip hz hz0').differentiableAt (by simp))
    have h2 : fderiv ℝ (flowStrip x ℓ a 0) z (z * Complex.I) = ((ℓ / Real.pi) • x.2, 0) := by
      have h3 : HasDerivAt (fun w : ℂ => halfLog (w - (0 : ℝ))) z⁻¹ z := by
        simpa using hasDerivAt_halfLog hz hz0
      have h4 := (hasFDerivAt_flowLine (x := x) (L := ℓ) (a := a) (halfLog (z - (0 : ℝ)))).comp z
        (h3.hasFDerivAt.restrictScalars ℝ)
      have h5 : (z * Complex.I) • z⁻¹ = Complex.I := by
        rw [smul_eq_mul]
        field_simp
      refine (congrArg (fun D : ℂ →L[ℝ] Phase => D (z * Complex.I)) h4.fderiv).trans
        ((congrArg (flowLineDeriv x ℓ a (halfLog (z - (0 : ℝ)))) h5).trans ?_)
      simp [flowLineDeriv]
    have h3 : u z ∈ punctured := by
      rw [hu z hz hz0]
      exact flowStrip_snd_ne_zero hx ha.ne' z
    rw [h1, h2, Target.form, hT.2 h3, hu z hz hz0]
    set e := a * Real.exp (ℓ / Real.pi * (halfLog (z - (0 : ℝ))).re)
    have he : 0 < e := by positivity
    show ‖e • x.2‖⁻¹ * ⟪e • x.2, (ℓ / Real.pi) • x.2⟫ = ℓ / Real.pi
    rw [norm_smul, hx, Real.norm_of_nonneg he.le, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx, mul_one, one_pow, mul_one, inv_mul_cancel_left₀ he.ne']
  rw [Target.halfAction, intervalIntegral.integral_congr key, intervalIntegral.integral_const]
  simp [Real.pi_ne_zero, mul_div_cancel₀]

private theorem reebFlow_zero (x : Phase) : reebFlow 0 x = x := by
  simp [reebFlow]

private theorem reebFlow_reebFlow (s t : ℝ) (x : Phase) :
    reebFlow s (reebFlow t x) = reebFlow (t + s) x := by
  simp [reebFlow, add_smul, add_assoc]

/-- The point over the positive real numbers in the cylinder over a chord. -/
def cylinderStart (c : Chord L × Bool) : Phase :=
  reebFlow (bif c.2 then c.1.length else 0) c.1.start

/-- The cylinders over chords are cylinders over segments of the flow. -/
theorem chordCylinders_map (c : Chord L × Bool) (z : ℂ) : (chordCylinders L).map c z =
    flowStrip (cylinderStart c) ((chordCylinders L).action c) 1 0 z := by
  obtain ⟨c, _ | _⟩ := c
  · simp [chordCylinders, cylinderStart, flowStrip, flowLine, flowCylinder, reebFlow]
  · refine Prod.ext ?_ ?_
    · simp [chordCylinders, cylinderStart, flowStrip, flowLine, flowCylinder, reebFlow]
      rw [sub_div, div_self Real.pi_ne_zero]
      module
    · simp [chordCylinders, cylinderStart, flowStrip, flowLine, flowCylinder, reebFlow, neg_div]

theorem scaleFibre_flowStrip (x : Phase) (ℓ a : ℝ) (z : ℂ) :
    scaleFibre a (flowStrip x ℓ 1 0 z) = flowStrip x ℓ a 0 z := by
  simp [scaleFibre, flowStrip, flowLine, mul_smul]

/-- A bounded curve without energy on the half plane without the origin is constant or a translate
of a cylinder over a chord. -/
theorem exists_eq_cylinder_of_density_eq_zero (hJ : IsCylindrical J) (hL : IsLagrangianCone L)
    {T : Target} (hT : T ∈ cylindricalTargets J) {u : ℂ → Phase}
    (hu : IsBoundedCurve T L R upperHalf {0}ᶜ u)
    (h : ∀ z ∈ upperHalf, z ≠ 0 → T.density upperHalf u z = 0) :
    (∃ y, ∀ z ∈ upperHalf, z ≠ 0 → u z = y) ∨
      ∃ i, T.halfAction u 0 1 = (chordCylinders L).action i ∧ ∃ s : ℝ, 0 < s ∧
        ∀ z ∈ upperHalf, z ≠ 0 → u z = scaleFibre s ((chordCylinders L).map i z) := by
  obtain ⟨x, ℓ, a, hx, ha, hxL, hxL', hux⟩ := exists_eq_flowStrip hJ hL hT hu h
  have hact := halfAction_flowStrip hT hx ha hux one_pos
  rcases lt_trichotomy ℓ 0 with hℓ | hℓ | hℓ
  · right
    have h1 : reebFlow (-ℓ) (reebFlow ℓ x) = x := by
      rw [reebFlow_reebFlow, add_neg_cancel, reebFlow_zero]
    refine ⟨(⟨reebFlow ℓ x, -ℓ, neg_pos.2 hℓ, hx, hxL', h1.symm ▸ hxL⟩, true),
      hact.trans (neg_neg ℓ).symm, a, ha, fun z hz hz0 => ?_⟩
    rw [hux z hz hz0, chordCylinders_map, scaleFibre_flowStrip]
    simp [cylinderStart, chordCylinders, h1]
  · left
    refine ⟨(x.1, a • x.2), fun z hz hz0 => ?_⟩
    rw [hux z hz hz0, hℓ]
    simp [flowStrip, flowLine]
  · right
    refine ⟨(⟨x, ℓ, hℓ, hx, hxL, hxL'⟩, false), hact, a, ha, fun z hz hz0 => ?_⟩
    rw [hux z hz hz0, chordCylinders_map, scaleFibre_flowStrip]
    simp [cylinderStart, chordCylinders, reebFlow_zero]

/-- A bounded curve without energy on the plane or on the half plane is constant. -/
theorem exists_eq_of_density_eq_zero (hJ : IsCylindrical J) (hL : IsLagrangianCone L) {T : Target}
    (hT : T ∈ cylindricalTargets J) {S : Set ℂ} (hS : S = univ ∨ S = upperHalf) {u : ℂ → Phase}
    (hu : IsBoundedCurve T L R S univ u) (h : ∀ z ∈ S, T.density S u z = 0) :
    ∃ y, ∀ z ∈ S, u z = y := by
  rcases hS with rfl | rfl
  · exact (exists_eq_plane hJ hT hu fun z => h z (mem_univ z)).imp fun y hy z _ => hy z
  have hsub : ({0}ᶜ ∩ upperHalf : Set ℂ) ⊆ univ ∩ upperHalf :=
    inter_subset_inter_left _ (subset_univ _)
  have hu' : IsBoundedCurve T L R upperHalf {0}ᶜ u :=
    ⟨⟨isOpen_compl_singleton, hu.contDiffOn.mono hsub, hu.mapsTo.mono_left hsub,
      fun z hz => hu.holomorphic z (hsub hz), fun z hz => hu.boundary ⟨mem_univ z, hz.2⟩⟩,
      fun z hz => hu.norm_le z (hsub hz)⟩
  have hc : ContinuousOn u upperHalf := hu.contDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩
  obtain ⟨x, ℓ, a, hx, -, -, -, hux⟩ := exists_eq_flowStrip hJ hL hT hu' fun z hz _ => h z hz
  -- the limits from the right and from the left
  have h1 {F : Type} [TopologicalSpace F] [T2Space F] {f : Phase → F} (hf : Continuous f) (σ : ℝ)
      {y : F} (hy : ∀ t : ℝ, 0 < t → f (u (σ * t : ℝ)) = y) : f (u 0) = y := by
    have h2 : Tendsto (fun n : ℕ => ((σ * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop
        (𝓝[upperHalf] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => (Complex.ofReal_im _).ge⟩
      have h3 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul σ
      rw [mul_zero] at h3
      exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h3
    exact tendsto_nhds_unique ((hf.tendsto _).comp ((hc 0 (by simp [upperHalf])).tendsto.comp h2))
      (tendsto_const_nhds.congr fun n => (hy _ (by positivity)).symm)
  have hℓ : ℓ = 0 := by
    have h2 := h1 continuous_fst 1 (y := x.1) fun t ht => by
      rw [hux _ (by simp [upperHalf]) (by simpa using ht.ne')]
      exact flowStrip_fst_right (by simpa using ht)
    have h3 := h1 continuous_fst (-1) (y := (reebFlow ℓ x).1) fun t ht => by
      rw [hux _ (by simp [upperHalf]) (by simpa using ht.ne')]
      exact flowStrip_fst_left (by simpa using ht)
    have h4 : ℓ • x.2 = 0 := by simpa [reebFlow] using h2.symm.trans h3
    exact (smul_eq_zero.1 h4).resolve_right (unit_ne_zero hx)
  have h2 {z : ℂ} (hz : z ∈ upperHalf) (hz0 : z ≠ 0) : u z = (x.1, a • x.2) := by
    rw [hux z hz hz0, hℓ]
    simp [flowStrip, flowLine]
  refine ⟨(x.1, a • x.2), fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · exact h1 continuous_id 1 fun t ht => h2 (by simp [upperHalf]) (by simpa using ht.ne')
  · exact h2 hz hz0

end KnotContact.Compactness
