/-
The ends of the discs of a cobordism: the structure there, and the radial field.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismGauge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images

/-!
# Ends of discs of cobordisms

Near its punctures a disc of a cobordism is in one of the cylindrical ends.  There the almost
complex structure does not see the scale of covectors, and the radial field tends to the radial
vector.

## Main results

* `KnotContact.Cobordism.Disc.hasRadial`: the radial section.
* `KnotContact.Cobordism.Disc.image_mem_discTargets`: the images of the added unknowns.
-/

open Set Filter Topology
open scoped ContDiff
open Bornology (cobounded)

noncomputable section

namespace KnotContact

section Ends

variable {p : ℂ → Prop} {R : ℝ}

private theorem eventually_stripEnd {σ : ℝ} (h : ∀ w ∈ endStrip, R ≤ σ * w.re → p w) :
    ∀ᶠ w in Compactness.stripEnd σ, p w := by
  filter_upwards [mem_inf_of_right (mem_principal_self _),
    mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop R))] with w hw hR using h w hw hR

/-- What holds at the end of the strip at infinity holds near infinity. -/
theorem eventually_cobounded_of_forall_exp
    (h : ∀ w ∈ endStrip, R ≤ 1 * w.re → p (Complex.exp w)) :
    ∀ᶠ z in cobounded ℂ, z ∈ upperHalf → p z := by
  have h1 := Compactness.tendsto_log_infinity.eventually (eventually_stripEnd h)
  rw [eventually_inf_principal] at h1
  filter_upwards [h1, Bornology.eventually_ne_cobounded 0] with z hz h0 hzu
  rw [← Complex.exp_log h0]
  exact hz hzu

/-- What holds at the end of the strip at a real point holds near this point. -/
theorem eventually_nhds_of_forall_exp {a : ℝ}
    (h : ∀ w ∈ endStrip, R ≤ -1 * w.re → p (a + Complex.exp w)) :
    ∀ᶠ z in 𝓝 (a : ℂ), z ∈ upperHalf → z ≠ a → p z := by
  have h1 := (Compactness.tendsto_log_sub a).eventually (eventually_stripEnd h)
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with z hz hzu h0
  have h2 := hz ⟨hzu, h0⟩
  rwa [Complex.exp_log (sub_ne_zero.2 h0), add_sub_cancel] at h2

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

/-- The radial vector of a chord. -/
theorem LinkChord.radial_eq (hJ : IsCylindrical J) (c : LinkChord K p) :
    c.radial J = fun i => -((c.start.2 i : ℂ) * Complex.I) := by
  have h0 : c.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [c.norm_start])
  refine (hJ.inverse_complexFrame_radial h0
    ((isComplex_linkTarget (K := K) (p := p) hJ).isInvertible h0)).trans (funext fun i => ?_)
  rw [c.norm_start, inv_one, one_mul]

theorem LinkChord.radial_ne_zero (hJ : IsCylindrical J) (c : LinkChord K p) : c.radial J ≠ 0 := by
  intro h
  rw [c.radial_eq hJ] at h
  have h1 : c.start.2 = 0 := by
    ext i
    simpa using congrFun h i
  simpa [h1] using c.norm_start

/-- The direction of the covectors tends to that of the chord. -/
theorem isExpDecaying_radial {c : LinkChord K p} {b : Bool} {x σ : ℝ} {u : ℂ → Phase}
    (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u x σ (c.cylinder b)) :
    IsExpDecaying σ fun w => (fun i => -((‖(u (x + Complex.exp w)).2‖⁻¹ *
      (u (x + Complex.exp w)).2 i : ℝ) * Complex.I) : Vec) -
        fun i => -((c.start.2 i : ℂ) * Complex.I) := by
  let G (y : Phase) : Vec := fun i => -((‖y.2‖⁻¹ * y.2 i : ℝ) * Complex.I)
  have hn {y : Phase} (h : y ∈ {y : Phase | y.2 ≠ 0}) : ‖y.2‖ ≠ 0 := norm_ne_zero_iff.2 h
  have hG : ContDiffOn ℝ ∞ G {y | y.2 ≠ 0} := contDiffOn_pi.2 fun i =>
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (((contDiff_snd.contDiffOn.norm ℝ fun _ h => h).inv
      fun _ h => hn h).mul ((EuclideanSpace.proj i).contDiff.comp
        contDiff_snd).contDiffOn)).mul contDiffOn_const).neg
  have hs (r : ℝ) (y : Phase) (hr : 0 < r) (_ : y.2 ≠ 0) : G (scaleFibre r y) = G y :=
    funext fun i => by
      simp only [G, scaleFibre, norm_smul, Real.norm_of_nonneg hr.le, PiLp.smul_apply, smul_eq_mul]
      rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hr.ne', one_mul]
  refine (isExpDecaying_comp hG hs (c.isCylinderMap b) hσ hu h).congr (R := 0) fun w _ _ => ?_
  have h0 : c.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [c.norm_start])
  obtain ⟨r, hr, h1⟩ : ∃ r : ℝ, 0 < r ∧ (c.cylinder b (w.im * Complex.I)).2 = r • c.start.2 :=
    ⟨_, Real.exp_pos _, rfl⟩
  have h2 : G (c.cylinder b (w.im * Complex.I)) = G c.start := by
    rw [← hs r c.start hr h0]
    exact funext fun i => by simp only [G, h1, scaleFibre]
  rw [h2]
  refine congrArg (_ - ·) (funext fun i => ?_)
  simp [G, c.norm_start]

end Ends

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {y : Phase}

/-- At the upper end the structure does not see the scale of covectors. -/
theorem eventually_apply_scale_of_ratio_lt (hJ : IsCylindrical J₁)
    (hy : C.ratio < ‖(cotangentLift C.map y).2‖) : ∀ᶠ c : ℝ in 𝓝 1, ∀ v,
      C.acs (scaleFibre c y) (scaleFibre c v) = scaleFibre c (C.acs y v) := by
  have h1 : ∀ᶠ c : ℝ in 𝓝 1, C.ratio < c * ‖(cotangentLift C.map y).2‖ :=
    (continuous_id.mul continuous_const).continuousAt.eventually_const_lt (by simpa using hy)
  filter_upwards [h1, lt_mem_nhds one_pos] with c h2 hc v
  have h0 : (cotangentLift C.map y).2 ≠ 0 := norm_pos_iff.1 (C.ratio_pos.trans hy)
  have h3 : C.ratio ≤ ‖(cotangentLift C.map (scaleFibre c y)).2‖ := by
    rw [cotangentLift_scaleFibre, scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
    exact h2.le
  refine (isInvertible_fderiv_cotangentLift C.map (scaleFibre c y)).bijective.injective ?_
  rw [← C.apply_fderiv_of_ratio_le h3, Compactness.fderiv_cotangentLift_scaleFibre,
    Compactness.fderiv_cotangentLift_scaleFibre, cotangentLift_scaleFibre,
    ← C.apply_fderiv_of_ratio_le hy.le]
  exact hJ.apply_scale _ c h0 hc _

/-- At the lower end the structure does not see the scale of covectors. -/
theorem eventually_apply_scale_of_norm_lt (hJ : IsCylindrical J₀) (hy : y.2 ≠ 0) (h : ‖y.2‖ < 1) :
    ∀ᶠ c : ℝ in 𝓝 1, ∀ v,
      C.acs (scaleFibre c y) (scaleFibre c v) = scaleFibre c (C.acs y v) := by
  have h1 : ∀ᶠ c : ℝ in 𝓝 1, c * ‖y.2‖ < 1 :=
    (continuous_id.mul continuous_const).continuousAt.eventually_lt_const (by simpa using h)
  filter_upwards [h1, lt_mem_nhds one_pos] with c h2 hc v
  rw [C.lower y hy h.le, C.lower (scaleFibre c y) (smul_ne_zero hc.ne' hy) (by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
    exact h2.le)]
  exact hJ.apply_scale y c hy hc v

namespace Disc

variable {C} (D : C.Disc)

/-- Near its punctures a disc is in the ends of the cobordism. -/
theorem eventually_apply_scale (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (i : Fin D.arity) : ∀ᶠ z in 𝓝 (D.puncture i : ℂ), z ∈ puncturedHalf D.puncture →
      ∀ᶠ c : ℝ in 𝓝 1, ∀ v, C.acs (scaleFibre c (D.toFun z)) (scaleFibre c v) =
        scaleFibre c (C.acs (D.toFun z) v) := by
  have h := D.isDisc.asymptotic i
  generalize D.chord i = e at h
  rcases e with c | c
  · obtain ⟨R, hR⟩ := IsAsymptoticToCylinder.exists_norm_lt (c := c) h one_pos
    filter_upwards [eventually_nhds_of_forall_exp (p := fun z => ‖(D.toFun z).2‖ < 1) hR]
      with z hz hzx
    exact C.eventually_apply_scale_of_norm_lt hJ₀ (D.isDisc.fibre_ne_zero z hzx)
      (hz hzx.1 (hzx.2 i))
  · obtain ⟨R, hR⟩ := (D.isAsymptotic_lift (c := c) (b := true) (.inr rfl) h).exists_lt_norm rfl
      C.ratio
    filter_upwards [eventually_nhds_of_forall_exp
      (p := fun z => C.ratio < ‖(cotangentLift C.map (D.toFun z)).2‖) hR] with z hz hzx
    exact C.eventually_apply_scale_of_ratio_lt hJ₁ (hz hzx.1 (hzx.2 i))

/-- Near infinity a disc is in the upper end of the cobordism. -/
theorem eventually_ratio_lt : ∀ᶠ z in cobounded ℂ, z ∈ puncturedHalf D.puncture →
    C.ratio < ‖(cotangentLift C.map (D.toFun z)).2‖ := by
  obtain ⟨R, hR⟩ := (D.isAsymptotic_lift (.inl rfl) D.isDisc.asymptotic_top).exists_lt_norm rfl
    C.ratio
  simp only [Complex.ofReal_zero, zero_add] at hR
  filter_upwards [eventually_cobounded_of_forall_exp
    (p := fun z => C.ratio < ‖(cotangentLift C.map (D.toFun z)).2‖) hR] with z hz hzx using hz hzx.1

/-- The images of the added unknowns are admitted right-hand sides. -/
theorem image_mem_discTargets (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (j : Fin (D.arity * 2)) : D.problem.image j ∈ discTargets D.puncture :=
  D.isDisc.image_mem_discTargets (C.isComplex_target hC) (D.eventually_apply_scale hJ₀ hJ₁) j

/-- The radial field in the complex frame, at the upper end. -/
theorem radialField_eq (hC : C.IsShort) (hJ : IsCylindrical J₁) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture)
    (h : C.ratio < ‖(cotangentLift C.map (D.toFun z)).2‖) :
    C.target.radialField D.puncture D.toFun z = fun i =>
      -((‖(cotangentLift C.map (D.toFun z)).2‖⁻¹ * (cotangentLift C.map (D.toFun z)).2 i : ℝ) *
        Complex.I) := by
  set y := D.toFun z
  have hL := isInvertible_fderiv_cotangentLift C.map y
  have hy : (cotangentLift C.map y).2 ≠ 0 := norm_pos_iff.1 (C.ratio_pos.trans h)
  have hi := (isComplex_linkTarget (K := K₁) (p := p₁) hJ).isInvertible hy
  have hT := (C.isComplex_target hC).isInvertible (D.isDisc.fibre_ne_zero z hz)
  have h1 : fderiv ℝ (cotangentLift C.map) y (0, y.2) = (0, (cotangentLift C.map y).2) := by
    have h2 := fderiv_cotangentLift_adjoint C.map y (cotangentLift C.map y).2
    rwa [show ContinuousLinearMap.adjoint (fderiv ℝ C.map y.1) (cotangentLift C.map y).2 = y.2 from
      (isInvertible_adjoint_fderiv C.map y.1).self_apply_inverse _] at h2
  rw [← hJ.inverse_complexFrame_radial hy hi]
  refine (if_pos hz).trans (hT.inverse_apply_eq.2 (hL.bijective.injective ?_))
  rw [h1, ← ContinuousLinearMap.comp_apply, ← C.complexFrame_of_ratio_le h.le]
  exact (hi.self_apply_inverse _).symm

/-- **The radial section.** -/
theorem hasRadial (hC : C.IsShort) (hJ₁ : IsCylindrical J₁) (V₀ : LinkField K₀ p₀) :
    D.problem.HasRadial := by
  refine D.isDisc.hasRadial (C.isComplex_target hC) ?_ (fun s hs => ?_) ?_ ?_
  · filter_upwards [D.eventually_ratio_lt] with z hz hzx
    exact C.eventually_apply_scale_of_ratio_lt hJ₁ (hz hzx)
  · have h1 := D.isDisc.boundary s hs
    have h2 : (D.toFun s).2 ≠ 0 := h1.elim (fun h => h.1) fun h => h.2
    rw [C.range_boundary V₀ hC h1]
    refine ⟨‖(D.toFun s).2‖⁻¹ • fun i => (D.toFun s).2 i, ?_⟩
    rw [map_smul, V₀.frame_covector h2, inv_smul_smul₀ (norm_ne_zero_iff.2 h2)]
  · exact D.top.radial_ne_zero hJ₁
  · obtain ⟨R, hR, hus⟩ := D.isDisc.exists_contDiffOn_exp 0 (σ := 1) one_ne_zero
    have h1 := D.isAsymptotic_lift (.inl rfl) D.isDisc.asymptotic_top
    obtain ⟨R', hR'⟩ := h1.exists_lt_norm rfl C.ratio
    have h2 := isExpDecaying_radial (c := D.top) (.inl rfl)
      ((contDiff_cotangentLift C.map).comp_contDiffOn hus) h1
    refine h2.congr (R := max R R') fun w hw hr => ?_
    have h3 := hR' w hw ((le_max_right _ _).trans hr.le)
    have h4 := hR w hw ((le_max_left _ _).trans hr.le)
    simp only [Complex.ofReal_zero, zero_add] at h3 h4 ⊢
    rw [D.top.radial_eq hJ₁, D.radialField_eq hC hJ₁ h4 h3]

end Disc

end Cobordism

end KnotContact

end
