/-
The area that the lines of a disc sweep out.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CurveEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Reparametrise
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.CircleBound
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.HalfPlane
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The area of the lines of a disc

The oriented lines through the points of a disc sweep out an area that is at most the length of the
chord at its positive puncture, for all cylindrical structures.

## Main results

* `KnotContact.ConeDisc.energy_eq`: the energy of a disc is the length of the positive chord
  less those of the negative ones.
* `KnotContact.ConeDisc.integral_lineDensity_le`: the area of the lines.
* `KnotContact.exists_forall_length_le`: the chords of a knot have bounded length.
* `KnotContact.exists_forall_integral_lineDensity_le`: a bound for all discs on a knot.
-/

open Bornology Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The target of a cylindrical structure. -/
private def target (J : Phase → Phase →L[ℝ] Phase) : Target := ⟨J, fun x => ‖x.2‖⁻¹⟩

private theorem target_mem (J : Phase → Phase →L[ℝ] Phase) : target J ∈ cylindricalTargets J :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The energy of a disc** is the length of the positive chord less those of the negative ones. -/
theorem ConeDisc.energy_eq (D : ConeDisc K J) {T : Target}
    (hT : T ∈ cylindricalTargets J) :
    T.energy upperHalf {z | ∀ i, z ≠ D.puncture i} D.toFun =
      ENNReal.ofReal (D.positive.length - ∑ i, (D.negative i).length) := by
  have hu := D.isDisc.isCurve
  have hn (c : ReebChord K) : ‖c.start.2‖ = 1 := by
    obtain ⟨s, -, h, -⟩ := c.start_mem
    exact h
  have hc (c : ReebChord K) : chordCylinder c = flowCylinder c.start c.length := rfl
  refine ((isFamily_cylindricalTargets D.cylindrical).energy_eq_of_tendsto
    (isLagrangianCone_conormalCone K) hT D.puncture_strictMono.injective
    { hu with
      holomorphic := fun z hz => by
        rw [hT.1 (hu.mapsTo hz)]
        exact hu.holomorphic z hz } ?_ fun i => ?_).2
  · refine tendsto_halfAction_end hT hu.contDiffOn hu.isOpen hu.mapsTo (hn D.positive) ?_
      (hc D.positive ▸ D.isDisc.asymptotic_top) (eventually_gt_atTop 0)
      (by simpa using Real.tendsto_log_atTop)
    filter_upwards [tendsto_exp_infinity.eventually (eventually_all.2 fun i =>
      eventually_ne_cobounded (D.puncture i : ℂ))] with w hw i
    simpa using hw i
  · refine tendsto_halfAction_end hT hu.contDiffOn hu.isOpen hu.mapsTo (hn (D.negative i)) ?_
      (hc (D.negative i) ▸ D.isDisc.asymptotic i) self_mem_nhdsWithin
      (by simpa using Real.tendsto_log_nhdsGT_zero)
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact .of_forall fun w h => Complex.exp_ne_zero w (by simp [hj] at h)
    · have h1 : Tendsto (fun w => (D.puncture i : ℂ) + Complex.exp w) (stripEnd (-1))
          (𝓝 (D.puncture i)) := by simpa using tendsto_exp_zero.const_add (D.puncture i : ℂ)
      exact h1.eventually_ne (by exact_mod_cast (D.puncture_strictMono.injective.ne hj).symm)

/-- The energy density is the density of the area of the lines. -/
theorem density_eq_lineDensity {T : Target} (hT : T ∈ cylindricalTargets J) {u : ℂ → Phase} {z : ℂ}
    (hz : (u z).2 ≠ 0) (hu : DifferentiableAt ℝ u z) :
    T.density univ u z = lineDensity (fun z => orientedLine (u z)) z := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_orientedLine hz
  have h1 : HasFDerivAt (fun z => orientedLine (u z)) (L.comp (fderiv ℝ u z)) z :=
    hL.comp z hu.hasFDerivAt
  rw [Target.density, Target.area_eq hT hz, lineDensity, h1.fderiv, fderivWithin_univ]
  simp only [ContinuousLinearMap.comp_apply, hLv]
  obtain ⟨h2, h3⟩ := contactPart_mem hz (fderiv ℝ u z 1)
  obtain ⟨h4, h5⟩ := contactPart_mem hz (fderiv ℝ u z Complex.I)
  generalize contactPart (u z) (fderiv ℝ u z 1) = a at *
  generalize contactPart (u z) (fderiv ℝ u z Complex.I) = b at *
  rw [real_inner_comm] at h3 h5
  simp only [liouvillePairing, inner_sub_right, real_inner_smul_right, h3, h5,
    real_inner_comm a.2 b.2]
  ring

/-- **The area of the lines** of a disc is at most the length of its positive chord. -/
theorem ConeDisc.integral_lineDensity_le (D : ConeDisc K J) {h : ℂ → ℂ} {R : ℝ}
    (hh : DifferentiableOn ℂ h (ball 0 R)) (hi : InjOn h (ball 0 R))
    (hm : MapsTo h (ball 0 R) {z | 0 < z.im}) :
    ∫ z in ball 0 R, lineDensity (fun z => orientedLine (D.toFun (h z))) z ≤ D.positive.length := by
  have hT := target_mem J
  set T := target J
  have hop {z : ℂ} (hz : 0 < z.im) : z ∈ puncturedHalf D.puncture :=
    ⟨hz.le, fun i hi => hz.ne' (hi ▸ Complex.ofReal_im _)⟩
  have hdom : {z : ℂ | 0 < z.im} ⊆ {z : ℂ | ∀ i, z ≠ D.puncture i} ∩ upperHalf :=
    fun z hz => ⟨(hop hz).2, (hop hz).1⟩
  have himg : IsOpen (h '' ball 0 R) := by
    rcases le_or_gt R 0 with hR | hR
    · simp [ball_eq_empty.2 hR]
    · refine ((hh.analyticOnNhd isOpen_ball).is_constant_or_isOpen
        (convex_ball 0 R).isPreconnected).resolve_left ?_ _ subset_rfl isOpen_ball
      rintro ⟨w, hw⟩
      have h1 : (R / 2 : ℂ) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff]
        simp [abs_of_pos hR, hR]
      have h2 := hi h1 (mem_ball_self hR) ((hw _ h1).trans (hw _ (mem_ball_self hR)).symm)
      simp [hR.ne'] at h2
  have hsub : h '' ball 0 R ⊆ {z | 0 < z.im} := hm.image_subset
  have h1 : T.energy univ (ball 0 R) (D.toFun ∘ h) =
      T.energy upperHalf (h '' ball 0 R) D.toFun := by
    refine T.energy_comp (D.contDiffOn.mono fun z hz => hop (hsub hz.1)) himg uniqueDiffOn_univ
      MeasurableSet.univ isOpen_ball hh (by rwa [inter_univ]) ?_
    rw [inter_univ]
    exact (inter_eq_left.2 fun z hz => (hop (hsub hz)).1).symm
  have h2 : T.energy univ (ball 0 R) (D.toFun ∘ h) ≤ ENNReal.ofReal D.positive.length := by
    rw [h1]
    refine (lintegral_mono_set (inter_subset_inter_left _ (hsub.trans hdom |>.trans
      inter_subset_left))).trans ((D.energy_eq hT).le.trans (ENNReal.ofReal_le_ofReal ?_))
    exact sub_le_self _ (Finset.sum_nonneg fun i _ => (D.negative i).length_pos.le)
  have hc : IsCurve J (conormalCone K) univ (ball 0 R) (D.toFun ∘ h) :=
    D.isDisc.isCurve.comp (fun x hx => D.cylindrical.apply_apply x hx) uniqueDiffOn_univ isOpen_ball
      hh (fun z hz => hdom (hm hz.1)) (by simp [mapsTo_empty])
  have hd : EqOn (T.density univ (D.toFun ∘ h))
      (lineDensity fun z => orientedLine (D.toFun (h z))) (ball 0 R) := fun z hz =>
    density_eq_lineDensity hT (D.fibre_ne_zero _ (hop (hm hz))) <|
      (hc.contDiffOn.differentiableOn (by simp)).differentiableAt
        (by simpa using isOpen_ball.mem_nhds hz)
  have h0 : ∀ z ∈ ball (0 : ℂ) R, 0 ≤ lineDensity (fun z => orientedLine (D.toFun (h z))) z :=
    fun z hz => hd hz ▸ (isFamily_cylindricalTargets D.cylindrical).density_nonneg hT hc
      ⟨hz, mem_univ z⟩
  by_cases hint : IntegrableOn (lineDensity fun z => orientedLine (D.toFun (h z))) (ball 0 R)
  · rw [← ENNReal.ofReal_le_ofReal_iff D.positive.length_pos.le,
      ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_ball h0)]
    refine le_trans (le_of_eq ?_) h2
    rw [Target.energy, inter_univ]
    exact setLIntegral_congr_fun measurableSet_ball fun z hz => by rw [hd hz]
  · rw [integral_undef hint]
    exact D.positive.length_pos.le

/-- The chords of a knot have bounded length. -/
theorem exists_forall_length_le (K : SpaceKnot) : ∃ E, ∀ c : ReebChord K, c.length ≤ E := by
  obtain ⟨R, hR⟩ := exists_norm_fst_le K 0
  have h {x : Phase} (hx : x ∈ unitConormal K) : ‖x.2‖ = 1 ∧ ‖x.1‖ ≤ R := by
    obtain ⟨s, h1, h2, h3⟩ := hx
    exact ⟨h2, hR x (.inl ⟨norm_ne_zero_iff.1 (h2 ▸ one_ne_zero), s, h1, h3⟩)⟩
  refine ⟨R + R, fun c => ?_⟩
  obtain ⟨h1, h2⟩ := h c.start_mem
  have h3 := (norm_sub_le _ _).trans (add_le_add (h c.finish_mem).2 h2)
  rwa [reebFlow, add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_of_nonneg c.length_pos.le]
    at h3

/-- The area of the lines of all discs is bounded in coordinates on the unit disc. -/
theorem exists_forall_integral_lineDensity_le (K : SpaceKnot) :
    ∃ E, ∀ (J : Phase → Phase →L[ℝ] Phase) (D : ConeDisc K J) (w₀ : ℂ) (R : ℝ),
      0 < w₀.im → R < 1 → ∫ w in ball (0 : ℂ) R,
        lineDensity (fun w => orientedLine (D.toFun (toHalf w₀ w))) w ≤ E := by
  obtain ⟨E, hE⟩ := exists_forall_length_le K
  refine ⟨E, fun J D w₀ R hw₀ hR => (D.integral_lineDensity_le ?_ ?_ ?_).trans (hE _)⟩
  · exact (differentiableOn_toHalf w₀).mono (ball_subset_ball hR.le)
  · exact (injOn_toHalf hw₀).mono (ball_subset_ball hR.le)
  · exact fun ζ hζ => toHalf_im_pos hw₀ ((mem_ball_zero_iff.1 hζ).trans hR)

end KnotContact

end
