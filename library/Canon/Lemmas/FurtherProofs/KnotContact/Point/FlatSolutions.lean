/-
Solutions of the linearised equation of a disc in the plane over a line of the Reeb flow.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Fields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Point.EnergyZero
import Canon.Lemmas.FurtherProofs.KnotContact.Point.FewZeros
import Canon.Lemmas.FurtherProofs.KnotContact.Point.FlatUnique
import Canon.Lemmas.FurtherProofs.KnotContact.Point.LineVelocity
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Solutions along flat discs

A disc of the link that is tangent to the planes over the lines of the Reeb flow lies in one of
them.  A solution of its linearised equation does not move the line: the velocity of the line has no
energy, since each edge of the disc stays over one point of the link and the velocity decays at the
ends.  In the plane it is a holomorphic function that is real on the edges, with at most simple
poles at the punctures.  So it is determined by its values at one point more than there are
punctures.

## Main results

* `KnotContact.LinkDisc.lineVelocity_eq_zero_of_isSolution`: the line does not move.
* `KnotContact.LinkDisc.planeVelocity_eq_zero_of_isSolution`: the motion in the plane.
* `KnotContact.LinkDisc.eq_zero_of_isSolution`: solutions are determined by few values.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc K p J}

/-- The linearised equation for the velocity of a solution. -/
theorem FramedTarget.IsComplex.fderiv_eq_zero {T : FramedTarget} (hT : T.IsComplex) {k : ℕ}
    {x : Fin k → ℝ} {u : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (puncturedHalf x))
    (h0 : ∀ z ∈ puncturedHalf x, (u z).2 ≠ 0) {η : ℂ → Vec}
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf x)) {z : ℂ} (hz : 0 < z.im)
    (h : dbarOperator x (T.potential u) η z = 0) :
    fderiv ℝ (fun w => T.frame (u w) (η w)) z 1 +
      T.acs (u z) (fderiv ℝ (fun w => T.frame (u w) (η w)) z Complex.I) +
        fderiv ℝ T.acs (u z) (T.frame (u z) (η z)) (fderiv ℝ u z Complex.I) = 0 := by
  have hzx := LinkDisc.mem_puncturedHalf_of_pos x hz
  set V : ℂ → Phase := fun w => T.frame (u w) (η w)
  have hVs : ContDiffOn ℝ ∞ V (puncturedHalf x) := (hT.contDiffOn_frame.comp hu h0).clm_apply hη
  have h1 : T.field x u V =ᶠ[𝓝 z] η := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
    have hw' := LinkDisc.mem_puncturedHalf_of_pos x hw
    exact (if_pos hw').trans ((hT.isInvertible (h0 w hw')).inverse_apply_self _)
  have hn : puncturedHalf x ∈ 𝓝 z := mem_of_superset ((isOpen_lt continuous_const
    Complex.continuous_im).mem_nhds hz) fun _ => LinkDisc.mem_puncturedHalf_of_pos x
  rw [← dbarOperator_congr h1, hT.dbarOperator_field hzx
    ((hu.contDiffAt hn).differentiableAt (by simp)).differentiableWithinAt (h0 z hzx)
    ((hVs.contDiffAt hn).differentiableAt (by simp)).differentiableWithinAt,
    LinkDisc.fderivWithin_upperHalf _ hz, LinkDisc.fderivWithin_upperHalf _ hz] at h
  have h2 := congrArg (T.frame (u z)) h
  rwa [(hT.isInvertible (h0 z hzx)).self_apply_inverse, map_zero] at h2

/-- A velocity is the value of its components. -/
theorem FramedTarget.IsComplex.frame_apply_field {T : FramedTarget} (hT : T.IsComplex) {k : ℕ}
    {x : Fin k → ℝ} {u : ℂ → Phase} {z : ℂ} (hz : z ∈ puncturedHalf x) (h0 : (u z).2 ≠ 0)
    (V : ℂ → Phase) : T.frame (u z) (T.field x u V z) = V z := by
  rw [FramedTarget.field, if_pos hz, (hT.isInvertible h0).self_apply_inverse]

namespace LinkDisc

/-- The variations at the punctures are velocities that are cut off. -/
theorem exists_frame_endVariation {z : ℂ} (hz : z ∈ puncturedHalf D.puncture)
    (j : Fin (D.arity * 2)) : ∃ χ ∈ Icc (0 : ℝ) 1,
      complexFrame J (D.toFun z) ((linkTarget K p J).endVariation D.puncture D.toFun j z) =
        χ • (0, (D.toFun z).2) ∨
      complexFrame J (D.toFun z) ((linkTarget K p J).endVariation D.puncture D.toFun j z) =
        χ • fderivWithin ℝ D.toFun upperHalf z 1 := by
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hne := D.fibre_ne_zero z hz
  refine ⟨Real.smoothTransition (2 - ‖z - D.puncture j.divNat‖ /
    FramedTarget.cutoffRadius D.puncture),
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_⟩
  rw [FramedTarget.endVariation, map_smul]
  split_ifs
  · exact .inl (congrArg _ (hT.frame_apply_field hz hne _))
  · exact .inr (congrArg _ (hT.frame_apply_field hz hne _))

/-- The boundary condition in the global frame. -/
theorem exists_frame_eq (V : LinkField K p) {t : ℝ} (ht : ∀ i, t ≠ D.puncture i) {ζ : Vec}
    (hζ : ζ ∈ range ((linkTarget K p J).boundaryFrame D.toFun t)) :
    ∃ e, complexFrame J (D.toFun t) ζ = V.frame (D.toFun t) e := by
  have hm : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i hi => ht i (Complex.ofReal_injective hi)⟩
  obtain ⟨e₀, rfl⟩ := hζ
  obtain ⟨e, he⟩ := (V.range_linkFrame (D.boundary t ht)).subset ⟨e₀, rfl⟩
  refine ⟨e, Eq.trans ?_ he.symm⟩
  exact ((isComplex_linkTarget (K := K) (p := p) D.cylindrical).isInvertible
    (D.fibre_ne_zero t hm)).self_apply_inverse _

variable (h0 : ∀ z ∈ puncturedHalf D.puncture,
  fderivWithin ℝ D.toFun upperHalf z Complex.I ∈ reebPlane (D.toFun z))

include h0

/-- The velocities of the motions of a flat disc in its plane. -/
theorem frame_endVariation_mem {z : ℂ} (hz : z ∈ puncturedHalf D.puncture)
    (j : Fin (D.arity * 2)) : complexFrame J (D.toFun z)
      ((linkTarget K p J).endVariation D.puncture D.toFun j z) ∈ reebPlane D.top.start := by
  have h1 : reebPlane (D.toFun z) ≤ reebPlane D.top.start := fun v hv => by
    obtain ⟨a, b, rfl⟩ := mem_reebPlane.1 hv
    rw [(line_of_mem_reebPlane h0 hz).1, smul_smul, smul_smul]
    exact mem_reebPlane.2 ⟨_, _, rfl⟩
  obtain ⟨χ, -, h | h⟩ := exists_frame_endVariation hz j <;> rw [h] <;>
    refine h1 (Submodule.smul_mem _ _ ?_)
  · exact mem_reebPlane.2 ⟨0, 1, by simp⟩
  · rw [eq_neg_of_add_eq_zero_left (D.holomorphic z hz)]
    exact Submodule.neg_mem _
      (D.cylindrical.apply_mem_reebPlane (D.fibre_ne_zero z hz) (h0 z hz))

/-- The direction of the symplectisation is constant in the complex frame. -/
theorem complexFrame_radial {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    complexFrame J (D.toFun z) (D.top.radial J) = (0, (D.toFun z).2) := by
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hne := D.fibre_ne_zero z hz
  have h1 : D.top.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [D.top.norm_start])
  have h2 := D.cylindrical.inverse_complexFrame_radial h1 (hT.isInvertible h1)
  have h3 := D.cylindrical.inverse_complexFrame_radial hne (hT.isInvertible hne)
  have h4 : D.top.radial J = (complexFrame J (D.toFun z)).inverse (0, (D.toFun z).2) := by
    refine h2.trans (Eq.trans ?_ h3.symm)
    have h5 := (inv_smul_eq_iff₀ (norm_ne_zero_iff.2 hne)).2 (line_of_mem_reebPlane h0 hz).1
    funext i
    have h6 : ‖(D.toFun z).2‖⁻¹ * (D.toFun z).2 i = D.top.start.2 i := congrArg (· i) h5
    rw [h6, D.top.norm_start, inv_one, one_mul]
  rw [h4]
  exact (hT.isInvertible hne).self_apply_inverse _

/-- On an arc of the boundary a flat disc stays over one point. -/
theorem eventually_fst_eq {t : ℝ} (ht : ∀ i, t ≠ D.puncture i) :
    ∀ᶠ s : ℝ in 𝓝 t, (∀ i, s ≠ D.puncture i) ∧ (D.toFun s).1 = (D.toFun t).1 := by
  have hm {s : ℝ} (hs : ∀ i, s ≠ D.puncture i) : (s : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i hi => hs i (Complex.ofReal_injective hi)⟩
  have h1 : ∀ᶠ s in 𝓝 t, ∀ i, s ≠ D.puncture i :=
    eventually_all.2 fun i => eventually_ne_nhds (ht i)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  have h3 := position_eq_of_flat h0 (S := Metric.ball t ε)
    (by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo) h2 hs (Metric.mem_ball_self hε)
  have h4 := congrArg Prod.fst (reebFlow_position h0 (hm (h2 s hs)))
  rw [h3, reebFlow_position h0 (hm ht)] at h4
  exact ⟨h2 s hs, h4.symm⟩

/-- The tangent vectors of the cone over the link at a flat disc are orthogonal to the line. -/
theorem inner_frame_eq_zero (V : LinkField K p) {t : ℝ} (ht : ∀ i, t ≠ D.puncture i)
    (e : Fin 3 → ℝ) : ⟪D.top.start.2, (V.frame (D.toFun t) e).1⟫ = 0 := by
  have hm : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i hi => ht i (Complex.ofReal_injective hi)⟩
  have hne := D.fibre_ne_zero t hm
  have h1 := V.inner_direction hne
  rw [(line_of_mem_reebPlane h0 hm).1, real_inner_smul_right, real_inner_comm, mul_eq_zero,
    norm_eq_zero] at h1
  rw [V.frame_apply]
  exact (real_inner_smul_right _ _ _).trans (mul_eq_zero_of_right _ (h1.resolve_left hne))

/-- The velocities of a flat disc in the plane. -/
theorem planeVelocity_fderivWithin {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) (ζ : ℂ) :
    planeVelocity D.top.start (D.toFun z) (fderivWithin ℝ D.toFun upperHalf z ζ) =
      ζ * planeVelocity D.top.start (D.toFun z) (fderivWithin ℝ D.toFun upperHalf z 1) := by
  have hne := D.fibre_ne_zero z hz
  have h1 : fderivWithin ℝ D.toFun upperHalf z Complex.I =
      J (D.toFun z) (fderivWithin ℝ D.toFun upperHalf z 1) := by
    rw [eq_neg_of_add_eq_zero_left (D.holomorphic z hz), map_neg, D.cylindrical.apply_apply _ hne,
      neg_neg]
  have h2 : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by simp [Complex.re_add_im]
  conv_lhs => rw [h2, map_add, map_smul, map_smul, h1, map_add, map_smul, map_smul,
    D.cylindrical.planeVelocity_map hne (line_of_mem_reebPlane h0 hz).1]
  conv_rhs => rw [h2]
  simp only [Complex.real_smul]
  ring

/-- The velocity of a flat disc in its plane is bounded by the inverse of the distance from an
end. -/
theorem exists_planeVelocity_le {a σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {c : LinkChord K p} {b : Bool}
    (h : IsAsymptoticToCylinder D.toFun a σ (c.cylinder b)) :
    ∃ C N : ℝ, ∀ w ∈ endStrip, N ≤ σ * w.re →
      ‖planeVelocity D.top.start (D.toFun (a + Complex.exp w))
        (fderivWithin ℝ D.toFun upperHalf (a + Complex.exp w) 1)‖ * ‖Complex.exp w‖ ≤ C := by
  obtain ⟨R, hR, hu⟩ := D.isDisc.exists_contDiffOn_exp a (σ := σ)
    (by rcases hσ with rfl | rfl <;> norm_num)
  set x₀ := D.top.start
  have hU := c.isCylinderMap b
  have h1 := isExpDecaying_comp_fderivWithin (E := Unit) (e := fun _ => 0)
    (G := fun q => planeVelocity x₀ q.1 (q.2.1 1))
    ((contDiffOn_planeVelocity.comp contDiffOn_fst fun _ hq => hq).clm_apply
      (contDiffOn_snd.fst.clm_apply contDiffOn_const))
    (fun r y A _ hr _ => planeVelocity_scaleFibre hr y (A 1)) hU hσ hu h (isExpDecaying_zero σ)
    contDiffOn_const
  obtain ⟨N, hN⟩ := h1.exists_norm_lt one_pos
  have h2 : Continuous fun θ : ℝ => planeVelocity x₀ (c.cylinder b (θ * Complex.I))
      (fderiv ℝ (c.cylinder b) (θ * Complex.I) 1) := by
    have h3 : Continuous fun θ : ℝ => (θ * Complex.I : ℂ) := by fun_prop
    exact (contDiffOn_planeVelocity.continuousOn.comp_continuous (hU.1.continuous.comp h3)
      fun θ => hU.2.1 _).clm_apply (((hU.1.continuous_fderiv (by simp)).comp h3).clm_apply
        continuous_const)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) h2.continuousOn
  refine ⟨C + 1, max N R, fun w hw hr => ?_⟩
  have hz := hR w hw ((le_max_right _ _).trans hr)
  have h3 : fderivWithin ℝ (fun w => D.toFun (a + Complex.exp w)) endStrip w 1 =
      fderivWithin ℝ D.toFun upperHalf (a + Complex.exp w) (Complex.exp w) := by
    have h4 := ((D.contDiffOn _ hz).mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin hz)).differentiableWithinAt (by simp)
    have h5 := h4.hasFDerivWithinAt.comp w (((Complex.hasDerivAt_exp w).const_add
      (a : ℂ)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt fun v hv => by
        simpa [upperHalf] using exp_im_nonneg hv
    rw [show fderivWithin ℝ (fun w => D.toFun (a + Complex.exp w)) endStrip w = _ from
      h5.fderivWithin (uniqueDiffOn_endStrip w hw)]
    simp
  have h4 := hN w hw ((le_max_left _ _).trans hr)
  rw [h3, planeVelocity_fderivWithin h0 hz] at h4
  rw [mul_comm, ← norm_mul]
  refine (norm_le_norm_add_norm_sub' _ (planeVelocity x₀ (c.cylinder b (w.im * Complex.I))
    (fderiv ℝ (c.cylinder b) (w.im * Complex.I) 1))).trans ?_
  exact add_le_add (hC w.im hw) h4.le

/-- The linearised equation of a flat disc splits. -/
private theorem splits_of_dbarOperator {η : ℂ → Vec}
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf D.puncture))
    (hη0 : dbarOperator D.puncture ((linkTarget K p J).potential D.toFun) η = 0) {z : ℂ}
    (hz : 0 < z.im) :
    (fderiv ℝ (fun w => lineVelocity D.top.start (D.toFun w)
      (complexFrame J (D.toFun w) (η w))) z ≠ 0 →
      0 < liouvillePairing (fderiv ℝ (fun w => lineVelocity D.top.start (D.toFun w)
        (complexFrame J (D.toFun w) (η w))) z 1) (fderiv ℝ (fun w => lineVelocity D.top.start
          (D.toFun w) (complexFrame J (D.toFun w) (η w))) z Complex.I)) ∧
    DifferentiableAt ℂ (fun w => planeVelocity D.top.start (D.toFun w)
      (complexFrame J (D.toFun w) (η w))) z := by
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hne := D.fibre_ne_zero
  have hzx := mem_puncturedHalf_of_pos D.puncture hz
  have hn : {z : ℂ | 0 < z.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have hn' : puncturedHalf D.puncture ∈ 𝓝 z := mem_of_superset hn fun _ =>
    mem_puncturedHalf_of_pos D.puncture
  have hE := hT.fderiv_eq_zero D.contDiffOn hne hη hz (congrFun hη0 z)
  have h1 := (D.contDiffOn.contDiffAt hn').differentiableAt (by simp)
  have h2 : ∀ᶠ w in 𝓝 z, (D.toFun w).2 = ‖(D.toFun w).2‖ • D.top.start.2 :=
    mem_of_superset hn fun w hw =>
      (line_of_mem_reebPlane h0 (mem_puncturedHalf_of_pos D.puncture hw)).1
  have h3 := D.holomorphic z hzx
  have h4 := h0 z hzx
  rw [fderivWithin_upperHalf _ hz] at h3 h4
  have h5 := ((((hT.contDiffOn_frame.comp D.contDiffOn hne).clm_apply hη).contDiffAt
    hn').differentiableAt (by simp))
  exact ⟨D.cylindrical.liouvillePairing_lineVelocity_pos D.top.norm_start h1 (hne z hzx) h2 h3 h4
    h5 hE, D.cylindrical.differentiableAt_planeVelocity D.top.norm_start h1 (hne z hzx) h2 h3 h4 h5
      hE⟩

/-- **The line beneath a flat disc does not move.** -/
theorem lineVelocity_eq_zero_of_isSolution (hp : ∀ s, K 0 s ≠ p) {η : ℂ → Vec}
    (hη : (linkTarget K p J).IsSolution D.puncture D.toFun (D.top.radial J) η) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture) :
    lineVelocity D.top.start (D.toFun z) (complexFrame J (D.toFun z) (η z)) = 0 := by
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hηs := hη.contDiffOn fun j => D.isDisc.contDiffOn_endVariation hT j
  have hne := D.fibre_ne_zero
  obtain ⟨hη0, c, hc⟩ := hη
  set ξ := η - ∑ j, c j • (linkTarget K p J).endVariation D.puncture D.toFun j with hξ
  set x₀ := D.top.start
  have hx₀ : ‖x₀.2‖ = 1 := D.top.norm_start
  have hx₀' : x₀.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hx₀])
  set G : Phase → Vec →L[ℝ] Phase := fun y => (lineVelocity x₀ y).comp (complexFrame J y)
  have hG : ContDiffOn ℝ ∞ G {y | y.2 ≠ 0} :=
    contDiffOn_lineVelocity.clm_comp hT.contDiffOn_frame
  have hGξ (z : ℂ) (hz : z ∈ puncturedHalf D.puncture) : G (D.toFun z) (ξ z) =
      G (D.toFun z) (η z) := by
    simp only [hξ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_sub, map_sum, map_smul]
    refine sub_eq_self.2 (Finset.sum_eq_zero fun j _ => ?_)
    exact smul_eq_zero_of_right _ (lineVelocity_eq_zero hx₀' (frame_endVariation_mem h0 hz j) _)
  obtain ⟨B, hB⟩ : ∃ B : Phase →L[ℝ] Phase →L[ℝ] ℝ, ∀ v w, B v w = liouvillePairing v w :=
    ⟨IsBilinearMap.toContinuousBilinearMap (f := liouvillePairing)
      ⟨fun _ _ _ => by simp [liouvillePairing, inner_add_left, inner_add_right]; ring,
        fun _ _ _ => by simp [liouvillePairing, inner_smul_left, inner_smul_right, mul_sub],
        fun _ _ _ => by simp [liouvillePairing, inner_add_left, inner_add_right]; ring,
        fun _ _ _ => by simp [liouvillePairing, inner_smul_left, inner_smul_right, mul_sub]⟩,
      fun _ _ => rfl⟩
  -- the ends
  have hend {a σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {c : LinkChord K p} {b : Bool}
      (h : IsAsymptoticToCylinder D.toFun a σ (c.cylinder b)) {e : ℂ → Vec} {R : ℝ}
      (he : IsExpDecaying σ e) (hes : ContDiffOn ℝ ∞ e {w ∈ endStrip | R ≤ σ * w.re}) :
      IsExpDecaying σ fun w => G (D.toFun (a + Complex.exp w)) (e w) := by
    obtain ⟨R', -, hu⟩ := D.isDisc.exists_contDiffOn_exp a (σ := σ)
      (by rcases hσ with rfl | rfl <;> norm_num)
    have hi := isInvariant_linkTarget (K := K) (p := p) D.cylindrical
    have h1 := isExpDecaying_comp_fderivWithin (G := fun q => G q.1 q.2.2) (R := max R R')
      ((hG.comp contDiffOn_fst fun _ hq => hq).clm_apply contDiffOn_snd.snd)
      (fun r y _ ζ hr hy => ?_) (c.isCylinderMap b) hσ
      (hu.mono fun w hw => ⟨hw.1, (le_max_right _ _).trans hw.2⟩) h he
      (hes.mono fun w hw => ⟨hw.1, (le_max_left _ _).trans hw.2⟩)
    · simpa only [map_zero, sub_zero] using h1
    · exact (congrArg _ ((hi r y hr hy).2 ζ)).trans (lineVelocity_scaleFibre hr _ _)
  have hXs : ContDiffOn ℝ ∞ (fun w => G (D.toFun w) (η w)) (puncturedHalf D.puncture) :=
    (hG.comp D.contDiffOn hne).clm_apply hηs
  refine eq_zero_of_density_pos D.puncture_strictMono.injective (B := B)
    (X := fun w => G (D.toFun w) (η w)) (fun v w => ?_) hXs (fun t ht => ?_) (fun z hz h => ?_)
    (fun i => ?_) ?_ z hz
  · simp [hB, liouvillePairing]
  · have hm (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) : (s : ℂ) ∈ puncturedHalf D.puncture :=
      ⟨by simp, fun i hi => hs i (Complex.ofReal_injective hi)⟩
    have hX : HasDerivAt (fun s : ℝ => B (G (D.toFun t) (η t)) (G (D.toFun s) (η s)))
        (B (G (D.toFun t) (η t)) (fderivWithin ℝ (fun w => G (D.toFun w) (η w)) upperHalf t 1))
        t := by
      have h1 := ((hXs t (hm t ht)).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin
        (hm t ht))).differentiableWithinAt (by simp)
      have h2 := h1.hasFDerivWithinAt.comp_hasDerivWithinAt t
        (Complex.ofRealCLM.hasDerivAt.hasDerivWithinAt (s := univ)) fun s _ => by simp [upperHalf]
      exact (B _).hasFDerivAt.comp_hasDerivAt t (h2.hasDerivAt univ_mem)
    refine hX.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    let V₀ := (nonempty_linkField hp).some
    have hin := inner_frame_eq_zero h0 V₀ ht
    have hfr (s : ℝ) (hs : ∀ i, s ≠ D.puncture i) (h1 : (D.toFun s).1 = (D.toFun t).1) :
        ∃ e, G (D.toFun s) (η s) = lineVelocity x₀ (D.toFun t) (V₀.frame (D.toFun t) e) := by
      obtain ⟨e, h2⟩ := exists_frame_eq V₀ hs (hc.2.2.1 s hs)
      have h3 : D.toFun s =
          scaleFibre (‖(D.toFun s).2‖ * ‖(D.toFun t).2‖⁻¹) (D.toFun t) := by
        refine Prod.ext h1 ?_
        change (D.toFun s).2 = (‖(D.toFun s).2‖ * ‖(D.toFun t).2‖⁻¹) • (D.toFun t).2
        rw [mul_smul, (inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (hne t (hm t ht)))).2
          (line_of_mem_reebPlane h0 (hm t ht)).1]
        exact (line_of_mem_reebPlane h0 (hm s hs)).1
      have h4 : 0 < ‖(D.toFun s).2‖ * ‖(D.toFun t).2‖⁻¹ :=
        mul_pos (norm_pos_iff.2 (hne s (hm s hs))) (inv_pos.2 (norm_pos_iff.2 (hne t (hm t ht))))
      refine ⟨e, ?_⟩
      rw [← hGξ s (hm s hs)]
      change lineVelocity x₀ (D.toFun s) (complexFrame J (D.toFun s) (ξ s)) = _
      rw [h2, h3, V₀.frame_scaleFibre h4, lineVelocity_scaleFibre h4]
    filter_upwards [eventually_fst_eq h0 ht] with s hs
    obtain ⟨e, he⟩ := hfr t ht rfl
    obtain ⟨e', he'⟩ := hfr s hs.1 hs.2
    rw [he, he', hB, liouvillePairing_lineVelocity hx₀ (hin e) (hin e'), V₀.liouvillePairing_frame,
      mul_zero]
  · rw [hB]
    exact (splits_of_dbarOperator h0 hηs hη0 hz).1 h
  · obtain ⟨R, hR⟩ := exists_contDiffOn_end hc.2.1 i
    obtain ⟨R', hR', -⟩ := D.isDisc.exists_contDiffOn_exp (D.puncture i) (σ := -1) (by norm_num)
    exact (hend (.inr rfl) (D.asymptotic i) (hc.2.2.2.1 i) hR).congr (R := R') fun w hw hr =>
      (hGξ _ (hR' w hw hr.le)).symm
  · obtain ⟨a, ha⟩ : ∃ a : ℝ, IsExpDecaying 1 fun w => ξ (Complex.exp w) - a • D.top.radial J :=
      hc.2.2.2.2
    obtain ⟨R, hR⟩ := exists_contDiffOn_top hc.2.1
    obtain ⟨R', hR', -⟩ := D.isDisc.exists_contDiffOn_exp 0 (σ := 1) one_ne_zero
    have h1 := hend (.inl rfl) D.asymptotic_top ha (hR.sub contDiffOn_const)
    simp only [Complex.ofReal_zero, zero_add] at h1 hR'
    refine h1.congr (R := R') fun w hw hr => ?_
    have h2 : G (D.toFun (Complex.exp w)) (D.top.radial J) = 0 := by
      change lineVelocity x₀ _ (complexFrame J _ _) = 0
      rw [complexFrame_radial h0 (hR' w hw hr.le), (line_of_mem_reebPlane h0 (hR' w hw hr.le)).1]
      exact lineVelocity_eq_zero hx₀' (mem_reebPlane.2
        ⟨0, ‖(D.toFun (Complex.exp w)).2‖, by rw [zero_smul]⟩) _
    rw [← hGξ _ (hR' w hw hr.le), map_sub, map_smul, h2, smul_zero, sub_zero]

/-- On the boundary a flat disc does not move in space. -/
theorem fderivWithin_one_fst {t : ℝ} (ht : ∀ i, t ≠ D.puncture i) :
    (fderivWithin ℝ D.toFun upperHalf t 1).1 = 0 := by
  have hm : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i hi => ht i (Complex.ofReal_injective hi)⟩
  have h1 := ((D.contDiffOn t hm).mono_of_mem_nhdsWithin (puncturedHalf_mem_nhdsWithin
    hm)).differentiableWithinAt (by simp)
  have h2 := (h1.hasFDerivWithinAt.comp_hasDerivWithinAt t
    (Complex.ofRealCLM.hasDerivAt.hasDerivWithinAt (s := univ)) fun s _ => by
      simp [upperHalf]).hasDerivAt univ_mem
  have h3 : HasDerivAt (fun s : ℝ => (D.toFun s).1) (fderivWithin ℝ D.toFun upperHalf t 1).1 t :=
    h2.fst
  exact h3.unique ((hasDerivAt_const t (D.toFun t).1).congr_of_eventuallyEq
    ((eventually_fst_eq h0 ht).mono fun s hs => hs.2))

/-- **The velocity in the plane of a solution** is zero if it vanishes at sufficiently many points
of the boundary. -/
theorem planeVelocity_eq_zero_of_isSolution (hp : ∀ s, K 0 s ≠ p) {η : ℂ → Vec}
    (hη : (linkTarget K p J).IsSolution D.puncture D.toFun (D.top.radial J) η)
    {t : Fin (D.arity + 1) → ℝ} (ht : Function.Injective t) (htx : ∀ j i, t j ≠ D.puncture i)
    (h : ∀ j, (planeVelocity D.top.start D.top.start
      (complexFrame J D.top.start (η (t j)))).re = 0) :
    ∀ z ∈ puncturedHalf D.puncture,
      planeVelocity D.top.start (D.toFun z) (complexFrame J (D.toFun z) (η z)) = 0 := by
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hηs := hη.contDiffOn fun j => D.isDisc.contDiffOn_endVariation hT j
  have hne := D.fibre_ne_zero
  obtain ⟨hη0, c, hc⟩ := hη
  set ξ := η - ∑ j, c j • (linkTarget K p J).endVariation D.puncture D.toFun j with hξ
  set x₀ := D.top.start
  have hx₀ : ‖x₀.2‖ = 1 := D.top.norm_start
  set H : ℂ → ℂ := fun z => planeVelocity x₀ (D.toFun z) (complexFrame J (D.toFun z) (η z))
  have hH (z : ℂ) : H z = planeVelocity x₀ (D.toFun z) (complexFrame J (D.toFun z) (ξ z)) +
      ∑ j, c j • planeVelocity x₀ (D.toFun z) (complexFrame J (D.toFun z)
        ((linkTarget K p J).endVariation D.puncture D.toFun j z)) := by
    simp only [H, hξ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_sub, map_sum, map_smul,
      sub_add_cancel]
  have hp1 (z : ℂ) (hz : z ∈ puncturedHalf D.puncture) :
      planeVelocity x₀ (D.toFun z) (0, (D.toFun z).2) = 1 := by
    have h1 : ⟪x₀.2, (D.toFun z).2⟫ = ‖(D.toFun z).2‖ := by
      conv_lhs => rw [(line_of_mem_reebPlane h0 hz).1, real_inner_smul_right,
        real_inner_self_eq_norm_sq, D.top.norm_start, one_pow, mul_one]
    simp [planeVelocity_apply, h1, hne z hz]
  set L : Vec →L[ℝ] ℂ := (planeVelocity x₀ x₀).comp (complexFrame J x₀)
  have hL (z : ℂ) (hz : z ∈ puncturedHalf D.puncture) (ζ : Vec) :
      planeVelocity x₀ (D.toFun z) (complexFrame J (D.toFun z) ζ) = L ζ := by
    have h1 : x₀.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [hx₀])
    exact (D.cylindrical.planeVelocity_complexFrame (hne z hz) (line_of_mem_reebPlane h0 hz).1
      ζ).trans (D.cylindrical.planeVelocity_complexFrame h1 (by rw [hx₀, one_smul]) ζ).symm
  have hb {a σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {c' : LinkChord K p} {b : Bool}
      (h : IsAsymptoticToCylinder D.toFun a σ (c'.cylinder b)) {C₁ N₁ : ℝ}
      (h1 : ∀ w ∈ endStrip, N₁ ≤ σ * w.re → ‖ξ (a + Complex.exp w)‖ ≤ C₁) :
      ∃ C N : ℝ, 0 ≤ C ∧ ∀ w ∈ endStrip, N ≤ σ * w.re →
        ‖H (a + Complex.exp w)‖ * ‖Complex.exp w‖ ≤ C * (1 + ‖Complex.exp w‖) := by
    obtain ⟨C₂, N₂, h2⟩ := exists_planeVelocity_le h0 hσ h
    obtain ⟨R, hR, -⟩ := D.isDisc.exists_contDiffOn_exp a (σ := σ)
      (by rcases hσ with rfl | rfl <;> norm_num)
    have hS : 0 ≤ ∑ j, |c j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨‖L‖ * |C₁| + (∑ j, |c j|) * (1 + |C₂|), max (max N₁ N₂) R, by positivity,
      fun w hw hr => ?_⟩
    simp only [max_le_iff] at hr
    have hz := hR w hw hr.2
    set z := (a : ℂ) + Complex.exp w
    set d := ‖planeVelocity x₀ (D.toFun z) (fderivWithin ℝ D.toFun upperHalf z 1)‖
    have h3 : ‖H z‖ ≤ ‖L‖ * |C₁| + (∑ j, |c j|) * (1 + d) := by
      have h3 := (h1 w hw hr.1.1).trans (le_abs_self C₁)
      rw [hH, hL z hz, Finset.sum_mul]
      refine norm_add_le_of_le ((L.le_opNorm _).trans (by gcongr))
        (norm_sum_le_of_le _ fun j _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h4 : 0 ≤ d := norm_nonneg _
      obtain ⟨χ, hχ, h5 | h5⟩ := exists_frame_endVariation hz j <;>
        rw [h5, map_smul, norm_smul, Real.norm_of_nonneg hχ.1]
      · rw [hp1 z hz, norm_one, mul_one]
        linarith [hχ.2]
      · exact (mul_le_of_le_one_left h4 hχ.2).trans (by linarith)
    have h4 := (h2 w hw hr.1.2).trans (le_abs_self C₂)
    have h5 := norm_nonneg (Complex.exp w)
    refine (mul_le_mul_of_nonneg_right h3 h5).trans ?_
    have h6 := mul_le_mul_of_nonneg_left h4 hS
    have h7 : 0 ≤ ‖L‖ * |C₁| := by positivity
    have h8 : 0 ≤ (∑ j, |c j|) * |C₂| * ‖Complex.exp w‖ := by positivity
    change _ * (d * ‖Complex.exp w‖) ≤ _ at h6
    nlinarith
  have hm {t : ℝ} (ht : ∀ i, t ≠ D.puncture i) : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i hi => ht i (Complex.ofReal_injective hi)⟩
  have hr (t : ℝ) (ht : ∀ i, t ≠ D.puncture i) : (H t).im = 0 := by
    have him (v : Phase) : (planeVelocity x₀ (D.toFun t) v).im = ⟪x₀.2, v.1⟫ := by
      simp [planeVelocity_apply]
    let V := (nonempty_linkField hp).some
    obtain ⟨e, he⟩ := exists_frame_eq V ht (hc.2.2.1 t ht)
    rw [hH, Complex.add_im, him, he, inner_frame_eq_zero h0 V ht, zero_add, Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Complex.smul_im, him]
    obtain ⟨χ, -, h | h⟩ := exists_frame_endVariation (hm ht) j
    · simp [h]
    · simp [h, fderivWithin_one_fst h0 ht]
  refine eq_zero_of_simple_poles D.puncture_strictMono.injective (H := H) ?_ (fun z hz => ?_) hr
    (fun i => ?_) ?_ ht htx fun j => Complex.ext ?_ (hr _ (htx j))
  · exact ((contDiffOn_planeVelocity.comp D.contDiffOn hne).clm_apply
      ((hT.contDiffOn_frame.comp D.contDiffOn hne).clm_apply hηs)).continuousOn
  · exact (splits_of_dbarOperator h0 hηs hη0 hz).2
  · obtain ⟨N, hN⟩ := (hc.2.2.2.1 i).exists_norm_lt one_pos
    obtain ⟨C, N', hC, hN'⟩ := hb (.inr rfl) (D.asymptotic i) fun w hw hr => (hN w hw hr).le
    refine ⟨C * 2, min (Real.exp (-N')) 1, lt_min (Real.exp_pos _) one_pos, fun z hz hr => ?_⟩
    rw [lt_min_iff] at hr
    have h1 : z - D.puncture i ≠ 0 := sub_ne_zero.2 (hz.2 i)
    have h2 := hN' (Complex.log (z - D.puncture i)) (log_mem_endStrip (by simpa using hz.1)) (by
      have := Real.log_le_log (norm_pos_iff.2 h1) hr.1.le
      rw [Real.log_exp] at this
      rw [Complex.log_re]
      linarith)
    rw [Complex.exp_log h1, add_sub_cancel] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
  · obtain ⟨a, ha⟩ : ∃ a : ℝ, IsExpDecaying 1 fun w => ξ (Complex.exp w) - a • D.top.radial J :=
      hc.2.2.2.2
    obtain ⟨N, hN⟩ := ha.exists_norm_lt one_pos
    obtain ⟨C, N', hC, hN'⟩ := hb (a := 0) (.inl rfl) D.asymptotic_top
      (C₁ := 1 + ‖a • D.top.radial J‖) fun w hw hr => by
        rw [Complex.ofReal_zero, zero_add]
        exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (hN w hw hr).le _)
    refine ⟨C * 2, max (Real.exp N') 1, fun z hz hr => ?_⟩
    rw [max_le_iff] at hr
    have h0 : 0 < ‖z‖ := one_pos.trans_le hr.2
    have h1 : z ≠ 0 := norm_pos_iff.1 h0
    have h2 := hN' (Complex.log z) (log_mem_endStrip hz.1) (by
      have := Real.log_le_log (Real.exp_pos _) hr.1
      rw [Real.log_exp] at this
      rwa [Complex.log_re, one_mul])
    rw [Complex.exp_log h1, Complex.ofReal_zero, zero_add] at h2
    refine le_of_mul_le_mul_right (h2.trans ?_) h0
    nlinarith
  · exact (congrArg Complex.re (hL _ (hm (htx j)) _)).trans (h j)

/-- **Solutions of the linearised equation of a flat disc** are determined by their values at
`arity + 1` points of the boundary. -/
theorem eq_zero_of_isSolution (hp : ∀ s, K 0 s ≠ p) {η : ℂ → Vec}
    (hη : (linkTarget K p J).IsSolution D.puncture D.toFun (D.top.radial J) η)
    {t : Fin (D.arity + 1) → ℝ} (ht : Function.Injective t) (htx : ∀ j i, t j ≠ D.puncture i)
    (h : ∀ j, (planeVelocity D.top.start D.top.start
      (complexFrame J D.top.start (η (t j)))).re = 0) {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
    η z = 0 :=
  ((isComplex_linkTarget (K := K) (p := p) D.cylindrical).bijective _
    (D.fibre_ne_zero z hz)).injective ((eq_zero_of_lineVelocity (D.fibre_ne_zero z hz)
      (lineVelocity_eq_zero_of_isSolution h0 hp hη hz)
      (planeVelocity_eq_zero_of_isSolution h0 hp hη ht htx h z hz)).trans (map_zero _).symm)

end LinkDisc

end KnotContact

end
