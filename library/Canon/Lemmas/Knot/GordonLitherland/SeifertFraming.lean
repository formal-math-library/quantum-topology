/-
The framing of a link by an oriented surface has total linking number zero with the link.
-/
import Canon.Knot.SphereSeifertMatrix
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.Knot.SolidAngleSmooth
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.SurfaceTangentCone
import Canon.Lemmas.Knot.GordonLitherland.BoundarySum

/-!
# The framing by a Seifert surface

The solid angle of a closed curve `c` is, locally off `c`, a smooth real function, so its
differential is a closed one-form on the complement of `c` whose integral along a second curve is
the linking integral.  With Stokes' formula this shows that the components of the oriented edge
of a surface missed by `c` have linking integrals with `c` that add up to zero, in particular for
`c` a push-off of a component along the normal of the surface.

## Main results

* `Knot.exists_circulationField`: the differential of the solid angle.
* `Knot.sum_linkingIntegral_eq_zero_of_forall_notMem`: curves off an oriented surface.
* `Knot.IsSphereSeifertMatrix.IsOrientedSurface.eventually_sum_linkingIntegral_pushOff`: the
  framing of the surface.
* `Knot.exists_isOrientedSurface`: every link has an oriented surface.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter MeasureTheory

noncomputable section

namespace Knot

/-- The differential of the solid angle of a closed curve: a smooth one-form off the curve that
is locally the differential of every lift, with the linking integrals as periods. -/
theorem exists_circulationField {C : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ ∞ C)
    (hp : Function.Periodic C (2 * Real.pi)) :
    ∃ B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ContDiffOn ℝ ∞ B (range C)ᶜ ∧
      (∀ x ∈ (range C)ᶜ, ∃ (U : Set (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → ℝ),
          IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
        ∀ y ∈ U, B y = fderiv ℝ g y) ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ γ → (∀ u t, C u ≠ γ t) →
        ∫ t in (0 : ℝ)..2 * Real.pi, B (γ t) (deriv γ t) = linkingIntegral C γ := by
  classical
  have hopen : IsOpen (range C)ᶜ := by
    exact (hp.compact_of_continuous Real.two_pi_pos.ne' hC.continuous).isClosed.isOpen_compl
  have hlift := hasSmoothLiftsOn_solidAngleAt hC hp
  choose! U hU hxU g hg hgψ using hlift
  set B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun x => fderiv ℝ (g x) x
      with hB
  have hloc : ∀ x ∈ (range C)ᶜ, ∀ y ∈ U x ∩ (range C)ᶜ, B y = fderiv ℝ (g x) y :=
    fun x hx y hy => AddCircle.fderiv_eq_of_lifts (hU y hy.2) (hxU y hy.2) (hg y hy.2)
      (hgψ y hy.2) (hU x hx) hy.1 (hg x hx) (hgψ x hx)
  refine ⟨B, fun x hx => ?_, fun x hx => ⟨U x ∩ (range C)ᶜ, g x, (hU x hx).inter hopen,
    ⟨hxU x hx, hx⟩, (hg x hx).mono inter_subset_left, hloc x hx⟩, fun γ hγ hne => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (g x)) x :=
      ((hg x hx).fderiv_of_isOpen (hU x hx) (by simp)).contDiffAt ((hU x hx).mem_nhds (hxU x hx))
    refine (h1.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [((hU x hx).inter hopen).mem_nhds ⟨hxU x hx, hx⟩] with y hy using hloc x hx y hy
  · have hγC : ∀ t, γ t ∈ (range C)ᶜ := fun t ⟨u, hu⟩ => hne u t hu
    have hBc : Continuous fun t => B (γ t) (deriv γ t) := by
      refine Continuous.clm_apply ?_ (contDiff_infty_iff_deriv.1 hγ).2.continuous
      refine continuous_iff_continuousAt.2 fun t => ?_
      have h1 : ContinuousAt (fderiv ℝ (g (γ t))) (γ t) :=
        (((hg _ (hγC t)).fderiv_of_isOpen (hU _ (hγC t)) (by simp : (0 : WithTop ℕ∞) + 1 ≤ ∞)
          ).continuousOn).continuousAt ((hU _ (hγC t)).mem_nhds (hxU _ (hγC t)))
      refine (ContinuousAt.comp (g := B) (h1.congr_of_eventuallyEq ?_) hγ.continuous.continuousAt)
      filter_upwards [((hU _ (hγC t)).inter hopen).mem_nhds ⟨hxU _ (hγC t), hγC t⟩] with y hy
        using hloc _ (hγC t) y hy
    set Φ := fun v => ∫ t in (0 : ℝ)..v, B (γ t) (deriv γ t) with hΦ
    have hΦd : ∀ v, HasDerivAt Φ (B (γ v) (deriv γ v)) v := fun v =>
      (hBc.integral_hasStrictDerivAt 0 v).hasDerivAt
    obtain ⟨G, hG, hGψ, hGint⟩ := exists_lift_solidAngleAt (hC.of_le ENat.LEInfty.out) hp
      (hγ.of_le ENat.LEInfty.out) hne
    have hconst : IsLocallyConstant
        fun v => (Φ v : AddCircle (4 * Real.pi)) - (G v : AddCircle (4 * Real.pi)) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
        (hγ.continuous.continuousAt.preimage_mem_nhds
          (((hU _ (hγC v)).inter hopen).mem_nhds ⟨hxU _ (hγC v), hγC v⟩))
      have hd : ∀ w ∈ Metric.ball v δ, HasDerivAt (fun w => Φ w - g (γ v) (γ w)) 0 w :=
        fun w hw => by
        have hgd : HasFDerivAt (g (γ v)) (B (γ w)) (γ w) := by
          rw [hloc _ (hγC v) _ (hball hw)]
          exact (((hg _ (hγC v)).differentiableOn (by simp)).differentiableAt
            ((hU _ (hγC v)).mem_nhds (hball hw).1)).hasFDerivAt
        have h1 : HasDerivAt (fun w => g (γ v) (γ w)) (B (γ w) (deriv γ w)) w :=
          hgd.comp_hasDerivAt w ((hγ.differentiable (by simp) w).hasDerivAt)
        exact sub_self (B (γ w) (deriv γ w)) ▸ (hΦd w).fun_sub h1
      have hc : ∀ w ∈ Metric.ball v δ, Φ w - g (γ v) (γ w) = Φ v - g (γ v) (γ v) :=
        fun w hw => (convex_ball v δ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
          (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
          (fun z hz => by
            rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, (hd z hz).hasFDerivAt.fderiv]
            ext
            simp)
          hw (Metric.mem_ball_self hδ)
      filter_upwards [Metric.ball_mem_nhds v hδ] with w hw
      have h1 := congrArg (fun r : ℝ => (r : AddCircle (4 * Real.pi))) (hc w hw)
      simp only [AddCircle.coe_sub, hgψ _ (hγC v) _ (hball hw).1,
        hgψ _ (hγC v) _ (hxU _ (hγC v))] at h1
      rw [hGψ, hGψ]
      calc _ = ((Φ w : AddCircle (4 * Real.pi)) - solidAngleAt C (γ w)) +
            solidAngleAt C (γ 0) := by abel
        _ = _ := by rw [h1]; abel
    have h := AddCircle.sub_eq_sub_of_coe_sub_eq isPreconnected_univ
      (fun x _ => (hΦd x).continuousAt.continuousWithinAt) hG.continuousOn
      (c := (Φ 0 : AddCircle (4 * Real.pi)) - (G 0 : AddCircle (4 * Real.pi)))
      (fun x _ => hconst.apply_eq_of_preconnectedSpace x 0) (mem_univ (2 * Real.pi))
      (mem_univ (0 : ℝ))
    have h0 : Φ 0 = 0 := intervalIntegral.integral_same
    show Φ (2 * Real.pi) = _
    linarith

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A determinant of three vectors as an inner product with a cross product. -/
theorem det_eq_inner_cross (w a T : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of ![w.ofLp, a.ofLp, T.ofLp]).det = ⟪a, cross T w⟫_ℝ := by
  rw [inner_eq_three, Matrix.det_fin_three]
  simp [cross]
  ring

/-- The positive normal of an oriented surface is orthogonal to its tangent cones. -/
theorem inner_normal_eq_zero_of_orientedSurface (hint : ∀ p ∈ S \ L.carrier, IsSurfaceAt S p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt S L.carrier p)
    (hperp : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)), (∀ s, 0 ≤ s → γ s
        ∈ S) →
      HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈
        tangentConeAt ℝ S p) : ⟪ν p, w⟫_ℝ = 0 := by
  refine inner_eq_zero_of_mem_tangentConeAt (C := L.carrier) hp ?_
    (fun γ w hγ h0 hd => h0 ▸ hperp γ w hγ hd) hw
  by_cases hC : p ∈ L.carrier
  · exact Or.inr (hedge p hC)
  · exact Or.inl (hint p ⟨hp, hC⟩)

/-- The positive normal of an oriented surface points along `T × w` at the edge, `T` the velocity
and `w` an inward vector. -/
theorem inner_cross_pos_of_edge (hint : ∀ p ∈ S \ L.carrier, IsSurfaceAt S p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt S L.carrier p)
    (hunit : ∀ p ∈ S, ‖ν p‖ = 1)
    (hor : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)), (∀ s, 0 ≤ s → γ s ∈
        S) →
      HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 ∧
        ∀ i t, γ 0 = L i t → 0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    {j : Fin n} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ posTangentConeAt S (L j t))
    (hnt : ∀ a : ℝ, w ≠ a • deriv (L j) t) : 0 < ⟪ν (L j t), cross (deriv (L j) t) w⟫_ℝ := by
  have hpC : L j t ∈ L.carrier := mem_iUnion.2 ⟨j, t, rfl⟩
  have hpS : L j t ∈ S := (hedge _ hpC).mem hpC
  obtain ⟨φ, hφ, hps, h1, h2⟩ := hedge _ hpC
  have hp1 : φ (L j t) 1 = 0 :=
    (h2 ▸ mem_image_of_mem φ (⟨hps, hpC⟩ : L j t ∈ φ.source ∩ L.carrier) :
      φ (L j t) ∈ φ.target ∩ _).2.2
  obtain ⟨hw0, hw1⟩ := (mem_posTangentConeAt_iff_of_edgeChart hφ h1 hps hpS hp1).1 hw
  have hp0 : φ (L j t) 0 = 0 := (chart_mem_of_mem h1 hps hpS).1
  obtain ⟨γ, δ, hδ, hγS, hγ0, hγd⟩ := exists_curve_of_chart hφ h1 hps
    (v := fderiv ℝ φ (L j t) w) fun s hs => ⟨by simp [hp0, hw0],
      by simpa [hp1] using mul_nonneg hs hw1⟩
  obtain ⟨ho1, ho2⟩ := hor γ _ hγS hγd
  have hdet := ho2 j t hγ0
  rw [fderiv_chart_symm_comp hφ hps, det_eq_inner_cross, hγ0] at hdet
  have hcross : cross (deriv (L j) t) (δ • w) = δ • cross (deriv (L j) t) w := by
    simpa using cross_add_smul (deriv (L j) t) w w δ 0
  rw [hcross, inner_smul_right] at hdet
  refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right hdet hδ) fun he => ?_
  have hperp : ∀ x ∈ tangentConeAt ℝ S (L j t), ⟪ν (L j t), x⟫_ℝ = 0 := fun x hx =>
    inner_normal_eq_zero_of_orientedSurface hint hedge (fun γ w a b => (hor γ w a b).1) hpS hx
  have hT : deriv (L j) t ∈ tangentConeAt ℝ S (L j t) :=
    BallCurve.hasDerivAt_mem_tangentConeAt ((L.contDiff j).differentiable (by simp) t).hasDerivAt
      fun s => (hedge _ (mem_iUnion.2 ⟨j, s, rfl⟩)).mem (mem_iUnion.2 ⟨j, s, rfl⟩)
  have h := eq_smul_cross_of_inner_eq_zero (inner_cross_self_pos (L.deriv_ne_zero j t) hnt).ne'
    (hperp _ hT) (hperp _ (tangentConeAt_mono_field hw))
  rw [← he, zero_div, zero_smul] at h
  simpa [h] using hunit _ hpS

/-- **Curves off an oriented surface** have total linking integral zero with its oriented edge. -/
theorem sum_linkingIntegral_eq_zero_of_forall_notMem (hS : IsCompact S)
    (hint : ∀ p ∈ S \ L.carrier, IsSurfaceAt S p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt S L.carrier p) (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ S, ‖ν p‖ = 1)
    (hor : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)), (∀ s, 0 ≤ s → γ s ∈
        S) →
      HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 ∧
        ∀ i t, γ 0 = L i t → 0 ≤ (Matrix.of ![w.ofLp, (ν (γ 0)).ofLp, (deriv (L i) t).ofLp]).det)
    {C : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ ∞ C) (hp : Function.Periodic C (2 *
        Real.pi))
    (hCS : ∀ u, C u ∉ S) : ∑ j, linkingIntegral C (L j) = 0 := by
  obtain ⟨B, hB, hBloc, hBint⟩ := exists_circulationField hC hp
  have hWo : IsOpen (range C)ᶜ :=
    (hp.compact_of_continuous Real.two_pi_pos.ne' hC.continuous).isClosed.isOpen_compl
  have hSW : S ⊆ (range C)ᶜ := fun x hx ⟨u, hu⟩ => hCS u (hu ▸ hx)
  set Ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3))
      →L[ℝ] ℝ := fun x => (innerSL ℝ (ν x)).smulRight (B x) with hΩ
  have hΩs : ContDiffOn ℝ ∞ Ω (range C)ᶜ :=
    ((innerSL ℝ).contDiff.comp hν).contDiffOn.smulRight hB
  obtain ⟨s, c, ρ, hρ, hsum⟩ :=
    exists_edgePartition hS L.isClosed_carrier hint hedge hWo hSW
  have hperp : ∀ p ∈ S, ∀ x ∈ tangentConeAt ℝ S p, ⟪ν p, x⟫_ℝ = 0 := fun p hp x hx =>
    inner_normal_eq_zero_of_orientedSurface hint hedge (fun γ w a b => (hor γ w a b).1) hp hx
  have hcurl : ∀ i, ∀ q ∈ (c i).upper, (c i).curl Ω q = 0 := by
    intro i q hq
    have hqS := (c i).param_mem hq.1 (le_of_lt hq.2)
    obtain ⟨U, g, hU, hxU, hg, hgB⟩ := hBloc _ (hSW hqS)
    set σ := fun r => ⟪ν ((c i).param r), (c i).normal r⟫_ℝ with hσ
    have hσ1 : ∀ r ∈ (c i).upper, |σ r| = 1 := fun r hr => by
      have hrS := (c i).param_mem hr.1 (le_of_lt hr.2)
      have h := (c i).eq_smul_normal hr.1 (a := ν ((c i).param r)) fun ξ => hperp _ hrS _
        (((c i).mem_tangentConeAt_iff hr.1 (le_of_lt hr.2)).2 (mem_range_self ξ))
      have h1 := hunit _ hrS
      rw [h, norm_smul, (c i).norm_normal hr.1, mul_one] at h1
      exact h1
    have hσc : ContinuousAt σ q :=
      ((hν.continuous.continuousAt.comp ((c i).hasFDerivAt_param hq.1).continuousAt).inner
        ((c i).contDiffOn_normal.continuousOn.continuousAt ((c i).isOpen_dom.mem_nhds hq.1)))
    have hev : ∀ᶠ r in 𝓝 q, r ∈ (c i).upper ∧ σ r = σ q ∧ (c i).param r ∈ U := by
      filter_upwards [(c i).isOpen_upper.mem_nhds hq,
        hσc.eventually (Metric.ball_mem_nhds (σ q) one_pos),
        ((c i).hasFDerivAt_param hq.1).continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)]
        with r hr hd hrU
      refine ⟨hr, ?_, hrU⟩
      simp only [Real.dist_eq] at hd
      rcases (abs_eq zero_le_one).1 (hσ1 r hr) with h | h <;>
        rcases (abs_eq zero_le_one).1 (hσ1 q hq) with h' | h' <;> rw [h, h'] at hd ⊢ <;>
        norm_num at hd
    set h := fun r => σ q * g ((c i).param r) with hhdef
    have hh : ContDiffAt ℝ 2 h q :=
      contDiffAt_const.mul ((((hg.contDiffAt (hU.mem_nhds hxU))).comp q
        ((c i).contDiffOn_param.contDiffAt ((c i).isOpen_dom.mem_nhds hq.1))).of_le
          ENat.LEInfty.out)
    have hform : ∀ ξ, (fun r => (c i).pullForm Ω r ξ) =ᶠ[𝓝 q] fun r => fderiv ℝ h r ξ := fun ξ =>
      hev.mono fun r hr => by
        have hd : HasFDerivAt (fun r => g ((c i).param r))
            ((fderiv ℝ g ((c i).param r)).comp (fderiv ℝ (c i).param r)) r :=
          ((hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hr.2.2)).hasFDerivAt.comp
            r ((c i).hasFDerivAt_param hr.1.1)
        show Ω ((c i).param r) ((c i).normal r) (fderiv ℝ (c i).param r ξ) = fderiv ℝ h r ξ
        rw [(hd.const_mul (σ q)).fderiv (f := h), ← hr.2.1]
        simp [hΩ, hσ, hgB _ hr.2.2]
    have hdd : DifferentiableAt ℝ (fderiv ℝ h) q :=
      (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsymm : IsSymmSndFDerivAt ℝ h q :=
      hh.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
    have hder : ∀ ξ η : (ℝ × ℝ), fderiv ℝ (fun r => (c i).pullForm Ω r ξ) q η =
        fderiv ℝ (fderiv ℝ h) q η ξ := fun ξ η => by
      rw [(hform ξ).fderiv_eq, fderiv_clm_apply hdd (differentiableAt_const ξ)]
      simp
    rw [EdgeParam.curl, hder, hder, hsymm, sub_self]
  have hstokes := sum_setIntegral_mul_curl_eq hWo hSW hΩs hρ hsum
  rw [Finset.sum_eq_zero fun i _ => setIntegral_eq_zero_of_forall_eq_zero fun q hq => by
    rw [hcurl i q hq, mul_zero]] at hstokes
  have hLS : ∀ j t, L j t ∈ S := fun j t =>
    (hedge _ (mem_iUnion.2 ⟨j, t, rfl⟩)).mem (mem_iUnion.2 ⟨j, t, rfl⟩)
  rw [sum_setIntegral_axis_eq (ν := fun j t => ν (L j t)) hLS hSW hΩs hρ hsum
    (fun j => hν.continuous.comp (L.contDiff j).continuous)
    (fun j t => ⟨hunit _ (hLS j t), hperp _ (hLS j t)⟩)
    fun j t w hw hnt => inner_cross_pos_of_edge hint hedge hunit hor hw hnt] at hstokes
  rw [hstokes]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hBint (L j) (L.contDiff j) fun u t h => hCS u (h ▸ hLS j t)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 : ⟪ν (L j t), ν (L j t)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit _ (hLS j t), one_pow]
  simp only [hΩ, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, h1, one_smul]

/-- **The framing of an oriented surface**: a short push-off of a component along the normal has
total linking integral zero with the link. -/
theorem IsSphereSeifertMatrix.IsOrientedSurface.eventually_sum_linkingIntegral_pushOff
    (h : IsSphereSeifertMatrix.IsOrientedSurface L S ν) (j : Fin n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ i s t, L i s ≠ L j t + ε • ν (L j t)) ∧
      ∑ i, linkingIntegral (L i) (fun t => L j t + ε • ν (L j t)) = 0 := by
  obtain ⟨⟨hS, hint, hedge, -⟩, hν, hunit, hor⟩ := h
  have hLS : ∀ j t, L j t ∈ S := fun j t =>
    (hedge _ (mem_iUnion.2 ⟨j, t, rfl⟩)).mem (mem_iUnion.2 ⟨j, t, rfl⟩)
  obtain ⟨δ, hδ, hoff⟩ := exists_pos_forall_add_smul_normal_notMem hS hint hedge
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  set C := fun t => L j t + ε • ν (L j t) with hCdef
  have hCS : ∀ t, C t ∉ S := fun t => hoff _ (hLS j t) _
    ⟨hunit _ (hLS j t), fun w hw => inner_normal_eq_zero_of_orientedSurface hint hedge
      (fun γ w a b => (hor γ w a b).1) (hLS j t) hw⟩ ε hε
  have hC : ContDiff ℝ ∞ C := (L.contDiff j).add ((hν.comp (L.contDiff j)).const_smul ε)
  have hp : Function.Periodic C (2 * Real.pi) := fun t => by simp only [hCdef, L.periodic j t]
  refine ⟨fun i s t h => hCS t ((show C t = L i s from h.symm) ▸ hLS i s), ?_⟩
  have h0 := sum_linkingIntegral_eq_zero_of_forall_notMem hS hint hedge hν hunit hor hC hp hCS
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => linkingIntegral_symm
    ((L.contDiff i).of_le ENat.LEInfty.out) (hC.of_le ENat.LEInfty.out)
    fun s t h => hCS t (h ▸ hLS i s)

/-- Every link with at least one component has an oriented surface. -/
theorem exists_isOrientedSurface (hn : 0 < n) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ S ν, IsSphereSeifertMatrix.IsOrientedSurface L S ν := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨N, β, w₀, L₀, -, hL₀, hiso₀⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have hN : 0 < N := by
    obtain ⟨f, -⟩ := hL₀
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f ⟨0, hn⟩).elim0
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨L₂, hC, hiso₂⟩ :=
    hL₀.exists_isotopic_stabilised (⟨N, by omega⟩ : Fin (N + 1 + 1 - 1)) (by simp) true
  obtain ⟨r₂, A₂, F₂, ν₂, ⟨hF₂, hint₂, hedge₂, hν₂, hunit₂, hor₂⟩, hon₂⟩ :=
    Braid.IsClosedBraid.exists_isSeifertMatrix_of_word (Nat.succ_pos (N + 1)) hC
  obtain ⟨F, ν, ⟨⟨g, hg⟩, hint, hedge, hν, hunit, hor⟩, -⟩ :=
    exists_seifertSurface_of_isotopic (h01.trans (hiso₀.symm.trans hiso₂)).symm
      hF₂ hint₂ hedge₂ hν₂ hunit₂ hor₂ hon₂
  have hconn : IsConnected F := isConnected_iff_connectedSpace.2 hg.connectedSpace
  refine ⟨F, ν, ⟨isCompact_iff_compactSpace.2 hg.compactSpace, hint, hedge,
    fun p hp => ⟨g, n, hn, ?_⟩⟩, hν, hunit, hor⟩
  exact hg.of_homeomorph
    (Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hp).symm)

end Knot
