/-
Narrow model tubes of winding links.
-/
import Canon.Lemmas.Braid.ClosedBraidTube
import Canon.Lemmas.Braid.ClosedBraidTube.Core
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Lasagna.CableBraid.Model.Cable
import Canon.Lemmas.Lasagna.CableBraid.Slide.Windows

/-!
# Narrow model tubes

A winding link in general position has a model tube of every small width.  Where all components
turn positively about the axis, the tube with conjugated discs preserves orientation, and the
linking number of a component with its parallel is that with a small vertical push-off.

## Main results

* `Lasagna.CableBraid.Winding.eventually_exists_spaceTube`: model tubes exist.
* `Lasagna.CableBraid.Winding.preservesOrientation_conjOn`: their orientation.
* `Lasagna.CableBraid.Winding.sphereLinkingNumber_corePair_eq`: their framing.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Braid.ClosedBraid

noncomputable section

namespace Lasagna.CableBraid.Winding

variable {n : ℕ} {W : Winding n}

/-- The derivative of the model tube along lines. -/
theorem fderiv_tubePoint {ε : ℝ} (hε : ε ≠ 0) (i : Fin n) (t : ℝ) (z : ℂ) (v : ℝ × ℂ) :
    fderiv ℝ (W.tubePoint ε i) (t, z) v =
      cyl (deriv (W.radius i) t * v.1 + ε * v.2.re / (1 + z.re ^ 2),
          deriv (W.height i) t * v.1 + v.2.im / (1 + (z.im / ε) ^ 2)) (W.turns i * t) +
        ((W.radius i t + (tubeOffset ε z).re) * (W.turns i * v.1)) •
          cyl (1, 0) (W.turns i * t + Real.pi / 2) := by
  have hd := ((contDiff_tubePoint W ε i).differentiable (by simp) (t, z)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((t, z) : ℝ × ℂ) + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((t, z) : ℝ × ℂ)
  have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((t, z) : ℝ × ℂ) + s • v) (0 : ℝ)
    (by simpa using hd) hline
  refine hc.unique ?_
  have h1 : HasDerivAt (fun s : ℝ => t + s * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t
  have hx : HasDerivAt (fun s : ℝ => ε * Real.arctan (z.re + s * v.2.re))
      (ε * v.2.re / (1 + z.re ^ 2)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add z.re).arctan.const_mul ε
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hy : HasDerivAt (fun s : ℝ => ε * Real.arctan ((z.im + s * v.2.im) / ε))
      (v.2.im / (1 + (z.im / ε) ^ 2)) 0 := by
    have h :=
      ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add z.im).div_const ε).arctan.const_mul ε
    refine h.congr_deriv ?_
    simp only [id_eq, zero_mul, add_zero, one_mul]
    field_simp
  have hat : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasDerivAt g (deriv g t) (t + 0 * v.1) := fun g hg => by
    rw [zero_mul, add_zero]
    exact (hg.differentiable (by simp) t).hasDerivAt
  have hR := ((hat _ (W.contDiff_radius i)).comp (0 : ℝ) h1).add hx
  have hH := ((hat _ (W.contDiff_height i)).comp (0 : ℝ) h1).add hy
  have hA := h1.const_mul (W.turns i : ℝ)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro k
  fin_cases k
  · refine ((hR.mul hA.cos).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [cyl, tubeOffset, Real.cos_add_pi_div_two]
      ring
    · simp [tubePoint, cyl, tubeOffset]
  · refine ((hR.mul hA.sin).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [cyl, tubeOffset, Real.sin_add_pi_div_two]
      ring
    · simp [tubePoint, cyl, tubeOffset]
  · refine (hH.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [cyl]
    · simp [tubePoint, cyl, tubeOffset]

/-- The offsets are bounded by the width. -/
theorem abs_tubeOffset_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    |(tubeOffset ε z).re| < ε * (Real.pi / 2) ∧ |(tubeOffset ε z).im| < ε * (Real.pi / 2) := by
  have h : ∀ x : ℝ, |ε * Real.arctan x| < ε * (Real.pi / 2) := fun x => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_mul_of_pos_left
      (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩) hε
  exact ⟨h _, h _⟩

/-- **Model tubes exist**: for all small widths the model map is a tube of the winding link. -/
theorem eventually_exists_spaceTube (hW : W.IsGeneric) (h : W.IsEmbedded) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T : Knot.Tube (W.link h), ∀ i p, T i p = W.tubePoint ε i p := by
  obtain ⟨η, σ, γ, -, hw⟩ := exists_isWindows hW h one_pos
  have hrad : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, ε * (Real.pi / 2) < W.radius i t := fun i => by
    obtain ⟨c, -, hc⟩ := isCompact_Icc.exists_isMinOn (s := Icc (0 : ℝ) (0 + 2 * Real.pi))
      ⟨0, by simp [Real.pi_pos.le]⟩ (W.contDiff_radius i).continuous.continuousOn
    have hb : ∀ t, W.radius i c ≤ W.radius i t := fun t => by
      obtain ⟨s, hs, e⟩ := (W.periodic_radius i).exists_mem_Ico₀ Real.two_pi_pos t
      rw [e]
      exact hc ⟨hs.1, by rw [zero_add]; exact hs.2.le⟩
    have ht : Tendsto (fun ε : ℝ => ε * (Real.pi / 2)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (eventually_lt_nhds (W.radius_pos i c))] with ε hε t
    exact hε.trans_le (hb t)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * Real.pi < min γ σ :=
    (((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (zero_mul _)).mono_left
      nhdsWithin_le_nhds).eventually (eventually_lt_nhds (lt_min hw.gap_pos hw.bound_pos))
  filter_upwards [eventually_all.2 hrad, hsmall, self_mem_nhdsWithin] with ε hr hs hε
  rw [mem_Ioi] at hε
  have hpos : ∀ i t z, 0 < W.radius i t + (tubeOffset ε z).re := fun i t z => by
    linarith [hr i t, neg_abs_le (tubeOffset ε z).re, (abs_tubeOffset_le hε z).1]
  refine ⟨{
    toFun := W.tubePoint ε
    contMDiff' := fun i => Knot.Tube.contMDiff_of_contDiff (contDiff_tubePoint W ε i)
    periodic' := fun i t z => ?_
    mfderiv_injective' := fun i p => ?_
    injective' := fun i j s t w w' e => ?_
    core' := fun i t => tubePoint_zero W ε i t }, fun i p => rfl⟩
  · simp only [tubePoint, W.periodic_radius i t, W.periodic_height i t]
    rw [show (W.turns i : ℝ) * (t + 2 * Real.pi) =
      W.turns i * t + W.turns i * (2 * Real.pi) by ring, cyl_add_int_mul_two_pi]
  · rw [Knot.Tube.mfderiv_eq_fderiv_of_euclidean]
    obtain ⟨t, z⟩ := p
    refine (injective_iff_map_eq_zero _).2 ?_
    show ∀ v : ℝ × ℂ, fderiv ℝ (W.tubePoint ε i) (t, z) v = 0 → v = 0
    intro v hv
    rw [fderiv_tubePoint hε.ne'] at hv
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hv
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hv
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hv
    simp [cyl, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h0 h1 h2
    have hc := Real.sin_sq_add_cos_sq (W.turns i * t)
    have ht0 : (W.radius i t + (tubeOffset ε z).re) * (W.turns i * v.1) = 0 := by
      linear_combination Real.cos (W.turns i * t) * h1 - Real.sin (W.turns i * t) * h0 -
        (W.radius i t + (tubeOffset ε z).re) * (W.turns i * v.1) * hc
    have hv1 : v.1 = 0 := ((mul_eq_zero.1 ((mul_eq_zero.1 ht0).resolve_left
      (hpos i t z).ne')).resolve_left (Int.cast_ne_zero.2 (W.turns_ne i)))
    have hx : ε * v.2.re / (1 + z.re ^ 2) = 0 := by
      rw [hv1] at h0 h1
      linear_combination Real.cos (W.turns i * t) * h0 + Real.sin (W.turns i * t) * h1 -
        ε * v.2.re / (1 + z.re ^ 2) * hc
    rw [hv1, mul_zero, zero_add, div_eq_zero_iff] at h2
    rw [div_eq_zero_iff] at hx
    have hn : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x =>
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne'
    refine Prod.ext hv1 (Complex.ext ?_ (h2.resolve_right (hn _)))
    exact (mul_eq_zero.1 (hx.resolve_right (hn _))).resolve_left hε.ne'
  · obtain ⟨hp, a, ha⟩ := cyl_eq_cyl (hpos i s w) (hpos j t w') e
    obtain ⟨hp1, hp2⟩ := Prod.mk.inj hp
    have hfib : W.SameFibre i j s t := ⟨a, ha⟩
    have hb := abs_tubeOffset_le hε w
    have hb' := abs_tubeOffset_le hε w'
    have hgap : |W.radius i s - W.radius j t| < γ := by
      rw [show W.radius i s - W.radius j t = (tubeOffset ε w').re - (tubeOffset ε w).re by linarith]
      refine (abs_sub _ _).trans_lt ?_
      nlinarith [hb.1, hb'.1, (lt_min_iff.1 hs).1]
    rcases hw.gap i j s t hfib hgap with ⟨rfl, k, hk⟩ | ⟨s₀, t₀, hm, h1, h2, -⟩
    · rw [show s = t + k * (2 * Real.pi) by linarith, (W.periodic_radius i).int_mul k t] at hp1
      rw [show s = t + k * (2 * Real.pi) by linarith, (W.periodic_height i).int_mul k t] at hp2
      refine ⟨rfl, Complex.ext ?_ ?_, k, hk⟩
      · exact Real.arctan_injective (mul_left_cancel₀ hε.ne' (add_left_cancel hp1))
      · exact (div_left_inj' hε.ne').1
          (Real.arctan_injective (mul_left_cancel₀ hε.ne' (add_left_cancel hp2)))
    · have hlt : |W.height i s - W.height j t| < σ := by
        rw [show W.height i s - W.height j t = (tubeOffset ε w').im - (tubeOffset ε w).im by
          linarith]
        refine (abs_sub _ _).trans_lt ?_
        nlinarith [hb.2, hb'.2, (lt_min_iff.1 hs).2]
      rcases hw.height i j s₀ t₀ hm s t h1.le h2.le with h3 | h3
      · linarith [(abs_lt.1 hlt).2, h3.1]
      · linarith [(abs_lt.1 hlt).1, h3.1]

variable {h : W.IsEmbedded} {T : Knot.Tube (W.link h)} {ε : ℝ}

/-- Where all components turn positively, the model tube with conjugated discs preserves
orientation. -/
theorem preservesOrientation_conjOn (hε : 0 < ε) (hT : ∀ i p, T i p = W.tubePoint ε i p)
    (ht : ∀ i, 0 < W.turns i) :
    (T.conjOn fun _ => true).toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine Knot.Tube.preservesOrientation_toSphere _ fun i => ⟨(0, 0), ?_⟩
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    (Manifold3.realComplexBasis : Module.Basis (Fin 3) ℝ (ℝ × ℂ))
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :
      Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) ?_ ?_ ?_
  · exact Manifold3.stdOrientationRealComplex_eq
  · exact (Module.Basis.orientation_reindex ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm
  let J : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE
  have he : (T.conjOn fun _ => true) i = W.tubePoint ε i ∘ J := funext fun p => by
    rw [Knot.Tube.conjOn_apply, hT]
    rfl
  have hder : ∀ v, fderiv ℝ ((T.conjOn fun _ => true) i) ((0 : ℝ), (0 : ℂ)) v =
      fderiv ℝ (W.tubePoint ε i) ((0 : ℝ), (0 : ℂ)) (J v) := fun v => by
    rw [he, fderiv_comp _ (((contDiff_tubePoint W ε i).differentiable (by simp)) _)
      J.differentiableAt, J.fderiv,
      show J ((0 : ℝ), (0 : ℂ)) = ((0 : ℝ), (0 : ℂ)) from J.map_zero]
    rfl
  have key : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun k : Fin 3 =>
      fderiv ℝ ((T.conjOn fun _ => true) i) ((0 : ℝ), (0 : ℂ)) (Manifold3.realComplexBasis k)) =
        ε * W.radius i 0 * W.turns i := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp only [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
      Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, hder, J,
      fderiv_tubePoint hε.ne']
    simp [cyl, tubeOffset]
    ring
  rw [mfderiv_eq_fderiv]
  refine lt_of_lt_of_eq ?_ key.symm
  exact mul_pos (mul_pos hε (W.radius_pos i 0)) (Int.cast_pos.2 (ht i))

/-- The framing of a model tube is that of a vertical push-off. -/
theorem sphereLinkingNumber_corePair_eq (hT : ∀ i p, T i p = W.tubePoint ε i p)
    (i : Fin n) {w : ℤ}
    (hw : Knot.linkingIntegral (W.curve i) (fun t => W.curve i t +
      (ε * Real.arctan (1 / ε)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
        4 * Real.pi * w) :
    (T.toSphere.corePair i).sphereLinkingNumber 0 1 = w := by
  have hne : (0 : ℂ) ≠ Complex.I := Complex.I_ne_zero.symm
  rw [← T.toSphere.sphereLinkingNumber_curvePair_self i hne]
  have e : T.toSphere.curvePair i i 0 Complex.I (Or.inr hne) =
      (T.curvePair i i 0 Complex.I (Or.inr hne)).toSphere :=
    Knot.Link.ext fun a t => rfl
  rw [e, Knot.Link.sphereLinkingNumber_toSphere]
  refine Knot.Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
  rw [← hw]
  congr 1
  · funext t
    show T i (t, 0) = _
    rw [hT, tubePoint_zero]
  · funext t
    show T i (t, Complex.I) = _
    rw [hT]
    ext k
    fin_cases k <;> simp [tubePoint, tubeOffset, curve, cyl]

end Lasagna.CableBraid.Winding

end
