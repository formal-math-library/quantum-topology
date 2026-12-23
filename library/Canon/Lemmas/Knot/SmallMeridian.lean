/-
Small loops about a link and the meridians of a tube.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.TwistShift
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Small loops about a link

A map to the circle on the complement of an oriented link in an oriented three-manifold has one
degree on the meridians of a component.  It has the same degree on every small loop about the
component: on the image of a small circle about the first axis under a chart that carries this axis
to the component, with its direction, and preserves orientation.

## Main definitions

* `Knot.Tube.TurnsOnce T u`: the map `u` has degree one on the meridians of the tube `T`.

## Main results

* `Knot.Tube.eventually_winding_eq`: the degree on small loops.
* `Knot.Tube.winding_eq`: the degree on the meridians of a component is one number.
* `Knot.Tube.exists_parameter`: the parameter of a link on an axis that a chart carries into it.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Manifold
open Jordan (dir)

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The degree of a map to the circle off a link on the meridians of a component is one number. -/
theorem winding_eq [T2Space M] (T : Tube L) {u : M → Circle} (hu : ContinuousOn u L.carrierᶜ)
    (c : Fin n) (s t : ℝ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    Circle.winding (fun w => u (T c (s, w))) 0 r =
      Circle.winding (fun w => u (T c (t, w))) 0 R := by
  have hloop (t : ℝ) {r : ℝ} (hr : 0 < r) : ContinuousOn (fun w => u (T c (t, w))) (sphere 0 r) :=
    hu.comp ((T.continuous c).comp (by fun_prop)).continuousOn fun w hw =>
      T.mem_complement c _ (ne_of_mem_sphere hw hr.ne')
  rw [Circle.winding_eq_degree hr.le (hloop s hr), Circle.winding_eq_degree hR.le (hloop t hR)]
  have hpos (x : unitInterval) : 0 < (1 - x : ℝ) * r + x * R := by
    rcases eq_or_lt_of_le x.2.2 with h | h
    · rw [h]
      simpa using hR
    · have := mul_pos (sub_pos.2 h) hr
      have := mul_nonneg x.2.1 hR.le
      linarith
  exact Circle.degree_eq_of_homotopic ⟨{
    toFun := fun x => u (T c ((1 - x.1 : ℝ) * s + x.1 * t,
      (((1 - x.1 : ℝ) * r + x.1 * R : ℝ) : ℂ) * x.2))
    continuous_toFun := hu.comp_continuous ((T.continuous c).comp (by fun_prop)) fun x =>
      T.mem_complement c _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos x.1).ne')
        (Circle.coe_ne_zero _))
    map_zero_left := fun z => by simp
    map_one_left := fun z => by simp }⟩

/-- A map to the circle off a link *turns once* about the link if it has degree one on the meridians
of a tube. -/
structure TurnsOnce (T : Tube L) (u : M → Circle) : Prop where
  continuousOn : ContinuousOn u L.carrierᶜ
  winding_eq_one : ∀ c t, Circle.winding (fun w => u (T c (t, w))) 0 1 = 1

/-- A smooth chart that carries the first axis into a link gives the parameter of the link on this
axis a derivative other than zero. -/
theorem exists_parameter [T2Space M] (T : Tube L) {Φ : ℝ × ℂ → M}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ 0)
    (hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ 0)) {c : Fin n} {s : ℝ} (h0 : Φ 0 = L c s)
    (hL : ∀ᶠ t : ℝ in 𝓝 0, Φ (t, 0) ∈ L.carrier) :
    ∃ φ : ℝ → ℝ, φ 0 = s ∧ deriv φ 0 ≠ 0 ∧ ∀ᶠ t in 𝓝 0, Φ (t, 0) = L c (φ t) := by
  obtain ⟨g, hg0, hg, hfg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self c) (s, 0)) (T.mfderiv_self_bijective c (s, 0))
  rw [← T.core] at h0
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (g ∘ Φ) 0 := hg.comp_of_eq hΦ h0
  have hT : T c ∘ (g ∘ Φ) =ᶠ[𝓝 0] Φ := by
    have := hΦ.continuousAt.tendsto
    rw [h0] at this
    exact this.eventually hfg
  have hax : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
    (show Continuous fun t : ℝ => ((t, 0) : ℝ × ℂ) by fun_prop).tendsto 0
  have hcore : ∀ᶠ t : ℝ in 𝓝 0, ((g ∘ Φ) (t, 0)).2 = 0 := by
    filter_upwards [hax.eventually hT, hL] with t h1 h2
    by_contra h3
    rw [← h1] at h2
    obtain ⟨j, t', ht'⟩ := mem_iUnion.1 h2
    exact (L.mem_complement _).1 (T.mem_complement c _ h3) j t' ht'
  refine ⟨fun t => ((g ∘ Φ) (t, 0)).1, ?_, fun h1 => ?_, ?_⟩
  · exact congrArg Prod.fst ((congrArg g h0).trans hg0)
  · have hD := (contMDiffAt_iff_contDiffAt.1 hs).differentiableAt (by simp) |>.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (g ∘ Φ) (t, 0)) (fderiv ℝ (g ∘ Φ) 0 (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hD
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
    have h3 : fderiv ℝ (g ∘ Φ) 0 (1, 0) = 0 := Prod.ext
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 h2).deriv.symm.trans h1)
      ((((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 h2).congr_of_eventuallyEq
        (hcore.mono fun _ h => h.symm)).unique (hasDerivAt_const _ _))
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ 0 (1, 0) = 0 := by
      rw [← hT.mfderiv_eq, mfderiv_comp 0 ((T.contMDiff_self c _).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T c) ((g ∘ Φ) 0)) h3).trans (map_zero _)
    have h5 := hi (h4.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h5)
  · filter_upwards [hax.eventually hT, hcore] with t h1 h2
    rw [← T.core, ← h1, comp_apply]
    exact congrArg (T c) (Prod.ext rfl h2)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The disc coordinate of a tube along a map that carries the first axis to the link with its
direction and preserves orientation: near the centre it is a map of the plane that has there a
derivative of positive determinant. -/
theorem exists_coordinates (T : Tube L) (hT : T.PreservesOrientation o) {Φ : ℝ × ℂ → M}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ 0)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o Φ 0) {c : Fin n} {φ : ℝ → ℝ}
    (hφ : 0 < deriv φ 0) (hL : ∀ᶠ t in 𝓝 0, Φ (t, 0) = L c (φ t)) :
    ∃ (H : ℝ × ℂ → ℝ × ℂ) (A : ℂ →L[ℝ] ℂ), ContDiffAt ℝ ∞ H 0 ∧ H 0 = (φ 0, 0) ∧
      (∀ᶠ p in 𝓝 0, T c (H p) = Φ p) ∧ HasFDerivAt (fun w => (H (0, w)).2) A 0 ∧
      0 < ((starRingEnd ℂ) (A 1) * A Complex.I).im := by
  obtain ⟨g, hg0, hg, hfg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self c) (φ 0, 0)) (T.mfderiv_self_bijective c (φ 0, 0))
  have h0 : Φ 0 = T c (φ 0, 0) := by
    rw [T.core]
    exact hL.self_of_nhds
  have hs : ContDiffAt ℝ ∞ (g ∘ Φ) 0 := contMDiffAt_iff_contDiffAt.1 (hg.comp_of_eq hΦ h0)
  have hT' : ∀ᶠ p in 𝓝 0, T c ((g ∘ Φ) p) = Φ p := by
    have := hΦ.continuousAt.tendsto
    rw [h0] at this
    exact this.eventually hfg
  have hH0 : (g ∘ Φ) 0 = (φ 0, 0) := by rw [comp_apply, h0, hg0]
  -- the axis goes to the core
  have hφd : DifferentiableAt ℝ φ 0 := differentiableAt_of_deriv_ne_zero hφ.ne'
  have hax : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
    (show Continuous fun t : ℝ => ((t, 0) : ℝ × ℂ) by fun_prop).tendsto 0
  have hcore : (fun t : ℝ => ((φ t, 0) : ℝ × ℂ)) =ᶠ[𝓝 0] fun t : ℝ => (g ∘ Φ) (t, 0) := by
    have h1 : ContinuousAt (fun t : ℝ => |((g ∘ Φ) (t, 0)).1 - φ t|) 0 :=
      ((hs.continuousAt.tendsto.comp hax).fst_nhds.sub hφd.continuousAt).abs
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), |((g ∘ Φ) (t, 0)).1 - φ t| < 2 * Real.pi := by
      refine h1.eventually (gt_mem_nhds ?_)
      have : ((g ∘ Φ) ((0 : ℝ), (0 : ℂ))).1 = φ 0 := congrArg Prod.fst hH0
      change |((g ∘ Φ) ((0 : ℝ), (0 : ℂ))).1 - φ 0| < _
      rw [this, sub_self, abs_zero]
      exact Real.two_pi_pos
    filter_upwards [hax.eventually hT', hL, h2] with t h3 h4 h5
    rw [h4, ← T.core] at h3
    obtain ⟨-, hw, k, hk⟩ := T.injective (s := ((g ∘ Φ) (t, 0)).1) (w := ((g ∘ Φ) (t, 0)).2)
      (t := φ t) (w' := 0) h3
    have hk0 : k = 0 := by
      by_contra hne
      have h6 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h5
      nlinarith [Real.two_pi_pos]
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext hk.symm hw.symm
  have hD : HasFDerivAt (g ∘ Φ) (fderiv ℝ (g ∘ Φ) 0) 0 :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have hD1 : fderiv ℝ (g ∘ Φ) 0 (1, 0) = (deriv φ 0, 0) := by
    have h1 : HasDerivAt (fun t : ℝ => (g ∘ Φ) (t, 0)) (fderiv ℝ (g ∘ Φ) 0 (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hD
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
    exact (h1.congr_of_eventuallyEq hcore).unique
      (hφd.hasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
  have hdet : 0 < LinearMap.det (fderiv ℝ (g ∘ Φ) 0 : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) := by
    have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
        (g ∘ Φ) 0 :=
      Manifold.Orientation.PreservesAt.of_comp_left (g := T c) (hT c _)
        (ho.congr_of_eventuallyEq (hT'.mono fun _ h => h.symm))
        ((T.contMDiff_self c _).mdifferentiableAt (by simp))
        ((contMDiffAt_iff_contDiffAt.2 hs).mdifferentiableAt (by simp))
    rcases (Manifold.exists_linearEquiv_mfderiv_map_eq_iff (g ∘ Φ) 0
      Manifold3.stdOrientationRealComplex Manifold3.stdOrientationRealComplex).1 h1 with
      ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (Module.Ray.ne_neg_self _)
  refine ⟨g ∘ Φ, (ContinuousLinearMap.snd ℝ ℝ ℂ).comp
    ((fderiv ℝ (g ∘ Φ) 0).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)), hs, hH0, hT', ?_, ?_⟩
  · exact (HasFDerivAt.comp (0 : ℂ) hD (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt).snd
  · rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three] at hdet
    simp only [Matrix.of_apply, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two,
      ContinuousLinearMap.coe_coe, hD1, Complex.zero_re, Complex.zero_im] at hdet
    refine pos_of_mul_pos_right (hdet.trans_eq ?_) hφ.le
    simp
    ring

/-- A map to the circle off a link has the same degree on every small loop about a component as on
the meridians of a tube: the small loop is the image of a circle about the first axis under a map
that carries this axis to the component with its direction and preserves orientation. -/
theorem eventually_winding_eq [T2Space M] (T : Tube L) (hT : T.PreservesOrientation o)
    {u : M → Circle} (hu : ContinuousOn u L.carrierᶜ) {Φ : ℝ × ℂ → M}
    (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ 0)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o Φ 0) {c : Fin n} {φ : ℝ → ℝ}
    (hφ : 0 < deriv φ 0) (hL : ∀ᶠ t in 𝓝 0, Φ (t, 0) = L c (φ t)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Circle.winding (fun w => u (Φ (0, w))) 0 r =
      Circle.winding (fun w => u (T c (φ 0, w))) 0 1 := by
  obtain ⟨H, A, hH, hH0, hTH, hA, hdet⟩ := T.exists_coordinates hT hΦ ho hφ hL
  have hin : Tendsto (fun w : ℂ => ((0, w) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
    (show Continuous fun w : ℂ => ((0, w) : ℝ × ℂ) by fun_prop).tendsto 0
  have hHc : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt (fun w => H (0, w)) w :=
    (hin.eventually ((hH.of_le (m := 1) (by simp)).eventually (by simp))).mono fun w h =>
      h.continuousAt.comp_of_eq (f := fun w : ℂ => ((0, w) : ℝ × ℂ)) (by fun_prop) rfl
  have hB0 : (H ((0 : ℝ), (0 : ℂ))).2 = 0 := congrArg Prod.snd hH0
  obtain ⟨δ, hδ, hw⟩ := BordismPresentation.TwistShift.exists_winding_eq_one hA
    (hHc.mono fun w h => h.snd) hdet
  simp only [hB0, sub_zero] at hw
  have hker : LinearMap.ker (A : ℂ →ₗ[ℝ] ℂ) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    have h : w.re • A 1 + w.im • A Complex.I = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul, mul_one,
        Complex.re_add_im]
      exact hw
    have h1 := congrArg (fun z => ((starRingEnd ℂ) (A 1) * z).im) h
    have h2 := congrArg (fun z => (z * (starRingEnd ℂ) (A Complex.I)).im) h
    simp only [Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.zero_im] at h1 h2 hdet
    refine Complex.ext ?_ ?_
    · refine (mul_eq_zero.1 (?_ : w.re * ((A 1).re * (A Complex.I).im +
        -(A 1).im * (A Complex.I).re) = 0)).resolve_right hdet.ne'
      linarith
    · refine (mul_eq_zero.1 (?_ : w.im * ((A 1).re * (A Complex.I).im +
        -(A 1).im * (A Complex.I).re) = 0)).resolve_right hdet.ne'
      linarith
  have hne : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → (H (0, w)).2 ≠ 0 :=
    eventually_nhdsWithin_iff.1
      (hA.eventually_ne ((A : ℂ →ₗ[ℝ] ℂ).exists_antilipschitzWith hker |>.imp fun _ h => h.2))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hHc.and hne).and (hin.eventually hTH))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hε)] with r hr
  have hr0 : 0 < r := hr.1
  have hmem (z : Circle) : dist ((0 : ℂ) + r * z) 0 < ε := by
    rw [mem_sphere.1 (Circle.add_mul_mem_sphere hr0.le z)]
    exact hr.2.trans_le (min_le_right _ _)
  have hz0 (z : Circle) : (0 : ℂ) + r * z ≠ 0 := by
    rw [zero_add]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') z.coe_ne_zero
  let h : Circle → ℝ × ℂ := fun z => H (0, (0 : ℂ) + r * z)
  have hh : Continuous h := continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := fun w => H (0, w)) (hball (hmem z)).1.1 (by fun_prop)
  have hh0 (z : Circle) : (h z).2 ≠ 0 := (hball (hmem z)).1.2 (hz0 z)
  have hmer : ContinuousOn (fun w => u (T c (φ 0, w))) (sphere 0 1) :=
    hu.comp ((T.continuous c).comp (by fun_prop)).continuousOn fun w hw =>
      T.mem_complement c _ (ne_of_mem_sphere hw one_ne_zero)
  have hB : ContinuousOn (fun w => dir (H (0, w)).2) (sphere 0 r) := fun w hw => by
    have hw' : dist w 0 < ε := by
      rw [mem_sphere.1 hw]
      exact hr.2.trans_le (min_le_right _ _)
    exact ((Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds
      ((hball hw').1.2 (ne_of_mem_sphere hw hr0.ne')))).comp
        (f := fun w => (H (0, w)).2) (hball hw').1.1.snd).continuousWithinAt
  have hcore : ContinuousOn (fun w => u (T c (H (0, w)))) (sphere 0 r) := fun w hw => by
    have hw' : dist w 0 < ε := by
      rw [mem_sphere.1 hw]
      exact hr.2.trans_le (min_le_right _ _)
    refine ((hu.continuousAt (L.isClosed_carrier.isOpen_compl.mem_nhds
      (T.mem_complement c (H (0, w)).1 ((hball hw').1.2 (ne_of_mem_sphere hw hr0.ne'))))).comp
        (f := fun w => T c (H (0, w))) ?_).continuousWithinAt
    exact (T.continuous c).continuousAt.comp (hball hw').1.1
  have hdeg := (Circle.winding_eq_degree hr0.le hB).symm.trans
    (hw r ⟨hr0, hr.2.trans_le (min_le_left _ _)⟩)
  rw [Circle.winding_congr (g' := fun w => u (T c (H (0, w)))) hr0.le fun w hw => congrArg u
      (hball (by rw [mem_sphere.1 hw]; exact hr.2.trans_le (min_le_right _ _))).2.symm,
    Circle.winding_eq_degree hr0.le hcore, Circle.winding_eq_degree zero_le_one hmer]
  refine Eq.trans ?_ ((Circle.degree_comp _ _).trans ((congrArg _ hdeg).trans (mul_one _)))
  have hs (s : unitInterval) (z : Circle) :
      (((1 - s : ℝ) + s / ‖(h z).2‖ : ℝ) : ℂ) * (h z).2 ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) (hh0 z)
    have h1 := norm_pos_iff.2 (hh0 z)
    rcases eq_or_lt_of_le s.2.2 with h2 | h2
    · rw [h2]
      positivity
    · have := div_nonneg s.2.1 h1.le
      linarith
  refine Circle.degree_eq_of_homotopic ⟨{
    toFun := fun x => u (T c ((1 - x.1 : ℝ) * (h x.2).1 + x.1 * φ 0,
      (((1 - x.1 : ℝ) + x.1 / ‖(h x.2).2‖ : ℝ) : ℂ) * (h x.2).2))
    continuous_toFun := hu.comp_continuous ((T.continuous c).comp (Continuous.prodMk (by fun_prop)
      (Continuous.mul (Complex.continuous_ofReal.comp (Continuous.add (by fun_prop)
        (Continuous.div (by fun_prop) (by fun_prop) fun x => norm_ne_zero_iff.2 (hh0 x.2))))
        (by fun_prop)))) fun x => T.mem_complement c _ (hs x.1 x.2)
    map_zero_left := fun z => by simp [h]
    map_one_left := fun z => ?_ }⟩
  simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, Complex.ofReal_div,
    Complex.ofReal_one, ContinuousMap.comp_apply, ContinuousMap.coe_mk, h]
  rw [Jordan.coe_dir (by simpa [h] using hh0 z), one_div_mul_eq_div]

end Knot.Tube
