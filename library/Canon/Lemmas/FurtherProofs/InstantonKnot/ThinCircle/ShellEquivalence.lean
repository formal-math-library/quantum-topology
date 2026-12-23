/-
Flat connections in a flat tube without its axis.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionSimple
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LocalEquivalence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FlatShell
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.FlatFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.JoinedTube
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Intertwiner

/-!
# Flat connections in a flat tube without its axis

A flat tube without its axis has the fundamental group of a circle.  So flat connections there are
determined, up to gauge equivalence, by the conjugacy class of their holonomy, and this is given by
the real part.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.isGaugeEquivalentOn_of_re_holonomy_eq`
* `FurtherProofs.InstantonKnot.FlatTube.re_holonomy_eq_of_isGaugeEquivalentOn`: the converse.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Metric
open FurtherProofs.PropertyP FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- In the coordinates a tube without its axis is simply connected. -/
theorem simplyConnectedSpace_preimage_tubeDomain {σ σ' : ℝ} (hσ : 0 ≤ σ) (h : σ < σ') :
    SimplyConnectedSpace (tubePoint ⁻¹' tubeDomain σ σ') := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : SimplyConnectedSpace S := EuclideanSpace.simplyConnectedSpace_sphere le_rfl
  have : ContractibleSpace (Ioo σ σ') := (convex_Ioo σ σ').contractibleSpace (nonempty_Ioo.2 h)
  have : SimplyConnectedSpace (S × (ℝ × Ioo σ σ')) := SimplyConnectedSpace.prod
  have hpos (x : tubePoint ⁻¹' tubeDomain σ σ') : 0 < ‖(tubePoint x).2‖ := hσ.trans_lt x.2.1
  have hn (p : S × (ℝ × Ioo σ σ')) : ‖(p.2.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 3))‖ = p.2.2 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
      Real.norm_of_nonneg (hσ.trans p.2.2.2.1.le)]
  have hc : Continuous fun x : tubePoint ⁻¹' tubeDomain σ σ' => tubePoint x :=
    tubeEquiv.continuous.comp continuous_subtype_val
  let e : (tubePoint ⁻¹' tubeDomain σ σ') ≃ₜ S × (ℝ × Ioo σ σ') :=
    { toFun := fun x => (⟨‖(tubePoint x).2‖⁻¹ • (tubePoint x).2, mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos x).ne'])⟩,
        (tubePoint x).1, ⟨‖(tubePoint x).2‖, x.2⟩)
      invFun := fun p => ⟨tubeEquiv.symm (p.2.1, (p.2.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 3))), by
        rw [mem_preimage, tubePoint_tubeEquiv_symm, tubeDomain, mem_ofPred_eq, hn]
        exact p.2.2.2⟩
      left_inv := fun x => Subtype.ext (tubeEquiv.symm_apply_eq.2 (Prod.ext rfl
        (smul_inv_smul₀ (hpos x).ne' _)))
      right_inv := fun p => by
        have h1 := hn p
        refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Subtype.ext ?_))
        · simp only [tubePoint_tubeEquiv_symm, h1]
          exact inv_smul_smul₀ (hσ.trans_lt p.2.2.2.1).ne' _
        · simp only [tubePoint_tubeEquiv_symm]
        · simp only [tubePoint_tubeEquiv_symm, h1]
      continuous_toFun := by
        refine .prodMk (.subtype_mk ?_ _) (hc.fst.prodMk (.subtype_mk hc.snd.norm _))
        exact (hc.snd.norm.inv₀ fun x => (hpos x).ne').smul hc.snd
      continuous_invFun := by
        refine .subtype_mk (tubeEquiv.symm.continuous.comp ?_) _
        fun_prop }
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- The velocity of the lines parallel to the axis. -/
theorem hasDerivAt_add_single (x : EuclideanSpace ℝ (Fin 4)) (s : ℝ) :
    HasDerivAt (fun s => x + EuclideanSpace.single 0 s) (EuclideanSpace.single 0 1) s := by
  have h : (fun s : ℝ => x + EuclideanSpace.single (0 : Fin 4) s) =
      fun s => x + s • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
    funext s
    congr 1
    ext i
    simp [PiLp.single_apply]
  rw [h]
  simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).const_add x

/-- A solution of `u' = -b u` is a multiple of the transport, for any continuous `b`. -/
theorem eq_transport_mul {b u : ℝ → ℍ[ℝ]} (hb : Continuous b)
    (hu : ∀ s, HasDerivAt u (-(b s * u s)) s) (s : ℝ) : u s = transport b s * u 0 := by
  have hb' : Continuous fun s => -star (b s) := (continuous_star.comp hb).neg
  let R (s : ℝ) : ℍ[ℝ] := star (transport (fun s => -star (b s)) s)
  have hR (s) : HasDerivAt R (R s * b s) s := by
    refine (conjugation.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_transport hb' s)).congr_deriv ?_
    rw [conjugation_apply, neg_mul, neg_neg, star_mul, star_star]
  have h {w : ℝ → ℍ[ℝ]} (hw : ∀ s, HasDerivAt w (-(b s * w s)) s) : R s * w s = w 0 := by
    have h1 (s) : HasDerivAt (fun s => R s * w s) 0 s :=
      ((hR s).mul (hw s)).congr_deriv (by noncomm_ring)
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) s 0
    simpa [R, transport_zero hb'] using h2
  have h1 := h (hasDerivAt_transport hb)
  rw [transport_zero hb] at h1
  rw [← h hu, ← mul_assoc, mul_eq_one_comm.1 h1, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {ℓ c ρ σ σ' : ℝ} {U : FlatTube T ℓ c (-1) ρ} {F : QuaternionBundle T} {A B : M → FormSpace}
  {v : ℝ × EuclideanSpace ℝ (Fin 3)}

namespace FlatTube

/-- A connection along a circle, in the coordinates. -/
theorem alongCurve_eq_form (hv : v ∈ tubeDomain (-1) ρ) (s : ℝ) :
    F.alongCurve U.gauge A (fun s => U.map (v.1 + s, v.2)) s =
      U.form F A (tubeEquiv.symm v + EuclideanSpace.single 0 s) (EuclideanSpace.single 0 1) := by
  have h1 : tubePoint (tubeEquiv.symm v + EuclideanSpace.single 0 s) = (v.1 + s, v.2) := by
    rw [tubePoint_add_single, tubePoint_tubeEquiv_symm]
  have h2 : tubePoint (tubeEquiv.symm v + EuclideanSpace.single 0 s) ∈ tubeDomain (-1) ρ := by
    rw [h1]
    exact hv
  rw [U.form_single h2, QuaternionBundle.localForm_eq, U.alongCurve_eq hv]
  simp only [h1]

/-- The holonomies of gauge equivalent connections have the same real part. -/
theorem re_holonomy_eq_of_isGaugeEquivalentOn (hσ : 0 ≤ σ) (hσ' : σ' ≤ ρ)
    (hA : ∀ w ∈ tubeDomain σ σ', F.forms.IsSmoothAt A (U.map w))
    (h : F.IsGaugeEquivalentOn (U.map '' tubeDomain σ σ') A B) (hv : v ∈ tubeDomain σ σ') :
    (U.holonomy F A (U.map v)).re = (U.holonomy F B (U.map v)).re := by
  obtain ⟨u, hu, hAB⟩ := h
  have hv' : v ∈ tubeDomain (-1) ρ := ⟨by linarith [hv.1], hv.2.trans_le hσ'⟩
  have hm (s : ℝ) : U.map (v.1 + s, v.2) ∈ U.map '' tubeDomain σ σ' :=
    mem_image_of_mem _ (x := (v.1 + s, v.2)) hv
  have hk (s : ℝ) : U.map (v.1 + s, v.2) ∈ T.source U.gauge :=
    U.map_mem (v := (v.1 + s, v.2)) hv'
  rw [U.holonomy_map hv', U.holonomy_map hv']
  set a := F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2) with ha
  set b := F.alongCurve U.gauge B fun s => U.map (v.1 + s, v.2) with hb
  let f (s : ℝ) : ℍ[ℝ] := F.read U.gauge u (U.map (v.1 + s, v.2))
  have hf : ContDiff ℝ ∞ f := ContMDiff.contDiff fun s =>
    ContMDiffAt.comp s (g := F.read U.gauge u) (f := fun s => U.map (v.1 + s, v.2))
      ((MetricBundle.isSmoothAt_iff (hk s)).1 (hu _ (hm s)).1) (U.contMDiff_circle hv' s)
  have hu0 (s) : u (U.map (v.1 + s, v.2)) ≠ 0 := norm_ne_zero_iff.1 (by simp [(hu _ (hm s)).2])
  have hf0 (s) : f s ≠ 0 := (map_ne_zero_iff _ (F.turn U.gauge _).injective).2 (hu0 s)
  have hac : Continuous a := by
    rw [ha, funext (U.alongCurve_eq hv')]
    refine Continuous.const_smul (continuous_iff_continuousAt.2 fun s => ?_) c
    have h1 := ((MetricBundle.isSmoothAt_iff (hk s)).1 (hA (v.1 + s, v.2) hv)).continuousAt
    have h2 := (F.contMDiffOn_potential U.gauge 0).continuousOn.continuousAt
      ((T.isOpen_source _).mem_nhds (hk s))
    exact ContinuousAt.comp (f := fun s => U.map (v.1 + s, v.2))
      (((PiLp.continuous_apply 2 _ 0).continuousAt.comp h1).add h2)
        (U.contMDiff_circle hv').continuous.continuousAt
  have hfb (s) : b s = (f s)⁻¹ * a s * f s + (f s)⁻¹ * deriv f s := by
    have h1 (s) : tubePoint (tubeEquiv.symm v + EuclideanSpace.single 0 s) = (v.1 + s, v.2) := by
      rw [tubePoint_add_single, tubePoint_tubeEquiv_symm]
    have h2 : tubePoint (tubeEquiv.symm v + EuclideanSpace.single 0 s) ∈ tubeDomain (-1) ρ := by
      rw [h1]
      exact hv'
    have h3 := U.form_gaugeTransform (F := F) (A := A) h2 (w := u)
      (by rw [h1]; exact (hu _ (hm s)).1) (by rw [h1]; exact hu0 s)
    have h4 : U.form F B (tubeEquiv.symm v + EuclideanSpace.single 0 s) =
        U.form F (F.gaugeTransform u A) (tubeEquiv.symm v + EuclideanSpace.single 0 s) := by
      simp only [form, h1, hAB _ (hm s)]
    have h5 : ContDiffAt ℝ ∞ (fun y => F.read U.gauge u (U.map (tubePoint y)))
        (tubeEquiv.symm v + EuclideanSpace.single 0 s) := by
      refine ContMDiffAt.contDiffAt (ContMDiffAt.comp _ (g := F.read U.gauge u) ?_
        (U.contMDiffAt_map_tubePoint h2))
      rw [h1]
      exact (MetricBundle.isSmoothAt_iff (hk s)).1 (hu _ (hm s)).1
    have h6 := ((h5.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_add_single _ s)).deriv
    rw [hb, alongCurve_eq_form hv', h4, h3, gaugeForm_apply, ← alongCurve_eq_form hv', ← h6, h1]
    simp only [Function.comp_def, h1]
    rfl
  have hbc : Continuous b := by
    rw [funext hfb]
    have h1 : Continuous fun s => (f s)⁻¹ := hf.continuous.inv₀ hf0
    exact ((h1.mul hac).mul hf.continuous).add (h1.mul (hf.continuous_deriv (by simp)))
  have h1 := eq_transport_mul hac (u := fun s => f s * transport b s) (fun s => by
    refine ((hf.differentiable (by simp) s).hasDerivAt.mul
      (hasDerivAt_transport hbc s)).congr_deriv ?_
    rw [hfb s]
    simp only [add_mul, mul_add, mul_neg, mul_assoc, mul_inv_cancel_left₀ (hf0 s)]
    abel) ℓ
  have h2 : f ℓ = f 0 := by
    have h3 := U.map_add_period hv' 1
    rw [Int.cast_one, one_mul] at h3
    simp only [f, h3, add_zero]
  simp only [transport_zero hbc, mul_one, h2] at h1
  rw [← mul_inv_eq_iff_eq_mul₀ (hf0 0)] at h1
  rw [← h1, re_mul_comm, inv_mul_cancel_left₀ (hf0 0)]

end FlatTube

variable [T2Space M]

namespace FlatTube

variable [I.Boundaryless]

/-- The form of a flat connection on a part of the tube is flat. -/
theorem isConnectionOn_form_of_forall (hc : 0 < c) (hσ : 0 ≤ σ) (hσ' : σ' ≤ ρ)
    (hA : ∀ w ∈ tubeDomain σ σ', F.forms.IsSmoothAt A (U.map w) ∧
      ∀ i, (A (U.map w) i).re = 0 ∧ ∀ j, F.curvature A i j (U.map w) = 0) :
    IsConnectionOn (U.form F A) (tubePoint ⁻¹' tubeDomain σ σ') ∧
      ∀ x ∈ tubePoint ⁻¹' tubeDomain σ σ', ∀ w w', formCurvature (U.form F A) x w w' = 0 := by
  have hD {w : ℝ × EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tubeDomain σ σ') :
      w ∈ tubeDomain (-1) ρ := ⟨by linarith [hw.1], hw.2.trans_le hσ'⟩
  have h (x) (hx : x ∈ tubePoint ⁻¹' tubeDomain σ σ') : ∃ A', F.IsConnection A' ∧
      A' =ᶠ[𝓝 (U.map (tubePoint x))] A ∧ U.form F A =ᶠ[𝓝 x] U.form F A' := by
    obtain ⟨A', hA', h1⟩ := F.exists_isConnection_eventuallyEq (A := A)
      (x := U.map (tubePoint x)) (by
        rw [← U.map_nhds hc.ne' (hD hx), eventually_map]
        filter_upwards [(isOpen_tubeDomain σ σ').mem_nhds hx] with w hw
        exact ⟨(hA w hw).1, fun i => ((hA w hw).2 i).1⟩)
    refine ⟨A', hA', h1, ?_⟩
    filter_upwards [(U.contMDiffAt_map_tubePoint (hD hx)).continuousAt.eventually h1] with y hy
    simp only [form, hy]
  refine ⟨⟨fun x hx => ?_, fun x w hx => ?_⟩, fun x hx w w' => ?_⟩
  · obtain ⟨A', hA', -, h2⟩ := h x hx
    exact (((U.isConnectionOn_form hA').contDiffOn.contDiffAt ((isOpen_preimage_tubeDomain _
      _).mem_nhds (hD hx))).congr_of_eventuallyEq h2).contDiffWithinAt
  · obtain ⟨A', hA', -, h2⟩ := h x hx
    rw [h2.eq_of_nhds]
    exact (U.isConnectionOn_form hA').re x w (hD hx)
  · obtain ⟨A', hA', h1, h2⟩ := h x hx
    have h3 : curvatureSq (U.form F A') x = 0 := by
      have h4 : F.energyDensity A' (U.map (tubePoint x)) = 0 := by
        simpa [QuaternionBundle.curvature_congr h1, ((hA _ hx).2 _).2] using
          F.two_mul_energyDensity A' (U.map (tubePoint x))
      rw [U.curvatureSq_form hA' (hD hx), h4, mul_zero]
    have h4 (i j) : formCurvature (U.form F A') x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) = 0 := by
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        sq_nonneg _).1 h3 i (Finset.mem_univ i)
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h5 j
        (Finset.mem_univ j)
      simpa using h6
    have h5 (w) (j) : formCurvature (U.form F A') x w (EuclideanSpace.single j 1) = 0 := by
      have := norm_formCurvature_le (C := 0) (fun i => (norm_eq_zero.2 (h4 i j)).le) w
      simpa using this
    have h6 := norm_formCurvature_le (A := U.form F A') (y := x) (w := w) (C := 0)
      (fun j => by rw [formCurvature_swap, norm_neg, h5, norm_zero]) w'
    rw [ThinCircle.formCurvature_congr h2, formCurvature_swap, neg_eq_zero]
    simpa using h6

/-- A flat connection on a tube without its axis has a parallel frame in the coordinates.  The
period multiplies it by a constant which is conjugate to the holonomy. -/
theorem exists_isFrameAlong_form (hc : 0 < c) (hσ : 0 ≤ σ) (hσ' : σ' ≤ ρ)
    (hA : ∀ w ∈ tubeDomain σ σ', F.forms.IsSmoothAt A (U.map w) ∧
      ∀ i, (A (U.map w) i).re = 0 ∧ ∀ j, F.curvature A i j (U.map w) = 0)
    (hv : v ∈ tubeDomain σ σ') : ∃ g p,
      IsFrameAlong (.id ℝ _) (U.form F A) (tubePoint ⁻¹' tubeDomain σ σ') g ∧ ‖p‖ = 1 ∧
        p.re = (U.holonomy F A (U.map v)).re ∧
          ∀ x ∈ tubePoint ⁻¹' tubeDomain σ σ', g (x + EuclideanSpace.single 0 ℓ) = g x * p := by
  have hD {w : ℝ × EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tubeDomain σ σ') :
      w ∈ tubeDomain (-1) ρ := ⟨by linarith [hw.1], hw.2.trans_le hσ'⟩
  obtain ⟨hα, hflat⟩ := isConnectionOn_form_of_forall hc hσ hσ' hA
  have hW := isOpen_preimage_tubeDomain σ σ'
  have := simplyConnectedSpace_preimage_tubeDomain hσ (hv.1.trans hv.2)
  obtain ⟨g, hg⟩ := exists_isFrameAlong_of_simplyConnectedSpace hα hW hflat
  have hadd (x) (hx : x ∈ tubePoint ⁻¹' tubeDomain σ σ') (s : ℝ) :
      x + EuclideanSpace.single 0 s ∈ tubePoint ⁻¹' tubeDomain σ σ' := by
    rw [mem_preimage, tubePoint_add_single]
    exact hx
  have hd (x) (hx : x ∈ tubePoint ⁻¹' tubeDomain σ σ') : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hg.contDiffOn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hg' : IsFrameAlong (.id ℝ _) (U.form F A) (tubePoint ⁻¹' tubeDomain σ σ')
      fun x => g (x + EuclideanSpace.single 0 ℓ) := by
    refine ⟨hg.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx => hadd x hx ℓ,
      fun x hx => hg.norm_eq_one _ (hadd x hx ℓ), fun x w hx => ?_⟩
    rw [fderiv_comp_add_right, hg.fderiv_eq _ w (hadd x hx ℓ), U.form_add_period (hD hx)]
  set x₀ := tubeEquiv.symm v
  have hx₀ : x₀ ∈ tubePoint ⁻¹' tubeDomain σ σ' := by
    rwa [mem_preimage, tubePoint_tubeEquiv_symm]
  have h1 (x) (hx : x ∈ tubePoint ⁻¹' tubeDomain σ σ') : g (x + EuclideanSpace.single 0 ℓ) =
      g x * (star (g x₀) * g (x₀ + EuclideanSpace.single 0 ℓ)) := by
    have h := hg.eq_mul_of_isPreconnected hα hW hg' hW
      (isPreconnected_iff_preconnectedSpace.2 inferInstance) (x := 0)
      (fun s hs => by simpa using hs) hx₀ hx
    simpa using h
  refine ⟨g, _, hg, ?_, ?_, h1⟩
  · rw [norm_mul, norm_star, hg.norm_eq_one _ hx₀, hg.norm_eq_one _ (hadd x₀ hx₀ ℓ), one_mul]
  · -- the frame along the circle
    rw [U.holonomy_map (hD hv)]
    have h2 : IsImaginaryPath (F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2)) := by
      refine ⟨?_, fun s => ?_⟩
      · rw [funext (alongCurve_eq_form (F := F) (A := A) (hD hv))]
        exact (hα.contDiffOn.continuousOn.comp_continuous (continuous_iff_continuousAt.2 fun s =>
          (hasDerivAt_add_single x₀ s).continuousAt) (hadd x₀ hx₀)).clm_apply continuous_const
      · rw [alongCurve_eq_form (hD hv)]
        exact hα.re _ _ (hadd x₀ hx₀ s)
    have h3 := h2.eq_transport_mul (u := fun s => g (x₀ + EuclideanSpace.single 0 s)) (fun s => by
      refine ((hd _ (hadd x₀ hx₀ s)).comp_hasDerivAt s (hasDerivAt_add_single x₀ s)).congr_deriv ?_
      rw [alongCurve_eq_form (hD hv)]
      exact hg.fderiv_eq _ _ (hadd x₀ hx₀ s)) ℓ
    have h4 : EuclideanSpace.single (0 : Fin 4) (0 : ℝ) = 0 := by simp
    simp only [h4, add_zero] at h3
    rw [h3, re_mul_comm, mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
      hg.norm_eq_one _ hx₀]
    simp

/-- **Flat connections on a tube without its axis** are gauge equivalent if their holonomies around
one circle have the same real part. -/
theorem isGaugeEquivalentOn_of_re_holonomy_eq (hℓ : 0 < ℓ) (hc : 0 < c) (hσ : 0 ≤ σ) (hσ' : σ' ≤ ρ)
    (hA : ∀ w ∈ tubeDomain σ σ', F.forms.IsSmoothAt A (U.map w) ∧
      ∀ i, (A (U.map w) i).re = 0 ∧ ∀ j, F.curvature A i j (U.map w) = 0)
    (hB : ∀ w ∈ tubeDomain σ σ', F.forms.IsSmoothAt B (U.map w) ∧
      ∀ i, (B (U.map w) i).re = 0 ∧ ∀ j, F.curvature B i j (U.map w) = 0)
    (hv : v ∈ tubeDomain σ σ')
    (h : (U.holonomy F A (U.map v)).re = (U.holonomy F B (U.map v)).re) :
    F.IsGaugeEquivalentOn (U.map '' tubeDomain σ σ') A B := by
  have hD {w : ℝ × EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tubeDomain σ σ') :
      w ∈ tubeDomain (-1) ρ := ⟨by linarith [hw.1], hw.2.trans_le hσ'⟩
  have hW := isOpen_preimage_tubeDomain σ σ'
  obtain ⟨g, p, hg, hp, hpA, hgp⟩ := exists_isFrameAlong_form hc hσ hσ' hA hv
  obtain ⟨g', p', hg', hp', hpB, hgp'⟩ := exists_isFrameAlong_form hc hσ hσ' hB hv
  -- the periods are conjugate
  obtain ⟨q, hq, hqp⟩ : ∃ q, ‖q‖ = 1 ∧ q * p' = p * q := by
    obtain ⟨q, hq, h1⟩ := Quaternion.exists_mul_eq_mul_of_re_eq (hpB.trans (h.symm.trans hpA.symm))
      (by simp [Quaternion.normSq_eq_norm_mul_self, hp, hp'])
    exact ⟨‖q‖⁻¹ • q, by simp [norm_smul, hq], by rw [smul_mul_assoc, mul_smul_comm, h1]⟩
  set u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] := fun x => g x * q * star (g' x)
  have hu : IsIntertwiner (U.form F A) (U.form F B) (tubePoint ⁻¹' tubeDomain σ σ') u :=
    (hg.mul_const hW hq).isIntertwiner hW hg' fun x hx w =>
      (isConnectionOn_form_of_forall hc hσ hσ' hB).1.re x w hx
  have hu1 (x) (hx : x ∈ tubePoint ⁻¹' tubeDomain σ σ') : ‖u x‖ = 1 := by
    simp only [u, norm_mul, norm_star, hg.norm_eq_one x hx, hg'.norm_eq_one x hx, hq, mul_one]
  have hup (x) (hx : x ∈ tubePoint ⁻¹' tubeDomain σ σ') :
      u (x + EuclideanSpace.single 0 ℓ) = u x := by
    have h1 : p' * star p' = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp']
      simp
    simp only [u, hgp x hx, hgp' x hx, star_mul]
    rw [mul_assoc (g x), ← hqp, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc p', h1, one_mul]
  -- the section
  let w (y : M) : ℍ[ℝ] := (F.turn U.gauge y).symm (u (tubeEquiv.symm (U.coord y)))
  have hw (x) (hx : x ∈ tubePoint ⁻¹' tubeDomain σ σ') :
      F.read U.gauge w (U.map (tubePoint x)) = u x := by
    obtain ⟨-, -, h2, n, h1⟩ := U.coord_map (hD hx)
    refine ((F.turn U.gauge _).apply_symm_apply _).trans ?_
    have h3 : Function.Periodic (fun s => u (tubeEquiv.symm (s, (tubePoint x).2))) ℓ := fun s =>
      (congrArg u (tubeEquiv_symm_add (s, (tubePoint x).2) ℓ)).trans
        (hup _ (by rw [mem_preimage, tubePoint_tubeEquiv_symm]; exact hx))
    have h4 : U.coord (U.map (tubePoint x)) = ((tubePoint x).1 + n * ℓ, (tubePoint x).2) :=
      Prod.ext h1 h2
    rw [h4]
    exact (h3.int_mul n _).trans (congrArg u (tubeEquiv.symm_apply_apply x))
  have hw' (x) (hx : x ∈ tubePoint ⁻¹' tubeDomain σ σ') :
      (fun y => F.read U.gauge w (U.map (tubePoint y))) =ᶠ[𝓝 x] u := by
    filter_upwards [hW.mem_nhds hx] with y hy using hw y hy
  have hws (x) (hx : x ∈ tubePoint ⁻¹' tubeDomain σ σ') :
      F.IsSmoothAt w (U.map (tubePoint x)) ∧ ‖w (U.map (tubePoint x))‖ = 1 := by
    refine ⟨(MetricBundle.isSmoothAt_iff (U.map_mem (hD hx))).2
      (U.contMDiffAt_of_comp_map hℓ (hD hx) ?_), ?_⟩
    · have h1 : ContDiffAt ℝ ∞ u (tubeEquiv.symm (tubePoint x)) := by
        rw [← tubeEquiv_apply, tubeEquiv.symm_apply_apply]
        exact hu.contDiffOn.contDiffAt (hW.mem_nhds hx)
      refine (h1.comp (tubePoint x) tubeEquiv.symm.contDiff.contDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_tubeDomain σ σ').mem_nhds hx] with v hv
      have h2 := hw (tubeEquiv.symm v) (by rwa [mem_preimage, tubePoint_tubeEquiv_symm])
      rwa [tubePoint_tubeEquiv_symm] at h2
    · exact ((F.turn U.gauge _).norm_map _).symm.trans ((congrArg norm (hw x hx)).trans (hu1 x hx))
  have hx (y) (hy : y ∈ U.map '' tubeDomain σ σ') :
      ∃ x ∈ tubePoint ⁻¹' tubeDomain σ σ', U.map (tubePoint x) = y := by
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨tubeEquiv.symm v, by rwa [mem_preimage, tubePoint_tubeEquiv_symm],
      by rw [tubePoint_tubeEquiv_symm]⟩
  refine ⟨w, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hx y hy
    exact hws x hx
  · obtain ⟨x, hx, rfl⟩ := hx y hy
    have h1 : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1 x hx])
    refine U.apply_eq_of_form_eq (F := F) hc.ne' (hD hx) ?_
    rw [U.form_gaugeTransform (hD hx) (hws x hx).1 (norm_ne_zero_iff.1 (by simp [(hws x hx).2])),
      ← hu.gaugeForm_eq hx h1, gaugeForm, gaugeForm, (hw' x hx).fderiv_eq, (hw' x hx).eq_of_nhds]

end FlatTube

end FurtherProofs.InstantonKnot
