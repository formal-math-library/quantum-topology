/-
Frames along subsets read in a chart family, at the points over them.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.TRI.TriangleEndDerivative

/-!
# Edge fields

Where a chart family lies on a subset with a frame, that frame read through the inverse of the
fibre derivative is a field that carries `i` to the multiplication by `i` read in the family.  It
is smooth where the frame extends, and where the real vectors go to the subset it preserves them,
so that they are totally real for that multiplication.

## Main definitions

* `FloerTheory.RectangleSigns.edgeField`: the frame read in the chart family.

## Main results

* `FloerTheory.RectangleSigns.contDiffOn_edgeField`: smoothness.
* `FloerTheory.RectangleSigns.edgeField_real_iff`, `FloerTheory.RectangleSigns.isUnit_edgeMap_of_real`:
  the real vectors.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {T : Set X}
  {frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}

/-- The frame at the point of the family, read through the fibre derivative. -/
def edgeField (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (frame : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (q : (ℝ × ℝ) × (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (fibreDeriv Φ q) * (frame (Φ q)).restrictScalars ℝ

/-- The fibre derivative carries the field to the frame; the field is invertible and carries `i`
to the multiplication read in the family. -/
theorem edgeField_spec {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : (fibreDeriv Φ q).IsInvertible)
    (hb : Function.Bijective (frame (Φ q))) :
    fibreDeriv Φ q * edgeField Φ frame q = (frame (Φ q)).restrictScalars ℝ ∧
      IsUnit (edgeField Φ frame q) ∧
      edgeField Φ frame q * Gauge.mulI d = chartI Φ q * edgeField Φ frame q := by
  have hu := isUnit_of_isInvertible hq
  have e : fibreDeriv Φ q * edgeField Φ frame q = (frame (Φ q)).restrictScalars ℝ := by
    rw [edgeField, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
  refine ⟨e, hu.ringInverse.mul (ContinuousLinearMap.isUnit_iff_bijective.2 hb),
    hu.mul_left_cancel ?_⟩
  rw [← mul_assoc, e, ← mul_assoc, (fibreDeriv_mul_chartI hq).1, mul_assoc, e]
  exact ContinuousLinearMap.ext fun w => map_smul (frame (Φ q)) Complex.I w

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The field is smooth** along smooth families of points over the subset. -/
theorem contDiffOn_edgeField (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible) (hf : ExtendsLocallyAlong T frame)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {γ : E → (ℝ × ℝ) × (Fin d → ℂ)} (hγ : ContDiffOn ℝ ∞ γ U) (hγV : MapsTo γ U V)
    (hγT : ∀ a ∈ U, Φ (γ a) ∈ T) : ContDiffOn ℝ ∞ (fun a => edgeField Φ frame (γ a)) U := by
  intro a ha
  obtain ⟨O, hO, hwO, hOs, f, hfs, hfF⟩ := hf (Φ (γ a)) (hγT a ha)
  set ew := extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (γ a)) with hew
  set U' := V ∩ Φ ⁻¹' O with hU'
  have hU'o : IsOpen U' := hΦ.continuousOn.isOpen_inter_preimage hV hO
  have hchart : O ⊆ (chartAt (Fin d → ℂ) (Φ (γ a))).source := by
    rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
  have hg : ContDiffOn ℝ ∞ (ew ∘ Φ) U' :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (hΦ.mono inter_subset_left) fun q hq => hchart hq.2)
  set A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    (fderiv ℝ (ew ∘ Φ) q).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) with hA
  have hAe : ∀ q ∈ U', A q = chartDeriv (Φ (γ a)) (Φ q) * fibreDeriv Φ q := fun q hq =>
    ContinuousLinearMap.ext fun w =>
      fderiv_extChartAt_comp (mdifferentiableAt_of_contMDiffOn hV hΦ hq.1) (hchart hq.2) _
  have hAu : ∀ q ∈ U', IsUnit (A q) := fun q hq => by
    rw [hAe q hq]
    exact (isUnit_chartDeriv (hOs hq.2)).mul (isUnit_of_isInvertible (hinv q hq.1))
  have himg : ew '' O ∈ 𝓝 (ew (Φ (γ a))) := by
    refine Filter.mem_of_superset (((chartAt (Fin d → ℂ) (Φ (γ a))).isOpen_image_of_subset_source
      hO hchart).mem_nhds (mem_image_of_mem _ hwO)) ?_
    simp [hew]
  have hF : ContDiffAt ℝ ∞ (fun q => Ring.inverse (A q) * f (ew (Φ q))) (γ a) := by
    have hq : γ a ∈ U' := ⟨hγV ha, hwO⟩
    have hAs : ContDiffAt ℝ ∞ A (γ a) :=
      ((hg.fderiv_of_isOpen hU'o le_rfl).clm_comp contDiffOn_const).contDiffAt (hU'o.mem_nhds hq)
    obtain ⟨u, hu⟩ := hAu _ hq
    have hi := contDiffAt_ringInverse ℝ u (n := ∞)
    rw [hu] at hi
    exact (hi.comp (γ a) hAs).mul
      ((hfs.contDiffAt himg).comp (γ a) (hg.contDiffAt (hU'o.mem_nhds hq)))
  refine (hF.comp_contDiffWithinAt a (hγ a ha)).congr_of_eventuallyEq_of_mem ?_ ha
  filter_upwards [self_mem_nhdsWithin, (hγ a ha).continuousWithinAt.preimage_mem_nhdsWithin
    (hU'o.mem_nhds ⟨hγV ha, hwO⟩)] with b hb hbU
  have hDu := isUnit_chartDeriv (hOs hbU.2)
  obtain ⟨u, hu⟩ := hDu
  obtain ⟨w, hw⟩ := isUnit_of_isInvertible (hinv _ hbU.1)
  simp only [Function.comp_apply, edgeField, hAe _ hbU, ← hu, ← hw, ← Units.val_mul,
    Ring.inverse_unit, mul_inv_rev]
  rw [← hfF _ ⟨hγT b hb, hbU.2⟩, ← hu, Units.val_mul, mul_assoc]
  congr 1
  exact (Units.inv_mul_cancel_left u _).symm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The field preserves the real vectors** at a real point over which they go to the subset. -/
theorem edgeField_real_iff {p : ℝ × ℝ} {v : Fin d → ℂ} {ρ : ℝ}
    (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hsub : ∀ u ∈ ball (0 : Fin d → ℂ) ρ, (p, u) ∈ V)
    (hinv : (fibreDeriv Φ (p, v)).IsInvertible) (hv : ‖v‖ < ρ) (hvr : ∀ k, (v k).im = 0)
    (hedge : ∀ u ∈ ball (0 : Fin d → ℂ) ρ, u ∈ realVectors d → Φ (p, u) ∈ T)
    (hb : Function.Bijective (frame (Φ (p, v))))
    (himg : frame (Φ (p, v)) '' realVectors d = tangentVectors T (Φ (p, v))) (u : Fin d → ℂ) :
    (∀ k, (edgeField Φ frame (p, v) u k).im = 0) ↔ ∀ k, (u k).im = 0 := by
  obtain ⟨hE, hEu, -⟩ := edgeField_spec hinv hb
  -- the fibre derivative sends real vectors to the frame of real vectors
  have hsubT : ∀ z ∈ realVectors d, ∃ z' ∈ realVectors d,
      edgeField Φ frame (p, v) z' = z := fun z hz => by
    have hmem : fibreDeriv Φ (p, v) z ∈ tangentVectors T (Φ (p, v)) := by
      obtain ⟨e, he, hev⟩ : ∃ e : ℝ, 0 < e ∧ ‖v‖ + e * ‖z‖ < ρ := by
        refine ⟨(ρ - ‖v‖) / (2 * (‖z‖ + 1)), div_pos (sub_pos.2 hv) (by positivity), ?_⟩
        have h2 : (ρ - ‖v‖) / (2 * (‖z‖ + 1)) * ‖z‖ ≤ (ρ - ‖v‖) / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [sub_pos.2 hv]
        linarith
      set γ : ℝ → Fin d → ℂ := fun t => v + (e * Real.sin (t / e)) • z with hγ
      have hball : ∀ t, γ t ∈ ball (0 : Fin d → ℂ) ρ := fun t => by
        refine mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hev))
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos he]
        gcongr
        exact mul_le_of_le_one_right he.le (Real.abs_sin_le_one _)
      have hγs : ContDiff ℝ ∞ γ := contDiff_const.add
        ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const e))).smul
          contDiff_const)
      have hγ0 : γ 0 = v := by simp [hγ]
      have hγ' : HasDerivAt γ z 0 := by
        have hs : HasDerivAt (fun t : ℝ => e * Real.sin (t / e)) 1 0 := by
          simpa [he.ne'] using (((hasDerivAt_id (0 : ℝ)).div_const e).sin).const_mul e
        exact ((hs.smul_const z).const_add v).congr_deriv (one_smul ℝ z)
      refine ⟨fun t => Φ (p, γ t), hΦ.comp_contMDiff (contDiff_const.prodMk hγs).contMDiff
        fun t => hsub _ (hball t), ?_, congrArg (fun u => Φ (p, u)) hγ0, ?_⟩
      · rintro _ ⟨t, rfl⟩
        exact hedge _ (hball t) fun k => by
          simp only [hγ, Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, hvr k,
            hz k, smul_zero, add_zero]
      · obtain ⟨hd1, hd2⟩ := flatDeriv_slice
          (mdifferentiableAt_of_contMDiffOn hV hΦ (hsub v (mem_ball_zero_iff.2 hv)))
        rw [← hγ0] at hd1
        have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Fin d → ℂ)) (I'' := 𝓘(ℝ, Fin d → ℂ))
          (0 : ℝ) hd1 hγ'.differentiableAt.mdifferentiableAt
        rw [mfderiv_eq_fderiv, hγ'.hasFDerivAt.fderiv] at hc
        refine (ContinuousLinearMap.ext_iff.1 hc (1 : ℝ)).trans ?_
        show flatDeriv (E := Fin d → ℂ) (fun u => Φ (p, u)) (γ 0) ((1 : ℝ) • z) = _
        rw [one_smul, hγ0, hd2]
    rw [← himg] at hmem
    obtain ⟨z', hz', hze⟩ := hmem
    exact ⟨z', hz', hinv.bijective.1 ((DFunLike.congr_fun hE z').trans hze)⟩
  -- an injective map of the real vectors onto themselves
  set L : CR.realSubspace d →ₗ[ℝ] (Fin d → ℂ) :=
    (Ring.inverse (edgeField Φ frame (p, v))).toLinearMap.comp (CR.realSubspace d).subtype
  have hL : ∀ z, L z ∈ CR.realSubspace d := fun z => by
    obtain ⟨z', hz', hze⟩ := hsubT z z.2
    show Ring.inverse (edgeField Φ frame (p, v)) (z : Fin d → ℂ) ∈ CR.realSubspace d
    rw [← hze, show Ring.inverse (edgeField Φ frame (p, v)) (edgeField Φ frame (p, v) z') = z' from
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ hEu) z']
    exact hz'
  have hinj : Function.Injective (L.codRestrict _ hL) := fun a b hab => by
    have h1 : Ring.inverse (edgeField Φ frame (p, v)) (a : Fin d → ℂ) =
        Ring.inverse (edgeField Φ frame (p, v)) b := congrArg Subtype.val hab
    exact Subtype.ext ((ContinuousLinearMap.isUnit_iff_bijective.1 hEu.ringInverse).1 h1)
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · obtain ⟨z', hz', hze⟩ := hsubT _ hu
    rwa [← (ContinuousLinearMap.isUnit_iff_bijective.1 hEu).1 hze]
  · obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hinj ⟨u, hu⟩
    have h1 : Ring.inverse (edgeField Φ frame (p, v)) (z : Fin d → ℂ) = u := congrArg Subtype.val hz
    rw [← h1, show edgeField Φ frame (p, v)
      (Ring.inverse (edgeField Φ frame (p, v)) (z : Fin d → ℂ)) = z from
        DFunLike.congr_fun (Ring.mul_inverse_cancel _ hEu) _]
    exact z.2

/-- The real vectors are totally real for a structure to which a real frame carries `i`. -/
theorem isUnit_edgeMap_of_real {E J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hEu : IsUnit E)
    (hE : E * Gauge.mulI d = J * E) (hreal : ∀ u, (∀ k, (E u k).im = 0) ↔ ∀ k, (u k).im = 0) :
    IsUnit (Gauge.edgeMap J) := by
  refine Gauge.isUnit_of_injective fun w hw => ?_
  obtain ⟨a, ha⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hEu).2 (Gauge.realPart d w)
  obtain ⟨b, hb⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hEu).2 (Gauge.imagPart d w)
  have har := (hreal a).1 (by rw [ha]; intro k; simp)
  have hbr := (hreal b).1 (by rw [hb]; intro k; simp)
  have h0 : E (a + Complex.I • b) = 0 := by
    rw [map_add, ha, ← hw, Gauge.edgeMap, add_apply, ContinuousLinearMap.comp_apply, ← hb]
    congr 1
    exact DFunLike.congr_fun hE b
  have h1 := (ContinuousLinearMap.isUnit_iff_bijective.1 hEu).1 (h0.trans (map_zero E).symm)
  have ha0 : a = 0 := funext fun k => by
    have h2 := congrArg Complex.re (congrFun h1 k)
    exact Complex.ext (by simpa [hbr k] using h2) (har k)
  have hb0 : b = 0 := funext fun k => by
    have h2 := congrArg Complex.im (congrFun h1 k)
    exact Complex.ext (by simpa [har k] using h2) (hbr k)
  rw [ha0, map_zero] at ha
  rw [hb0, map_zero] at hb
  funext k
  exact Complex.ext (by simpa using congrArg Complex.re (congrFun ha.symm k))
    (by simpa using congrArg Complex.re (congrFun hb.symm k))

end FloerTheory.RectangleSigns

end
