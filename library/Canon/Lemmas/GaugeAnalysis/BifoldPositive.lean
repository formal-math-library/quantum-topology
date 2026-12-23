/-
Atlases with positive charts at the regular points preserve orientation, also at the singular points.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Manifold.ChartFrame
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.GaugeAnalysis.BifoldCone
import Canon.Lemmas.GaugeAnalysis.WebCompactForm

/-!
# Changes of charts at singular points

The points without a zero coordinate are free and dense, so the regular points are dense in each
chart.  A change of charts followed by one back is, near a regular point, a sign change, hence its
derivative is one at every point, and the Jacobian of a change of charts is invertible also at a
singular point.  For a positive atlas it is positive at regular points, so at all of them.

## Main results

* `GaugeAnalysis.mem_closure_isFree`: the free points are dense in open sets.
* `GaugeAnalysis.det_fderiv_lift_ne_zero`: changes of charts have invertible derivatives everywhere.
* `GaugeAnalysis.isOriented_of_frameSign`: an atlas whose charts are positive at the regular points
  is oriented.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Module

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ}

/-- A point without a zero coordinate is fixed by no sign change but the identity. -/
theorem isFree_of_forall_ne_zero {T : Finset (Fin n)} {x : Coord n} (hx : ∀ k, x k ≠ 0) :
    IsFree T x := by
  intro s _ hfix
  funext k
  have h : ((s k : ℤ) : ℝ) * x k = x k := congrArg (fun v : Coord n => v k) hfix
  rcases Int.units_eq_one_or (s k) with h1 | h1
  · exact h1
  · rw [h1] at h
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
    exact absurd (by linarith : x k = 0) (hx k)

/-- The free points of a set of axes are dense in every open set. -/
theorem mem_closure_isFree {T : Finset (Fin n)} {U : Set (Coord n)} (hU : IsOpen U) {x : Coord n}
    (hx : x ∈ U) : x ∈ closure (U ∩ {y | IsFree T y}) := by
  let v : Coord n := WithLp.toLp 2 fun _ => (1 : ℝ)
  have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • v ∈ U :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using hx)))
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ k, x k + t ≠ 0 := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : x k = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [hk] using ht
    · exact ((continuous_const.add continuous_id).continuousAt.eventually_ne
        (by simpa using hk)).filter_mono nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) :=
    (hc.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [h1, h2] with t ht hne
  exact ⟨ht, isFree_of_forall_ne_zero fun k => by simpa [v] using hne k⟩

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A map of an open set of a chart into the chart over the identity has the derivative of a sign
change at every point. -/
theorem exists_fderiv_eq_signMap {i : A.Index} {W : Set (Coord n)} {φ : Coord n → Coord n}
    (hW : IsOpen W) (hWd : W ⊆ A.domain i) (hφ : ContDiffOn ℝ ∞ φ W)
    (hmaps : MapsTo φ W (A.domain i)) (hover : ∀ r ∈ W, A.chart i (φ r) = A.chart i r)
    {x : Coord n} (hx : x ∈ W) :
    ∃ s, fderiv ℝ φ x = BifoldCone.signMap s := by
  have hfree : ∀ r ∈ W, IsFree (A.axes i) r → ∃ s, fderiv ℝ φ r = BifoldCone.signMap s := by
    intro r hr hf
    obtain ⟨s, hs, hsr⟩ :=
      (A.chart_eq_iff i r (hWd hr) _ (hmaps hr)).1 (hover r hr).symm
    refine ⟨s, ?_⟩
    have hne : ∀ᶠ r' in 𝓝 r, ∀ t : Fin n → ℤˣ, t ∈ signGroup (A.axes i) → t ≠ s →
        φ r' ≠ signAct t r' := by
      refine eventually_all.2 fun t => ?_
      by_cases ht : t ∈ signGroup (A.axes i) ∧ t ≠ s
      · have hcont : ContinuousAt (fun r' => φ r' - signAct t r') r := by
          refine (hφ.continuousOn.continuousAt (hW.mem_nhds hr)).sub ?_
          rw [← BifoldCone.coe_signMap]
          exact (BifoldCone.signMap t).continuous.continuousAt
        have : φ r - signAct t r ≠ 0 := fun h => ht.2
          (eq_of_signAct_eq hs ht.1 hf ((sub_eq_zero.1 h).symm.trans hsr))
        filter_upwards [hcont.eventually_ne this] with r' h' _ _ h0
        exact h' (sub_eq_zero.2 h0)
      · exact Eventually.of_forall fun r' h1 h2 => absurd ⟨h1, h2⟩ ht
    have heq : φ =ᶠ[𝓝 r] BifoldCone.signMap s := by
      filter_upwards [hne, hW.mem_nhds hr] with r' hr' hW'
      obtain ⟨t, ht, htr⟩ :=
        (A.chart_eq_iff i r' (hWd hW') _ (hmaps hW')).1 (hover r' hW').symm
      rw [BifoldCone.coe_signMap]
      by_cases h : t = s
      · exact h ▸ htr
      · exact absurd htr (hr' t ht h)
    rw [heq.fderiv_eq, ContinuousLinearMap.fderiv]
  have hcl : fderiv ℝ φ x ∈
      closure (range (BifoldCone.signMap : (Fin n → ℤˣ) → _)) := by
    refine closure_mono ?_ (ContinuousWithinAt.mem_closure_image
      ((hφ.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt
        (hW.mem_nhds hx)).continuousWithinAt (mem_closure_isFree (T := A.axes i) hW hx))
    rintro _ ⟨r, ⟨hr, hf⟩, rfl⟩
    obtain ⟨s, hs⟩ := hfree r hr hf
    exact ⟨s, hs.symm⟩
  rw [(finite_range _).isClosed.closure_eq] at hcl
  obtain ⟨s, hs⟩ := hcl
  exact ⟨s, hs.symm⟩

/-- A change of charts has an invertible derivative at every point, singular or not. -/
theorem det_fderiv_lift_ne_zero {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : A.IsLift i j U ψ) {x : Coord n} (hx : x ∈ U) :
    LinearMap.det (fderiv ℝ ψ x : Coord n →ₗ[ℝ] Coord n) ≠ 0 := by
  obtain ⟨hU, hUd, hmaps, hψ, hover⟩ := h
  obtain ⟨V, θ, hV, hyV, -, hθx, hθmaps, hθ, hθover⟩ :=
    A.exists_lift j i (ψ x) (hmaps hx) x (hUd hx) (hover x hx)
  have hW : IsOpen (U ∩ ψ ⁻¹' V) := hψ.continuousOn.isOpen_inter_preimage hU hV
  have hxW : x ∈ U ∩ ψ ⁻¹' V := ⟨hx, hyV⟩
  obtain ⟨s, hs⟩ := exists_fderiv_eq_signMap (A := A) (φ := θ ∘ ψ) hW (fun r hr => hUd hr.1)
    (hθ.comp (hψ.mono inter_subset_left) fun r hr => hr.2)
    (fun r hr => hθmaps hr.2)
    (fun r hr => by rw [Function.comp_apply, hθover _ hr.2, hover r hr.1]) hxW
  rw [fderiv_comp x ((hθ.contDiffAt (hV.mem_nhds hyV)).differentiableAt (by simp))
    ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))] at hs
  intro h0
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0
  refine LinearMap.ker_eq_bot'.2 fun v hv => ?_
  have h1 : BifoldCone.signMap s v = 0 := by
    rw [← hs, ContinuousLinearMap.comp_apply, show fderiv ℝ ψ x v = 0 from hv, map_zero]
  rw [BifoldCone.coe_signMap] at h1
  ext k
  have h2 : ((s k : ℤ) : ℝ) * v k = 0 := congrArg (fun w : Coord n => w k) h1
  exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast (s k).ne_zero)

end Lift

section Positive

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] {K : Set Y}
  {o : Manifold.Orientation I Y} {A : BifoldAtlas 3 I Y K}
  (hA : ∀ i x, A.IsRegularPoint i x →
    Manifold.frameSign (o.toFun (A.chart i x)) (fun k => mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ))) = 1)

include hA

/-- At a regular point a change of charts between positive charts has positive determinant. -/
theorem det_fderiv_lift_pos_of_frameSign {i j : A.Index}
    {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3} (h : A.IsLift i j U ψ) {r : Coord 3}
    (hr : r ∈ U) (hreg : A.IsRegularPoint i r) :
    0 < LinearMap.det (fderiv ℝ ψ r : Coord 3 →ₗ[ℝ] Coord 3) := by
  have hJ := det_fderiv_lift_ne_zero h hr
  have hreg' : A.IsRegularPoint j (ψ r) := by
    refine ⟨h.2.2.1 hr, ?_⟩
    have h1 : A.chart i r ∉ K := fun hK => (A.chart_mem_iff i r hreg.1).1 hK hreg.2
    rw [← h.2.2.2.2 r hr] at h1
    exact not_not.1 fun hn => h1 ((A.chart_mem_iff j _ (h.2.2.1 hr)).2 hn)
  have hev : A.chart i =ᶠ[𝓝 r] A.chart j ∘ ψ := by
    filter_upwards [h.1.mem_nhds hr] with q hq
    exact (h.2.2.2.2 q hq).symm
  have hc : MDifferentiableAt 𝓘(ℝ, Coord 3) I (A.chart j) (ψ r) :=
    (A.contMDiffAt_chart j _ hreg'.1 hreg'.2).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ ψ r :=
    (h.2.2.2.1.contDiffAt (h.1.mem_nhds hr)).differentiableAt (by simp)
  let L : Coord 3 →ₗ[ℝ] TangentSpace I (A.chart j (ψ r)) :=
    { toFun := fun v => mfderiv 𝓘(ℝ, Coord 3) I (A.chart j) (ψ r) v
      map_add' := map_add _
      map_smul' := map_smul _ }
  let D : Coord 3 ≃ₗ[ℝ] TangentSpace I (A.chart j (ψ r)) :=
    LinearEquiv.ofBijective L (A.bijective_mfderiv j _ hreg'.1 hreg'.2)
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (Coord 3) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex e.symm
  have hb : ∀ k, b k =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := fun k => by
    simp [b, e]
  have h2 : Manifold.frameSign (o.toFun (A.chart j (ψ r))) (⇑D ∘ ⇑b) = 1 := by
    rw [← hA j (ψ r) hreg']
    congr 1
    funext k
    simp only [Function.comp_apply, hb]
    rfl
  have h1 : Manifold.frameSign (o.toFun (A.chart j (ψ r)))
      (⇑D ∘ (⇑(fderiv ℝ ψ r : Coord 3 →ₗ[ℝ] Coord 3) ∘ ⇑b)) = 1 := by
    rw [← hA i r hreg, h.2.2.2.2 r hr]
    congr 1
    funext k
    simp only [Function.comp_apply, hb]
    rw [hev.mfderiv_eq, mfderiv_comp r hc hd.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  have key : ∀ v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → Coord 3,
      Manifold.frameSign (o.toFun (A.chart j (ψ r))) (⇑D ∘ v) =
        Manifold.frameSign (_root_.Orientation.map _ D.symm (o.toFun (A.chart j (ψ r)))) v :=
    fun v => by
      conv_lhs => rw [← Manifold.frameSign_map D.symm]
      congr 1
      funext k
      simp
  rw [key] at h1 h2
  rw [Manifold.frameSign_comp_basis _ _ _ hJ, h2, mul_one] at h1
  rcases lt_or_gt_of_ne hJ with hneg | hpos
  · rw [sign_neg hneg] at h1
    norm_num at h1
  · exact hpos

/-- An atlas with positive charts preserves orientation at every point of every change of
charts, singular points included. -/
theorem isOriented_of_frameSign : A.IsOriented := by
  intro i j U ψ h x hx
  rw [det_jacobian_eq_det_fderiv]
  refine lt_of_le_of_ne ?_ (det_fderiv_lift_ne_zero h hx).symm
  have hdet : ContinuousAt
      (fun r => LinearMap.det (fderiv ℝ ψ r : Coord 3 →ₗ[ℝ] Coord 3)) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      ((h.2.2.2.1.continuousOn_fderiv_of_isOpen h.1 (by simp)).continuousAt (h.1.mem_nhds hx))
  have hcl := hdet.continuousWithinAt.mem_closure_image (mem_closure_isFree (T := A.axes i) h.1 hx)
  refine (isClosed_Ici (a := (0 : ℝ))).closure_subset_iff.2 ?_ hcl
  rintro _ ⟨r, ⟨hr, hf⟩, rfl⟩
  exact (det_fderiv_lift_pos_of_frameSign hA h hr ⟨h.2.1 hr, hf⟩).le

end Positive

end GaugeAnalysis

end
