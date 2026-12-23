/-
Contact forms near Lipschitz one-forms with a positive contact volume.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzForm
import Canon.Lemmas.FurtherProofs.TautFoliation.Mollify

/-!
# Smoothing Lipschitz contact forms

On a closed three-manifold a Lipschitz one-form `α` with `α ∧ dα` bounded from below by a positive
constant is close to a contact form.  The form is made smooth in one chart after the other.

## Main definitions

* `FurtherProofs.TautFoliation.IsLipschitzContact o β α`: the properties of `α` that are kept, the
  positivity of `α ∧ β` being one of them.

## Main results

* `FurtherProofs.TautFoliation.exists_isContactForm_of_isLipschitzAt`: the contact form.
-/

open Set Filter Module MeasureTheory Metric
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 frame IsPositiveAt)
open Manifold (formInChartB pullback)
open Manifold.LocalCohomology (chartForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- On Euclidean space a form reads as itself. -/
theorem formInChartB_space3 {k : ℕ} (z : Space3) (θ : Space3 → Space3 [⋀^Fin k]→L[ℝ] ℝ) :
    formInChartB (𝓡 3) (M := Space3) z θ = θ :=
  Manifold.formInChart_modelSpace (𝓡 3) z θ

/-- The forms on Euclidean space that are Lipschitz near a point. -/
theorem isLipschitzAt_space3_iff {z : Space3} {θ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} :
    IsLipschitzAt (M := Space3) θ z ↔ ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K θ U := by
  change (∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K (formInChartB (𝓡 3) (M := Space3) z θ) U) ↔ _
  rw [formInChartB_space3]

/-- The volume of a form on Euclidean space. -/
theorem volumeInChart_space3 (z : Space3) (θ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) :
    volumeInChart (M := Space3) z θ = fun w =>
      Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (θ w) (extDeriv θ w) := by
  funext w
  change Manifold.wedgeOneAt _ (formInChartB (𝓡 3) (M := Space3) z θ w)
    (extDeriv (formInChartB (𝓡 3) (M := Space3) z θ) w) = _
  rw [formInChartB_space3]

/-- The form with a given reading in a chart is a pull-back along the chart. -/
theorem chartForm_eq_pullback {k : ℕ} {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    (θ : Space3 → Space3 [⋀^Fin k]→L[ℝ] ℝ) :
    chartForm (𝓡 3) c θ x = pullback (𝓡 3) (𝓡 3) (N := Space3) (extChartAt (𝓡 3) c) θ x := by
  rw [extChartAt_source] at hx
  refine ContinuousAlternatingMap.ext fun v => Eq.trans ?_
    (Manifold.pullback_apply (I := 𝓡 3) (I' := 𝓡 3) (N := Space3) _ θ x v).symm
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hx]
  rfl

/-- The reading of a form in a chart is a pull-back along the inverse of the chart. -/
theorem formInChartB_eq_pullback {k : ℕ} {c : M} {z : Space3} (hz : z ∈ (extChartAt (𝓡 3) c).target)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) :
    formInChartB (𝓡 3) c η z =
      pullback (𝓡 3) (𝓡 3) (M := Space3) (extChartAt (𝓡 3) c).symm η z := by
  have h := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) (x₀ := c)
    (x := (extChartAt (𝓡 3) c).symm z)
    (by rw [← extChartAt_source (𝓡 3)]; exact (extChartAt (𝓡 3) c).map_target hz)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, (extChartAt (𝓡 3) c).right_inv hz] at h
  rw [pullback, h]
  rfl

/-- Near its centre a chart preserves the orientation. -/
theorem eventually_preservesAt_extChartAt (o : Manifold.Orientation (𝓡 3) M) (c : M) :
    ∀ᶠ x in 𝓝 c, o.PreservesAt (Manifold.Orientation.ofModel (𝓡 3) (o.toFun c))
      (extChartAt (𝓡 3) c) x := by
  refine Manifold.Orientation.PreservesAt.eventually ?_ contMDiffAt_extChartAt
  have h1 (v : Space3) : v = mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) c) c v := by
    rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange (mem_chart_source _ c)]
    exact (tangentCoordChange_self (I := 𝓡 3) (mem_extChartAt_source c)).symm
  refine ⟨LinearEquiv.refl ℝ Space3, h1, ?_⟩
  generalize o.toFun c = w
  induction w using Module.Ray.ind with | _ u hu => rfl

/-- Where a chart preserves the orientation its inverse does so. -/
theorem preservesAt_extChartAt_symm {o' : Manifold.Orientation (𝓡 3) Space3} {c x : M}
    (hx : x ∈ (extChartAt (𝓡 3) c).source) (h : o.PreservesAt o' (extChartAt (𝓡 3) c) x) :
    o'.PreservesAt o (extChartAt (𝓡 3) c).symm (extChartAt (𝓡 3) c x) := by
  refine Manifold.Orientation.PreservesAt.of_comp_right h
    ((o.preservesAt_id x).congr_of_eventuallyEq ?_) ?_ ?_
  · filter_upwards [(isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds hx] with y hy
    exact ((extChartAt (𝓡 3) c).left_inv hy).symm
  · exact ((contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds
      ((extChartAt (𝓡 3) c).map_source hx))).mdifferentiableAt one_ne_zero
  · rw [extChartAt_source] at hx
    exact (contMDiffAt_extChartAt' hx).mdifferentiableAt one_ne_zero

/-- The value of `α ∧ dβ` on a frame is a bilinear form in `α` and the derivative of `β`. -/
theorem exists_forall_wedgeOneAt_extDeriv_eq (v : Fin 3 → Space3) :
    ∃ Q : (Space3 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (Space3 →L[ℝ] Space3 [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ,
      ∀ (p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (θ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ) z,
        Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) p (extDeriv θ z) v =
          Q p (fderiv ℝ θ z) := by
  refine ⟨∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • (ContinuousLinearMap.mul ℝ ℝ).bilinearComp
    (ContinuousAlternatingMap.apply ℝ Space3 ℝ ![v i])
    ((ContinuousAlternatingMap.apply ℝ Space3 ℝ (i.removeNth v)).comp
      (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ Space3 ℝ)), fun p θ z => ?_⟩
  simp only [Manifold.wedgeOneAt_apply, sum_apply, smul_apply]
  rfl

/-- The contact volume is bounded from below near the points of the domain of a chart that
preserves the orientation. -/
theorem exists_eventually_le_volumeInChart {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    (ho : o.PreservesAt (Manifold.Orientation.ofModel (𝓡 3) (o.toFun c)) (extChartAt (𝓡 3) c) x)
    (hl : IsLipschitzAt α x) (hv : HasPositiveVolumeAt o α x)
    {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) c)}
    (hb : b.orientation = o.toFun c) :
    ∃ δ > 0, ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) c x) ⊓ ae volume,
      δ ≤ volumeInChart c α z (frame b) := by
  have hz := (extChartAt (𝓡 3) c).map_source hx
  have hlx := (extChartAt (𝓡 3) c).left_inv hx
  have h := HasPositiveVolumeAt.of_pullback (α := formInChartB (𝓡 3) c α) (M := Space3)
    (o := Manifold.Orientation.ofModel (𝓡 3) (o.toFun c)) (o' := o)
    (f := (extChartAt (𝓡 3) c).symm) (x := extChartAt (𝓡 3) c x) (β := α)
    ((contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds hz))
    (preservesAt_extChartAt_symm hx ho) (hlx.symm ▸ hl) (hlx.symm ▸ hv)
    (by filter_upwards [(isOpen_extChartAt_target c).mem_nhds hz] with z hz
        exact formInChartB_eq_pullback hz α) b hb
  rwa [volumeInChart_space3] at h

/-- A Lipschitz form has Lipschitz readings in the charts around a point. -/
theorem IsLipschitzAt.exists_lipschitzOnWith {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    (hl : IsLipschitzAt α x) :
    ∃ K, ∃ U ∈ 𝓝 (extChartAt (𝓡 3) c x), LipschitzOnWith K (formInChartB (𝓡 3) c α) U := by
  have hz := (extChartAt (𝓡 3) c).map_source hx
  exact isLipschitzAt_space3_iff.1 (IsLipschitzAt.of_pullback (M := Space3)
    (f := (extChartAt (𝓡 3) c).symm) (x := extChartAt (𝓡 3) c x) (β := α)
    ((contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds hz))
    (((extChartAt (𝓡 3) c).left_inv hx).symm ▸ hl)
    (by filter_upwards [(isOpen_extChartAt_target c).mem_nhds hz] with z hz
        exact formInChartB_eq_pullback hz α))

/-- A form that has a Lipschitz reading in a chart is Lipschitz. -/
theorem isLipschitzAt_chartForm {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    {θ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : ∃ K, ∃ U ∈ 𝓝 (extChartAt (𝓡 3) c x), LipschitzOnWith K θ U) :
    IsLipschitzAt (chartForm (𝓡 3) c θ) x := by
  refine IsLipschitzAt.of_pullback (N := Space3) (f := extChartAt (𝓡 3) c) (β := θ)
    (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hx)) (isLipschitzAt_space3_iff.2 hθ) ?_
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds hx] with y hy
  exact chartForm_eq_pullback hy θ

/-- A form with a reading of positive volume has a positive volume. -/
theorem hasPositiveVolumeAt_chartForm {c x : M} (hx : x ∈ (extChartAt (𝓡 3) c).source)
    (ho : o.PreservesAt (Manifold.Orientation.ofModel (𝓡 3) (o.toFun c)) (extChartAt (𝓡 3) c) x)
    {θ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : ∃ K, ∃ U ∈ 𝓝 (extChartAt (𝓡 3) c x), LipschitzOnWith K θ U)
    {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) c)} (hb : b.orientation = o.toFun c)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) c x) ⊓ ae volume,
      δ ≤ Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (θ z) (extDeriv θ z) (frame b)) :
    HasPositiveVolumeAt o (chartForm (𝓡 3) c θ) x := by
  refine HasPositiveVolumeAt.of_pullback (N := Space3) (f := extChartAt (𝓡 3) c) (β := θ)
    (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hx)) ho
    (isLipschitzAt_space3_iff.2 hθ) (fun b' hb' => ?_) ?_
  · have hd : 0 < b.det b' := (Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)
    refine ⟨b.det b' * δ, mul_pos hd hδ, ?_⟩
    rw [volumeInChart_space3]
    refine h.mono fun z hz => ?_
    refine (mul_le_mul_of_nonneg_left hz hd.le).trans_eq ?_
    exact (GaugeAnalysis.ContactExistence.apply_frame_eq (M := Space3) (x := extChartAt (𝓡 3) c x)
      (fun _ => Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (θ z) (extDeriv θ z)) b' b).symm
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds hx] with y hy
  exact chartForm_eq_pullback hy θ

/-- Forms that agree near a point have the same readings near it. -/
theorem formInChartB_eventuallyEq {k : ℕ} {η η' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    {x : M} (h : ∀ᶠ y in 𝓝 x, η y = η' y) :
    formInChartB (𝓡 3) x η =ᶠ[𝓝 (extChartAt (𝓡 3) x x)] formInChartB (𝓡 3) x η' := by
  have := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := 𝓡 3) x (mem_extChartAt_target x)
    (by rwa [extChartAt_to_inv])
  rwa [ModelWithCorners.range_eq_univ, nhdsWithin_univ] at this

variable {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Being Lipschitz near a point only depends on the form near this point. -/
theorem IsLipschitzAt.congr {x : M} (hl : IsLipschitzAt α x) (h : ∀ᶠ y in 𝓝 x, α' y = α y) :
    IsLipschitzAt α' x := by
  obtain ⟨K, U, hU, hl⟩ := hl
  obtain ⟨V, hV, he⟩ := (formInChartB_eventuallyEq h).exists_mem
  refine ⟨K, U ∩ V, inter_mem hU hV, fun y hy z hz => ?_⟩
  rw [he hy.2, he hz.2]
  exact hl hy.1 hz.1

/-- The contact volume near a point only depends on the form near this point. -/
theorem HasPositiveVolumeAt.congr {x : M} (hv : HasPositiveVolumeAt o α x)
    (h : ∀ᶠ y in 𝓝 x, α' y = α y) : HasPositiveVolumeAt o α' x := by
  intro b hb
  obtain ⟨δ, hδ, hv⟩ := hv b hb
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hv, (formInChartB_eventuallyEq h).eventuallyEq_nhds.filter_mono inf_le_left]
    with z h1 h2
  rwa [volumeInChart, h2.extDeriv_eq, h2.self_of_nhds]

/-- Near the centre of a chart the positive forms are those with a positive reading. -/
theorem eventually_forall_isPositiveAt_iff {c : M}
    {b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) c)} (hb : b.orientation = o.toFun c) :
    ∀ᶠ x in 𝓝 c, ∀ Ω, IsPositiveAt o Ω x ↔
      0 < formInChartB (𝓡 3) c Ω (extChartAt (𝓡 3) c x) (frame b) := by
  filter_upwards [GaugeAnalysis.ContactExistence.eventually_exists_positive_frame c hb,
    extChartAt_source_mem_nhds (I := 𝓡 3) c] with x ⟨b', hb', he⟩ hx Ω
  have h : formInChartB (𝓡 3) c Ω (extChartAt (𝓡 3) c x) (frame b) = Ω x (frame b') := by
    refine (Manifold.formInChart_apply c Ω _ _).trans ?_
    rw [(extChartAt (𝓡 3) c).left_inv hx]
    exact congrArg (Ω x) (funext fun i => (he i).symm)
  rw [GaugeAnalysis.ContactExistence.isPositiveAt_iff Ω hb', h]

/-- The one-form `α` is Lipschitz, with a contact volume that is bounded from below by a positive
constant, and `α ∧ β` is positive. -/
structure IsLipschitzContact (o : Manifold.Orientation (𝓡 3) M)
    (β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  isLipschitzAt : ∀ x, IsLipschitzAt α x
  hasPositiveVolumeAt : ∀ x, HasPositiveVolumeAt o α x
  isPositiveAt : ∀ x, IsPositiveAt o
    (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α β) x

/-- The wedge product of two forms on a frame is continuous in both forms. -/
theorem continuous_wedgeOneAt_apply (v : Fin 3 → Space3) :
    Continuous fun p : (Space3 [⋀^Fin 1]→L[ℝ] ℝ) × (Space3 [⋀^Fin 2]→L[ℝ] ℝ) =>
      Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) p.1 p.2 v := by
  have h (i : Fin 3) : Continuous fun p : (Space3 [⋀^Fin 1]→L[ℝ] ℝ) × (Space3 [⋀^Fin 2]→L[ℝ] ℝ) =>
      ContinuousLinearMap.mul ℝ ℝ (p.1 ![v i]) (p.2 (i.removeNth v)) :=
    ((ContinuousAlternatingMap.apply ℝ Space3 ℝ ![v i]).continuous.comp continuous_fst).mul
      ((ContinuousAlternatingMap.apply ℝ Space3 ℝ _).continuous.comp continuous_snd)
  simp only [Manifold.wedgeOneAt_apply]
  exact continuous_finsetSum _ fun i _ => (continuous_const_smul _).comp (h i)

/-- A positive function of two continuous maps stays positive on a compact set when the first map
moves a little. -/
theorem exists_pos_forall_of_isCompact {X F G : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup F] [TopologicalSpace G] {K : Set X} (hK : IsCompact K) {a : X → F}
    {b : X → G} {P : F × G → ℝ} (hP : Continuous P) (ha : ∀ z ∈ K, ContinuousAt a z)
    (hb : ∀ z ∈ K, ContinuousAt b z) (h : ∀ z ∈ K, 0 < P (a z, b z)) :
    ∃ η > 0, ∀ p, ‖p‖ ≤ η → ∀ z ∈ K, 0 < P (a z + p, b z) := by
  have h1 : ∀ᶠ p in 𝓝 (0 : F), ∀ z ∈ K, 0 < P (a z + p, b z) := by
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have h2 : Tendsto (fun q : F × X => P (a q.2 + q.1, b q.2)) (𝓝 (0, z)) (𝓝 (P (a z + 0, b z))) :=
      (hP.tendsto _).comp ((((ha z hz).tendsto.comp (continuous_snd.tendsto (0, z))).add
        (continuous_fst.tendsto (0, z))).prodMk_nhds
          ((hb z hz).tendsto.comp (continuous_snd.tendsto (0, z))))
    exact h2.eventually (lt_mem_nhds (by rw [add_zero]; exact h z hz))
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff_ball.1 h1
  exact ⟨η / 2, half_pos hη, fun p hp => h p (mem_ball_zero_iff.2 (by linarith))⟩

variable {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- Near every point a Lipschitz contact form can be made smooth. -/
theorem exists_nhds_forall_isLipschitzContact [T2Space M] (hβ : Manifold.IsSmoothForm (𝓡 3) β)
    (c : M) :
    ∃ V ∈ 𝓝 c, ∀ α, IsLipschitzContact o β α → ∃ α', IsLipschitzContact o β α' ∧
      (∀ x ∈ V, ContDiffAt ℝ ∞ (formInChartB (𝓡 3) x α') (extChartAt (𝓡 3) x x)) ∧
      ∀ x, ContDiffAt ℝ ∞ (formInChartB (𝓡 3) x α) (extChartAt (𝓡 3) x x) →
        ContDiffAt ℝ ∞ (formInChartB (𝓡 3) x α') (extChartAt (𝓡 3) x x) := by
  obtain ⟨b, hb⟩ := GaugeAnalysis.ContactExistence.exists_positive_basis o c
  set e := extChartAt (𝓡 3) c with he
  have hG : ∀ᶠ z in 𝓝 (e c), z ∈ e.target ∧
      o.PreservesAt (Manifold.Orientation.ofModel (𝓡 3) (o.toFun c)) e (e.symm z) ∧
        ∀ Ω, IsPositiveAt o Ω (e.symm z) ↔
          0 < formInChartB (𝓡 3) c Ω (e (e.symm z)) (frame b) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡 3) c).eventually (by
      rw [extChartAt_to_inv]
      exact (eventually_preservesAt_extChartAt o c).and (eventually_forall_isPositiveAt_iff hb))
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 3) c, h] with z h1 h2 using ⟨h1, h2⟩
  obtain ⟨r, hr, hG⟩ := Metric.eventually_nhds_iff_ball.1 hG
  have hB : closedBall (e c) (3 * (r / 4)) ⊆ ball (e c) r := closedBall_subset_ball (by linarith)
  have hB' : closedBall (e c) (2 * (r / 4)) ⊆ ball (e c) r := closedBall_subset_ball (by linarith)
  refine ⟨e.source ∩ e ⁻¹' ball (e c) (r / 4), inter_mem (extChartAt_source_mem_nhds c)
    ((continuousAt_extChartAt c).preimage_mem_nhds (ball_mem_nhds _ (by positivity))),
    fun α hα => ?_⟩
  set a := formInChartB (𝓡 3) c α with ha
  obtain ⟨Q, hQ⟩ := exists_forall_wedgeOneAt_extDeriv_eq (frame b)
  have hl : ∀ z ∈ ball (e c) r, ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K a U := fun z hz => by
    have hz' := (hG z hz).1
    have := (hα.isLipschitzAt (e.symm z)).exists_lipschitzOnWith (e.map_target hz')
    rwa [e.right_inv hz'] at this
  have hv : ∀ z ∈ ball (e c) r, ∃ δ > 0, ∀ᶠ w in 𝓝 z ⊓ ae volume,
      δ ≤ Q (a w) (fderiv ℝ a w) := fun z hz => by
    obtain ⟨hz', ho, -⟩ := hG z hz
    have := exists_eventually_le_volumeInChart (e.map_target hz') ho (hα.isLipschitzAt _)
      (hα.hasPositiveVolumeAt _) hb
    rw [e.right_inv hz'] at this
    simpa only [volumeInChart, hQ] using this
  -- how far the form may move
  obtain ⟨η, hη, hηp⟩ : ∃ η > 0, ∀ p, ‖p‖ ≤ η → ∀ z ∈ closedBall (e c) (2 * (r / 4)),
      0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a z + p)
        (formInChartB (𝓡 3) c β z) (frame b) := by
    refine exists_pos_forall_of_isCompact (isCompact_closedBall _ _)
      (continuous_wedgeOneAt_apply (frame b)) (fun z hz => ?_) (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨K, U, hU, hK⟩ := hl z (hB' hz)
      exact hK.continuousOn.continuousAt hU
    · exact (hβ c).continuousOn.continuousAt
        ((isOpen_extChartAt_target c).mem_nhds (hG z (hB' hz)).1)
    · obtain ⟨hz', -, hp⟩ := hG z (hB' hz)
      have h1 := (hp _).1 (hα.isPositiveAt (e.symm z))
      rwa [Manifold.formInChart_wedgeOne, e.right_inv hz'] at h1
  have : FiniteDimensional ℝ (Space3 [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space3) (F := ℝ)
      (0 : Fin 1)).toLinearEquiv.finiteDimensional
  obtain ⟨θ, hθ0, hθ1, hθ2, hθ3, hθ4, hθ5⟩ := exists_smoothing_ball (μ := volume) Q
    (by positivity : 0 < r / 4) (fun z hz => hl z (hB hz)) (fun z hz => hv z (hB hz)) hη
  set S := e.symm '' closedBall (e c) (2 * (r / 4))
  have hS : IsClosed S := ((isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm c).mono fun z hz => (hG z (hB' hz)).1)).isClosed
  classical
  let α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
    if x ∈ S then chartForm (𝓡 3) c θ x else α x
  have h0 : ∀ x ∉ S, ∀ᶠ y in 𝓝 x, α' y = α y := fun x hx => by
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy using if_neg hy
  have h1 : ∀ x ∈ e.source, ∀ᶠ y in 𝓝 x, α' y = chartForm (𝓡 3) c θ y := fun x hx => by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 3) c).mem_nhds hx] with y hy
    by_cases hyS : y ∈ S
    · exact if_pos hyS
    · refine (if_neg hyS).trans ?_
      rw [← Manifold.LocalCohomology.chartForm_formInChartB c α hy, chartForm, chartForm,
        hθ0 _ fun h => hyS ⟨e y, h, e.left_inv hy⟩]
  have hSs : ∀ x ∈ S, x ∈ e.source ∧ e x ∈ closedBall (e c) (2 * (r / 4)) ∧ e.symm (e x) = x := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := (hG z (hB' hz)).1
    rw [e.right_inv hz']
    exact ⟨e.map_target hz', hz, rfl⟩
  have hsm : ∀ x ∈ e.source, ContDiffAt ℝ ∞ θ (e x) →
      ContDiffAt ℝ ∞ (formInChartB (𝓡 3) x α') (extChartAt (𝓡 3) x x) := fun x hx hθ => by
    have h := Manifold.LocalCohomology.contDiffWithinAt_chartForm (I := 𝓡 3) hx
      hθ.contDiffWithinAt
    rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
    exact h.congr_of_eventuallyEq (formInChartB_eventuallyEq (h1 x hx))
  refine ⟨α', ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ S
    · obtain ⟨hxs, hxB, -⟩ := hSs x hx
      exact (isLipschitzAt_chartForm hxs (hθ4 _ hxB)).congr (h1 x hxs)
    · exact (hα.isLipschitzAt x).congr (h0 x hx)
  · by_cases hx : x ∈ S
    · obtain ⟨hxs, hxB, hxe⟩ := hSs x hx
      obtain ⟨δ, hδ, hδv⟩ := hθ5 _ hxB
      refine (hasPositiveVolumeAt_chartForm hxs (hxe ▸ (hG _ (hB' hxB)).2.1) (hθ4 _ hxB) hb hδ
        ?_).congr (h1 x hxs)
      simpa only [hQ] using hδv
    · exact (hα.hasPositiveVolumeAt x).congr (h0 x hx)
  · by_cases hx : x ∈ S
    · obtain ⟨hxs, hxB, hxe⟩ := hSs x hx
      have h2 := (hG _ (hB' hxB)).2.2
      rw [hxe] at h2
      have h3 : formInChartB (𝓡 3) c α' (e x) = θ (e x) := by
        rw [← Manifold.LocalCohomology.formInChartB_chartForm c θ (e.map_source hxs)]
        have h4 : α' (e.symm (e x)) = chartForm (𝓡 3) c θ (e.symm (e x)) :=
          if_pos (hxe.symm ▸ hx)
        exact congrArg (fun p => ContinuousAlternatingMap.compContinuousLinearMap p _) h4
      rw [h2, Manifold.formInChart_wedgeOne, h3]
      simpa only [add_sub_cancel] using hηp _ (hθ3 _ hxB) _ hxB
    · intro b' hb'
      have h2 := hα.isPositiveAt x b' hb'
      rwa [← Manifold.wedgeOne_congr _ (h0 x hx).self_of_nhds rfl] at h2
  · exact hsm x hx.1 (hθ1 _ hx.2)
  · by_cases hxS : x ∈ S
    · obtain ⟨hxs, -, -⟩ := hSs x hxS
      refine hsm x hxs (hθ2 _ ?_)
      have h := Manifold.contDiffWithinAt_formInChart (I := 𝓡 3) (η := α) c (e.map_source hxs)
        (by rw [e.left_inv hxs]; exact hx.contDiffWithinAt)
      rwa [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
    · exact hx.congr_of_eventuallyEq (formInChartB_eventuallyEq (h0 x hxS))

/-- At the centre of a chart the volume in the chart is the contact volume. -/
theorem volumeInChart_self (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) :
    volumeInChart x α (extChartAt (𝓡 3) x x) = GaugeAnalysis.ContactExistence.contactVolume α x := by
  have h1 : formInChartB (𝓡 3) x α (extChartAt (𝓡 3) x x) = α x :=
    ContinuousAlternatingMap.ext fun v => Manifold.formInChart_self x α v
  have h2 : extDeriv (formInChartB (𝓡 3) x α) (extChartAt (𝓡 3) x x) =
      Manifold.extDeriv (𝓡 3) α x := by
    rw [← extDerivWithin_univ, ← ModelWithCorners.range_eq_univ (𝓡 3)]
    rfl
  rw [volumeInChart, h1, h2]
  rfl

/-- A smooth form whose contact volume is almost everywhere positive is a contact form. -/
theorem HasPositiveVolumeAt.isPositiveAt_contactVolume {x : M} (hv : HasPositiveVolumeAt o α x)
    (hs : ContDiffAt ℝ ∞ (formInChartB (𝓡 3) x α) (extChartAt (𝓡 3) x x)) :
    IsPositiveAt o (GaugeAnalysis.ContactExistence.contactVolume α) x := by
  intro b hb
  obtain ⟨δ, hδ, hv⟩ := hv b hb
  obtain ⟨Q, hQ⟩ := exists_forall_wedgeOneAt_extDeriv_eq (frame b)
  have hc : ContinuousAt (fun z => volumeInChart x α z (frame b)) (extChartAt (𝓡 3) x x) := by
    simp only [volumeInChart, hQ]
    exact (Q.continuous.continuousAt.comp hs.continuousAt).clm_apply
      (hs.fderiv_right (m := ∞) (by simp)).continuousAt
  rw [← volumeInChart_self]
  refine hδ.trans_le (le_of_not_gt fun h => ?_)
  obtain ⟨u, hu, v, hv, h1⟩ := eventually_inf.1 hv
  obtain ⟨z, hz⟩ := (Measure.dense_of_ae hv).inter_nhds_nonempty
    (inter_mem hu (hc.eventually (gt_mem_nhds h)))
  exact hz.2.2.not_ge (h1 z ⟨hz.2.1, hz.1⟩)

/-- **Smoothing a Lipschitz contact form.** On a closed three-manifold let `α` be a Lipschitz
one-form with `α ∧ dα` bounded from below by a positive constant.  If `α ∧ β` is positive for a
smooth two-form `β`, then there is a contact form with this property. -/
theorem exists_isContactForm_of_isLipschitzAt [CompactSpace M] [T2Space M]
    (hl : ∀ x, IsLipschitzAt α x) (hv : ∀ x, HasPositiveVolumeAt o α x)
    (hβ : Manifold.IsSmoothForm (𝓡 3) β)
    (hp : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α β) x) :
    ∃ α', Manifold3.IsContactForm o α' ∧
      ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α' β) x := by
  have h := isCompact_univ.induction_on (p := fun V : Set M => ∀ α, IsLipschitzContact o β α →
    ∃ α', IsLipschitzContact o β α' ∧
      (∀ x ∈ V, ContDiffAt ℝ ∞ (formInChartB (𝓡 3) x α') (extChartAt (𝓡 3) x x)) ∧
      ∀ x, ContDiffAt ℝ ∞ (formInChartB (𝓡 3) x α) (extChartAt (𝓡 3) x x) →
        ContDiffAt ℝ ∞ (formInChartB (𝓡 3) x α') (extChartAt (𝓡 3) x x))
    (fun α hα => ⟨α, hα, fun _ h => h.elim, fun _ h => h⟩)
    (fun s t hst ht α hα => by
      obtain ⟨α', h1, h2, h3⟩ := ht α hα
      exact ⟨α', h1, fun x hx => h2 x (hst hx), h3⟩)
    (fun s t hs ht α hα => by
      obtain ⟨α₁, h1, h2, h3⟩ := hs α hα
      obtain ⟨α₂, h1', h2', h3'⟩ := ht α₁ h1
      exact ⟨α₂, h1', fun x hx => hx.elim (fun hx => h3' x (h2 x hx)) (h2' x),
        fun x hx => h3' x (h3 x hx)⟩)
    (fun x _ => by
      obtain ⟨V, hV, h⟩ := exists_nhds_forall_isLipschitzContact (o := o) hβ x
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h⟩)
  obtain ⟨α', h1, h2, -⟩ := h α ⟨hl, hv, hp⟩
  have hs : Manifold.IsSmoothForm (𝓡 3) α' := Manifold.isSmoothForm_of_forall_contDiffWithinAt
    fun x => (h2 x (mem_univ x)).contDiffWithinAt
  exact ⟨α', GaugeAnalysis.ContactExistence.isContactForm_iff.2 ⟨hs, fun x =>
    (h1.hasPositiveVolumeAt x).isPositiveAt_contactVolume (h2 x (mem_univ x))⟩, h1.isPositiveAt⟩

end FurtherProofs.TautFoliation
