/-
Forms and sections along flat sheets.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.AlongMap
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Canon.Lemmas.FurtherProofs.SplitCircles.Sheet

/-!
# Forms along flat sheets

Along a flat sheet of a bundle, sections and forms with values in the bundle are functions and forms
on a vector space with values in the quaternions.  Covariant derivatives are derivatives, and the
curvature of a connection is that of the form.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.contDiffOn_pullForm`: smooth forms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.isSmoothAt`: sections and their
  covariant derivatives.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.extDeriv_pullForm`: the exterior
  derivative.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.curvature_pullForm`: the curvature.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsFlatSheet.curvatureDeriv_pullForm`: its
  derivative.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (formPullback formPullback_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : V → N} {s : Set V}
  {p : V} {U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

namespace QuaternionBundle.IsFlatSheet

section

variable {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {k : T.Index} {r : V → T.piece k}
  {z : V}

/-- The quaternions are mapped to the fibres along a sheet, in a gauge. -/
private def fibreMap (F : QuaternionBundle T) (k : T.Index) (q : V → N)
    (U : V → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (z : V) : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] :=
  ((U z).symm.trans (F.turn k (q z))).toContinuousLinearEquiv

variable (h : F.IsFlatSheet s q U)
include h

/-- Constant functions are parallel sections. -/
private theorem exists_isParallelAt (hp : p ∈ s) (c : ℍ[ℝ]) : ∃ σ : N → ℍ[ℝ],
    (∀ᶠ y in 𝓝 (q p), F.IsParallelAt σ y) ∧ ∀ᶠ z in 𝓝 p, (U z).symm c = σ (q z) := by
  obtain ⟨σ, h1, h2⟩ := h.isParallelAlong c ⟨p, hp⟩
  refine ⟨σ, h1, ?_⟩
  rw [← map_nhds_subtype_coe_eq_nhds hp (h.isOpen.mem_nhds hp)]
  exact h2

/-- The piece of a sheet in the domain of a gauge. -/
private theorem exists_isPieceMap (hp : q p ∈ T.source k) :
    ∃ r : V → T.piece k, IsPieceMap (s ∩ q ⁻¹' T.source k) q r := by
  classical
  have ho : IsOpen (s ∩ q ⁻¹' T.source k) :=
    h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen (T.isOpen_source k)
  let r (z : V) : T.piece k := if hz : q z ∈ T.source k then ⟨q z, hz⟩ else ⟨q p, hp⟩
  have hr {z : V} (hz : z ∈ s ∩ q ⁻¹' T.source k) : (r z : N) = q z :=
    congrArg Subtype.val (dif_pos hz.2)
  refine ⟨r, ho, fun z hz => ?_, hr⟩
  refine ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_).contMDiffWithinAt
  refine (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz.1)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hz] with y hy using hr hy

private theorem contDiffOn_fibreMap :
    ContDiffOn ℝ ∞ (fun y => (fibreMap F k q U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (s ∩ q ⁻¹' T.source k) := by
  refine contDiffOn_clm_apply.2 fun c z hz => ContDiffAt.contDiffWithinAt ?_
  obtain ⟨σ, h1, h2⟩ := h.exists_isParallelAt hz.1 c
  have h3 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (F.read k σ) (q z) :=
    (MetricBundle.isSmoothAt_iff hz.2).1 h1.self_of_nhds.1
  exact (h3.comp z (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz.1))).contDiffAt
    |>.congr_of_eventuallyEq (h2.mono fun y hy => congrArg (F.turn k (q y)) hy)

variable [FiniteDimensional ℝ E]

private theorem fderiv_fibreMap (hr : IsPieceMap (s ∩ q ⁻¹' T.source k) q r)
    (hz : z ∈ s ∩ q ⁻¹' T.source k) (v : V) (c : ℍ[ℝ]) :
    fderiv ℝ (fun y => (fibreMap F k q U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) z v c =
      -⁅formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k 0) z v,
        fibreMap F k q U z c⁆ := by
  obtain ⟨σ, h1, h2⟩ := h.exists_isParallelAt hz.1 c
  have h3 : (fun y => fibreMap F k q U y c) =ᶠ[𝓝 z] fun y => F.read k σ (q y) :=
    h2.mono fun y hy => congrArg (F.turn k (q y)) hy
  have h4 := hr.fderiv_read hz h1.self_of_nhds.1.isDiffAt v
  have h5 : fderiv ℝ (fun y => fibreMap F k q U y c) z v =
      fderiv ℝ (fun y => (fibreMap F k q U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) z v c := by
    have h6 := ((h.contDiffOn_fibreMap.contDiffAt (hr.isOpen.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const c z)
    refine (DFunLike.congr_fun h6.fderiv v).trans ?_
    simp
  have h7 : T.value (F.gradient σ (q z)) (q z) (mfderiv 𝓘(ℝ, V) I q z v) = 0 := by
    rw [h1.self_of_nhds.2, T.value_apply]
    simp
  have h8 : F.read k σ (q z) = fibreMap F k q U z c := h3.self_of_nhds.symm
  rw [h7, map_zero, ← h3.fderiv_eq, h5, h8] at h4
  exact eq_neg_of_add_eq_zero_left h4

variable [FiniteDimensional ℝ V]

omit h in
/-- One-forms along a sheet, in a gauge. -/
private theorem fibreMap_pullForm (hr : IsPieceMap (s ∩ q ⁻¹' T.source k) q r)
    (hz : z ∈ s ∩ q ⁻¹' T.source k) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (v : V) :
    fibreMap F k q U z (T.pullForm q U a z v) =
      formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k a) z v -
        formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k 0) z v := by
  have h1 : fibreMap F k q U z (T.pullForm q U a z v) =
      F.turn k (q z) (T.value (a (q z)) (q z) (mfderiv 𝓘(ℝ, V) I q z v)) :=
    congrArg (F.turn k (q z)) ((U z).symm_apply_apply _)
  rw [h1, ← hr.formPullback_read hz]
  simp only [formPullback_apply, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  have h2 : F.forms.read k 0 (r z) = 0 := map_zero (F.forms.turn k _)
  rw [localForm_eq, localForm_eq, h2]
  simp

variable [BoundarylessManifold I N] {a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Smooth forms are smooth along a flat sheet.** -/
theorem contDiffOn_pullForm (ha : F.forms.IsSmooth a) : ContDiffOn ℝ ∞ (T.pullForm q U a) s := by
  intro p hp
  obtain ⟨k, hk⟩ : ∃ k, q p ∈ T.source k := ⟨_, T.mem_source_index _⟩
  obtain ⟨r, hr⟩ := h.exists_isPieceMap hk
  have hW := hr.isOpen.mem_nhds ⟨hp, hk⟩
  have h1 {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : F.forms.IsSmooth b) :=
    (PropertyP.contDiffOn_formPullback (he := T.isLocalFrameOn_gaugeFrame k) hr.isOpen
      hr.contMDiffOn fun i y => isSmoothAt_forms_iff.1 (hb.isSmoothAt y) i).contDiffAt hW
  have h2 := ((contDiffAt_map_inverse (n := ∞) (fibreMap F k q U p)).comp p
    (h.contDiffOn_fibreMap.contDiffAt hW)).clm_comp ((h1 ha).sub (h1 MetricBundle.isSmooth_zero))
  refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hW] with z hz
  refine ContinuousLinearMap.ext fun v => Eq.symm ?_
  show ContinuousLinearMap.inverse (fibreMap F k q U z : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (_ - _) = _
  rw [ContinuousLinearMap.inverse_equiv]
  exact (fibreMap F k q U z).symm_apply_eq.2 (fibreMap_pullForm hr hz a v).symm

omit [BoundarylessManifold I N] in
/-- **Sections along a flat sheet.** -/
theorem isSmoothAt (hp : p ∈ s) {g : V → ℍ[ℝ]} (hg : ContDiffOn ℝ ∞ g s) {u : N → ℍ[ℝ]}
    (hu : ∀ᶠ y in 𝓝 p, U y (u (q y)) = g y) : F.IsSmoothAt u (q p) ∧
      ∀ v, T.pullForm q U (F.gradient u) p v = fderiv ℝ g p v := by
  obtain ⟨k, hk⟩ : ∃ k, q p ∈ T.source k := ⟨_, T.mem_source_index _⟩
  obtain ⟨r, hr⟩ := h.exists_isPieceMap hk
  have hW := hr.isOpen.mem_nhds ⟨hp, hk⟩
  have hΦ : ContDiffAt ℝ ∞ (fun y => (fibreMap F k q U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) p :=
    h.contDiffOn_fibreMap.contDiffAt hW
  have hg' : ContDiffAt ℝ ∞ g p := hg.contDiffAt (h.isOpen.mem_nhds hp)
  have h1 : ∀ᶠ y in 𝓝 p, F.read k u (q y) = fibreMap F k q U y (g y) := by
    filter_upwards [hu] with y hy
    rw [← hy]
    exact congrArg (F.turn k (q y)) ((U y).symm_apply_apply _).symm
  have h2 : F.IsSmoothAt u (q p) := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have : CompleteSpace V := FiniteDimensional.complete ℝ V
    have hl : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q p := isLocalDiffeomorphAt_of_bijective_mfderiv
      (by simp) BoundarylessManifold.isInteriorPoint (by
        filter_upwards [h.isOpen.mem_nhds hp] with y hy
        exact h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hy)) (h.bijective_mfderiv hp)
    have h3 : ContMDiffAt I 𝓘(ℝ, V) ∞ hl.localInverse (q p) :=
      hl.contmdiffOn_localInverse.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
    have h4 : hl.localInverse (q p) = p := hl.localInverse_left_inv hl.localInverse_mem_target
    have h5 : ContDiffAt ℝ ∞ (fun y => fibreMap F k q U y (g y)) (hl.localInverse (q p)) := by
      rw [h4]
      exact hΦ.clm_apply hg'
    refine (MetricBundle.isSmoothAt_iff hk).2
      ((h5.contMDiffAt.comp (q p) h3).congr_of_eventuallyEq ?_)
    filter_upwards [hl.localInverse_eventuallyEq_right, h3.continuousAt.eventually (h4.symm ▸ h1)]
      with y hy hy'
    exact (congrArg (F.read k u) hy.symm).trans hy'
  refine ⟨h2, fun v => (fibreMap F k q U p).injective ?_⟩
  have h3 := hr.fderiv_read ⟨hp, hk⟩ h2.isDiffAt v
  have h4 : fibreMap F k q U p (T.pullForm q U (F.gradient u) p v) = F.turn k (q p)
      (T.value (F.gradient u (q p)) (q p) (mfderiv 𝓘(ℝ, V) I q p v)) :=
    congrArg (F.turn k (q p)) ((U p).symm_apply_apply _)
  have h5 := (hΦ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hg'.differentiableAt (by simp)).hasFDerivAt
  have h6 : fderiv ℝ (fun y => F.read k u (q y)) p v = fibreMap F k q U p (fderiv ℝ g p v) +
      fderiv ℝ (fun y => (fibreMap F k q U y : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) p v (g p) :=
    DFunLike.congr_fun (EventuallyEq.fderiv_eq (𝕜 := ℝ) h1 |>.trans h5.fderiv) v
  rw [h4, ← h3, h6, h.fderiv_fibreMap hr ⟨hp, hk⟩, h1.self_of_nhds, neg_add_cancel_right]

omit h in
private theorem sum_smul_lie (c d : Fin n → ℝ) (x y : Fin n → ℍ[ℝ]) :
    ∑ i, ∑ j, (c i * d j) • ⁅x i, y j⁆ = ⁅∑ i, c i • x i, ∑ j, d j • y j⁆ := by
  simp only [Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum,
    smul_mul_smul_comm]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]

omit h [FiniteDimensional ℝ V] in
/-- The derivative of a composition. -/
private theorem fderiv_sub_eq {Φ : V → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {α L L' : V → V →L[ℝ] ℍ[ℝ]}
    (hΦ : DifferentiableAt ℝ Φ p) (hα : DifferentiableAt ℝ α p) (hL : DifferentiableAt ℝ L p)
    (hL' : DifferentiableAt ℝ L' p) (hβ : ∀ᶠ y in 𝓝 p, ∀ v, Φ y (α y v) = L y v - L' y v)
    (v w : V) :
    fderiv ℝ L p v w - fderiv ℝ L' p v w = Φ p (fderiv ℝ α p v w) + fderiv ℝ Φ p v (α p w) := by
  have h1 {x : V → V →L[ℝ] ℍ[ℝ]} (hx : DifferentiableAt ℝ x p) :
      HasFDerivAt (fun y => x y w) ((fderiv ℝ x p).flip w) p := by
    simpa using hx.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
  have h2 := (hΦ.hasFDerivAt.clm_apply (h1 hα)).unique
    (((h1 hL).sub (h1 hL')).congr_of_eventuallyEq (hβ.mono fun y hy => hy w))
  have h3 := DFunLike.congr_fun h2 v
  exact h3.symm

/-- The derivative of a one-form along a sheet, in a gauge. -/
private theorem fibreMap_fderiv_pullForm (hr : IsPieceMap (s ∩ q ⁻¹' T.source k) q r)
    (hz : z ∈ s ∩ q ⁻¹' T.source k) (ha : F.forms.IsSmooth a) {L L' : V → V →L[ℝ] ℍ[ℝ]}
    (hL : L = formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k a))
    (hL' : L' = formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k 0)) (v w : V) :
    fibreMap F k q U z (fderiv ℝ (T.pullForm q U a) z v w) =
      fderiv ℝ L z v w - fderiv ℝ L' z v w + ⁅L' z v, L z w - L' z w⁆ := by
  have hW := hr.isOpen.mem_nhds hz
  have h1 {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : F.forms.IsSmooth b) : DifferentiableAt ℝ
      (formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k b)) z :=
    ((PropertyP.contDiffOn_formPullback hr.isOpen hr.contMDiffOn fun i y =>
      isSmoothAt_forms_iff.1 (hb.isSmoothAt y) i).contDiffAt hW).differentiableAt (by simp)
  have h2 := fderiv_sub_eq ((h.contDiffOn_fibreMap.contDiffAt hW).differentiableAt (by simp))
    (((h.contDiffOn_pullForm ha).contDiffAt (h.isOpen.mem_nhds hz.1)).differentiableAt (by simp))
    (h1 ha) (h1 MetricBundle.isSmooth_zero)
    (by filter_upwards [hW] with y hy using fibreMap_pullForm hr hy a) v w
  rw [hL, hL', h2, h.fderiv_fibreMap hr hz, fibreMap_pullForm hr hz, neg_add_cancel_right]
  rfl

/-- **The exterior derivative along a flat sheet.** -/
theorem extDeriv_pullForm (ha : F.forms.IsSmooth a) (hp : p ∈ s) (v w : V) :
    fderiv ℝ (T.pullForm q U a) p v w - fderiv ℝ (T.pullForm q U a) p w v =
      U p (∑ i, ∑ j, (T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p v) *
        T.coeff j (q p) (mfderiv 𝓘(ℝ, V) I q p w)) • F.extDeriv a i j (q p)) := by
  obtain ⟨k, hk⟩ : ∃ k, q p ∈ T.source k := ⟨_, T.mem_source_index _⟩
  obtain ⟨r, hr⟩ := h.exists_isPieceMap hk
  have hz : p ∈ s ∩ q ⁻¹' T.source k := ⟨hp, hk⟩
  obtain ⟨L, hL⟩ : ∃ L, L = formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k a) :=
    ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L, L = formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k 0) :=
    ⟨_, rfl⟩
  have h1 (x : ℍ[ℝ]) : fibreMap F k q U p (U p x) = F.turn k (q p) x :=
    congrArg (F.turn k (q p)) ((U p).symm_apply_apply x)
  have h2 (v : V) : L p v - L' p v =
      F.turn k (q p) (∑ i, T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p v) • a (q p) i) := by
    rw [hL, hL', ← fibreMap_pullForm hr hz, ← T.value_apply]
    exact h1 _
  have h3 := hr.formCurvature_localForm hz ha v w
  have h4 := hr.formCurvature_localForm (F := F) hz MetricBundle.isSmooth_zero v w
  rw [← hL] at h3
  rw [← hL'] at h4
  have h5 := sum_smul_lie (fun i => T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p v))
    (fun i => T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p w)) (fun i => a (q p) i) fun i => a (q p) i
  simp only [curvature_eq (ha.isDiffAt _), smul_add, Finset.sum_add_distrib, map_add, ← h4, h5,
    turn_lie, ← h2] at h3
  apply (fibreMap F k q U p).injective
  rw [map_sub, h.fibreMap_fderiv_pullForm hr hz ha hL hL',
    h.fibreMap_fderiv_pullForm hr hz ha hL hL', h1]
  rw [PropertyP.Local.formCurvature, PropertyP.Local.formCurvature] at h3
  simp only [Ring.lie_def] at h3 ⊢
  linear_combination (norm := skip) h3
  noncomm_ring

omit [FiniteDimensional ℝ V] in
/-- The reference connection is flat. -/
private theorem curvature_zero (hp : p ∈ s) (i j : Fin n) : F.curvature 0 i j (q p) = 0 := by
  have h0 : F.forms.IsDiffAt 0 (q p) := MetricBundle.isSmooth_zero.isDiffAt _
  refine eq_zero_of_forall_lie (re_curvature (fun _ _ => rfl) h0 i j) fun v => ?_
  obtain ⟨σ, h1, h2⟩ := h.exists_isParallelAt hp (U p v)
  have h3 : σ (q p) = v := h2.self_of_nhds.symm.trans ((U p).symm_apply_apply v)
  have h4 : F.gradient σ =ᶠ[𝓝 (q p)] 0 := h1.mono fun y hy => hy.2
  have h5 (i : Fin n) : F.forms.deriv i 0 (q p) = 0 :=
    MetricBundle.deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport])
  rw [← h3, ← covExtDeriv_covForm h0 h1.self_of_nhds.1, covForm_zero, covExtDeriv_zero,
    MetricBundle.extDeriv, MetricBundle.deriv_congr_of_eventuallyEq h4,
    MetricBundle.deriv_congr_of_eventuallyEq h4, h5, h5]
  exact sub_self _

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- The bracket of one-forms along a sheet. -/
private theorem lie_pullForm (hp : p ∈ s) (b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (v w : V) :
    ⁅T.pullForm q U a p v, T.pullForm q U b p w⁆ =
      U p (∑ i, ∑ j, (T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p v) *
        T.coeff j (q p) (mfderiv 𝓘(ℝ, V) I q p w)) • ⁅a (q p) i, b (q p) j⁆) := by
  have h1 (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (v : V) : T.pullForm q U a p v =
      U p (∑ i, T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p v) • a (q p) i) :=
    congrArg (U p) (T.value_apply _ _ _)
  rw [h1, h1, sum_smul_lie (fun i => T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p v))
    (fun i => T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p w)) (fun i => a (q p) i) fun i => b (q p) i,
    Ring.lie_def, Ring.lie_def, map_sub, h.map_mul _ _ hp, h.map_mul _ _ hp]

end

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N] [FiniteDimensional ℝ V]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Antisymmetric forms in three dimensions. -/
private theorem sum_smul_sub_swap (Y : Fin 3 → Fin 3 → ℍ[ℝ]) (c d : Fin 3 → ℝ) :
    ∑ i, ∑ j, (c i * d j) • (Y i j - Y j i) = ∑ i, (c (i + 1) * d (i + 2) -
      c (i + 2) * d (i + 1)) • (Y (i + 1) (i + 2) - Y (i + 2) (i + 1)) := by
  simp only [Fin.sum_univ_three, Fin.reduceAdd, zero_add]
  module

variable (h : F.IsFlatSheet s q U)
include h

/-- **The derivative of the curvature along a flat sheet.** -/
theorem curvatureDeriv_pullForm (ha : F.IsConnection a) (hp : p ∈ s) (v w : V) :
    SplitCircles.curvatureDeriv (T.pullForm q U A) (T.pullForm q U a) p v w =
      T.pullArea q U (fun x => WithLp.toLp 2 fun i => F.covExtDeriv A a (i + 1) (i + 2) x)
        p v w := by
  have h1 := h.extDeriv_pullForm ha.1 hp v w
  have h2 := h.lie_pullForm (a := A) hp a v w
  have h3 := h.lie_pullForm (a := A) hp a w v
  rw [Finset.sum_comm] at h3
  have h4 : SplitCircles.curvatureDeriv (T.pullForm q U A) (T.pullForm q U a) p v w =
    U p (∑ i, ∑ j, (T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p v) *
        T.coeff j (q p) (mfderiv 𝓘(ℝ, V) I q p w)) • F.covExtDeriv A a i j (q p)) := by
    refine (congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 h2) h3).trans ?_
    simp only [← map_add, ← map_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine congrArg (U p) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [covExtDeriv]
    module
  have h5 (i j : Fin 3) : F.covExtDeriv A a i j (q p) =
      F.forms.deriv i a (q p) j + ⁅A (q p) i, a (q p) j⁆ -
        (F.forms.deriv j a (q p) i + ⁅A (q p) j, a (q p) i⁆) := by
    rw [covExtDeriv, MetricBundle.extDeriv]
    abel
  simp only [h4, MetricFrame.pullArea, h5]
  exact congrArg (U p) (sum_smul_sub_swap (fun i j => F.forms.deriv i a (q p) j +
    ⁅A (q p) i, a (q p) j⁆) _ _)

/-- **The curvature along a flat sheet.** -/
theorem curvature_pullForm (hA : F.IsConnection A) (hp : p ∈ s) (v w : V) :
    SplitCircles.curvature (T.pullForm q U A) p v w =
      T.pullArea q U (fun x => WithLp.toLp 2 fun i => F.curvature A (i + 1) (i + 2) x) p v w := by
  have h1 (i j : Fin 3) : F.curvature A i j (q p) = F.forms.deriv i A (q p) j +
      A (q p) i * A (q p) j - (F.forms.deriv j A (q p) i + A (q p) j * A (q p) i) := by
    rw [curvature_eq (hA.1.isDiffAt _), h.curvature_zero hp, MetricBundle.extDeriv, Ring.lie_def]
    abel
  have h2 : SplitCircles.curvature (T.pullForm q U A) p v w =
      U p (∑ i, ∑ j, (T.coeff i (q p) (mfderiv 𝓘(ℝ, V) I q p v) *
        T.coeff j (q p) (mfderiv 𝓘(ℝ, V) I q p w)) • F.curvature A i j (q p)) := by
    refine (congrArg₂ (· + ·) (h.extDeriv_pullForm hA.1 hp v w) (h.lie_pullForm hp A v w)).trans ?_
    simp only [← map_add, ← Finset.sum_add_distrib, ← smul_add, curvature_eq (hA.1.isDiffAt _),
      h.curvature_zero hp, zero_add]
  simp only [h2, MetricFrame.pullArea, h1]
  exact congrArg (U p) (sum_smul_sub_swap (fun i j => F.forms.deriv i A (q p) j +
    A (q p) i * A (q p) j) _ _)

end QuaternionBundle.IsFlatSheet

end FurtherProofs.InstantonKnot
