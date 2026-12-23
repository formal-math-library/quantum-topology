/-
Bundles over orbifolds which are identified over a dense part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableMap
import Canon.Lemmas.FurtherProofs.Orbifold.LocalMove

/-!
# Bundles which are identified over a dense part

Let a partial homeomorphism of orbifolds identify two bundles over a dense open set of regular
points, and let the maps of the fibres extend smoothly to the manifolds over the orbifolds.  Then
the bundles are identified everywhere after a change of the frames and of the fibres over the other
points.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_regauge_isIdentification`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MeasureTheory
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {D : Set X'}

omit [I'.Boundaryless] in
/-- **Covariant derivatives along any lift** agree at a regular point if the bundles are identified
over another lift near it. -/
private theorem deriv_comp_of_isLift {x : X'}
    {e e₁ : OpenPartialHomeomorph (Cover I' X') (Cover I X)} (he : OrbifoldSpace.IsLift j x e)
    (h₁ : OrbifoldSpace.IsLift j x e₁) {D : Set (Cover I' X')} (hD : IsOpen D) (hx : lift x ∈ D)
    (hr : lift x ∈ (regular : Set (Cover I' X')))
    (hF : F'.cover.IsIdentification F.cover (e₁.restrOpen D hD)) {φ : Cover I X → ℍ[ℝ]}
    (hφ : F.cover.IsDiffAt φ (e (lift x))) (i : Fin n) :
    F'.cover.deriv i (φ ∘ e) (lift x) = F.cover.deriv i φ (e (lift x)) := by
  have h1 := hF.trans (F.isIdentificationOn_of_isMove (φ := e₁.symm.trans e)
    ⟨he.contMDiffOn.comp' h₁.contMDiffOn_symm, h₁.contMDiffOn.comp' he.contMDiffOn_symm,
      fun {w} hw => by
        have h2 := h₁.proj_apply (e₁.map_target hw.1)
        rw [e₁.right_inv hw.1] at h2
        exact (he.proj_apply hw.2).trans h2.symm⟩).isIdentification
  have h2 {z : Cover I' X'} (hz : z ∈ e₁.source) : e (e₁.symm (e₁ z)) = e z :=
    congrArg e (e₁.left_inv hz)
  have h3 := h₁.lift_mem_source
  have h4 := h1.deriv_comp (x := lift x) (f := φ) ⟨⟨h3, hx⟩,
    ⟨e₁.map_source h3, by
      show e₁.symm (e₁ (lift x)) ∈ e.source
      rw [e₁.left_inv h3]
      exact he.lift_mem_source⟩, (h₁.mem_regular_iff h3).2 hr⟩
    (show F.cover.IsDiffAt φ (e (e₁.symm (e₁ (lift x)))) by rwa [h2 h3]) i
  refine (InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq ?_ i).trans (h4.trans
    (congrArg (F.cover.deriv i φ) (h2 h3)))
  filter_upwards [e₁.open_source.mem_nhds h3] with z hz using congrArg φ (h2 hz).symm

/-- **Bundles which are identified over a dense part** of an orbifold are identified over all of it
after a change of the frames and of the fibres over the rest. -/
theorem QuaternionBundle.exists_regauge_isIdentification (hD : IsOpen D)
    (hd : Dense (proj ⁻¹' D : Set (Cover I' X')))
    (hr : (proj ⁻¹' D : Set (Cover I' X')) ⊆ regular)
    (h : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift j x e ∧
      F'.cover.IsIdentificationOn F.cover e (hD.preimage continuous_proj)) :
    ∃ (S : X → Matrix (Fin n) (Fin n) ℝ) (hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel X] fun y => S y i l) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hU : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
        F.cover.turn k y ((U (proj y)).symm p)) (hmul : ∀ y p q, U y (p * q) = U y p * U y q),
      F'.toMetricBundle.IsIdentification (F.regauge hS hm U hU hmul).toMetricBundle j ∧
        ∀ y, (∀ x ∈ j.source, j x = y → x ∈ D) → S y = 1 ∧ U y = .refl ℝ ℍ[ℝ] := by
  have hj : T'.IsIsometry T j := fun x hx => by
    obtain ⟨e, he, h1⟩ := h x hx
    exact ⟨e, he, h1.isIsometry hd⟩
  have hFD : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restrOpen D hD) :=
    fun x hx => by
      obtain ⟨e, he, h1⟩ := h x hx.1
      exact ⟨_, .of_cover (he.restrOpen hD hx.2) h1.isIdentification⟩
  obtain ⟨U, hU, hU'⟩ := MetricBundle.exists_isCovered_of_dense (F := F.toMetricBundle)
    (F' := F'.toMetricBundle) (j := j) (U := fun _ => .refl ℝ ℍ[ℝ]) hd fun x hx => by
      obtain ⟨e, he, h1⟩ := h x hx
      obtain ⟨W, hW, hW1⟩ := h1.exists_isCovered
      exact ⟨e, W, he, hW, fun y hy hy' => hW1 y ⟨hy, hy'⟩⟩
  obtain ⟨S, R, ⟨hS, hSm⟩, hRm, hlift, hRU, h1⟩ := hU'.exists_measurable hj
  have hreg {x : X'} (hx : x ∈ D) : lift x ∈ (regular : Set (Cover I' X')) :=
    hr (by rwa [mem_preimage, proj_lift])
  have hone {x : X'} (hx : x ∈ j.source) (hxD : x ∈ D) : S (j x) = 1 ∧ R (j x) = .refl ℝ ℍ[ℝ] := by
    constructor
    · obtain ⟨e, W, he, h2⟩ := hlift x hx
      obtain ⟨e₁, h₁⟩ := hFD x ⟨hx, hxD⟩
      have h3 := he.toIsLift.derivMatrix_eq T' T he.lift_mem_source (hreg hxD) (e₁ := e₁) (by
        rw [proj_lift]
        exact h₁.toIsLift.congr fun y hy => ⟨(h₁.proj_mem_source hy).1, rfl⟩)
      rw [proj_lift] at h3
      rw [← h2, h3]
      exact T.cover.eq_of_sum_smul_frame_eq (x := e₁ (lift x)) fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e₁ _ i).symm.trans
          ((h₁.mfderiv_frame i h₁.lift_mem_source (mem_insert _ _)).trans
            (by simp [Matrix.one_apply]))
    · have h2 := hRU (lift x) (hreg hxD) (by rwa [proj_lift])
      rwa [proj_lift, hU x hx hxD] at h2
  have hcov : F'.toMetricBundle.IsCovered F.toMetricBundle j (R ∘ j) := fun x hx => by
    obtain ⟨e, W, he, -⟩ := hlift x hx
    exact ⟨e, W, he⟩
  have hmul (y : X) (p q : ℍ[ℝ]) : R y (p * q) = R y p * R y q := by
    by_cases hy : y ∈ j.target
    · have h2 := map_mul_of_dense hd hcov (fun x hx hxD p q => by
        rw [Function.comp_apply, (hone hx hxD).2]
        rfl) (j.map_target hy) p q
      rwa [Function.comp_apply, j.right_inv hy] at h2
    · rw [(h1 y hy).2]
      rfl
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix (F := F) (F' := F') hj.isPositive
    (fun x => hmul (j x)) hlift
  have hbD {x : X'} (hx : x ∈ j.source) (hxD : x ∈ D) : b x = 0 := by
    refine PiLp.ext fun i => InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie
      (hb.re_eq_zero _ i) fun v => ?_
    obtain ⟨e, W, C, c, he⟩ := hb.exists_lift hx
    obtain ⟨e₁, h₁, h2⟩ := h x hx
    obtain ⟨hW, hC, hc⟩ := he.apply_eq he.lift_mem_source (mem_insert _ _)
    rw [proj_lift] at hW hC hc
    -- a section with the value `v`
    set k := T.cover.index (e (lift x))
    let φ (z : Cover I X) : ℍ[ℝ] := (F.cover.turn k z).symm (F.cover.turn k (e (lift x)) v)
    have hφ : F.cover.IsSmoothAt φ (e (lift x)) :=
      (contMDiffAt_const (c := F.cover.turn k (e (lift x)) v)).congr_of_eventuallyEq
        (.of_forall fun z => (F.cover.turn k z).apply_symm_apply _)
    have hφv : φ (e (lift x)) = v := (F.cover.turn k _).symm_apply_apply v
    have h3 := he.isBundleMap.deriv_comp i he.lift_mem_source hφ.isDiffAt
    have h4 := deriv_comp_of_isLift he.toIsLift h₁ (hD.preimage continuous_proj)
      (by rwa [mem_preimage, proj_lift]) (hreg hxD) h2.isIdentification hφ.isDiffAt i
    have h5 : (fun z => (W z).symm (φ (e z))) =ᶠ[𝓝 (lift x)] φ ∘ e := by
      filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
        (hD.preimage continuous_proj).mem_nhds (by rwa [mem_preimage, proj_lift])] with z hz hzD
      rw [(he.apply_eq hz (.inr (hr hzD))).1, (hone (he.proj_mem_source hz) hzD).2]
      rfl
    have h6 := ((InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq h5 i).trans
      h4).symm.trans h3
    rw [hW, hC, hc, (hone hx hxD).1, (hone hx hxD).2, hφv] at h6
    simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at h6
    exact sub_eq_self.1 h6.symm
  have hb0 {x : X'} (hx : x ∈ j.source) : b x = 0 := by
    have h2 := tendsto_nhds_unique_of_frequently_eq
      (hb.isSmoothAt_shift hx).continuousAt.tendsto (tendsto_const_nhds (x := 0))
      (((mem_closure_iff_frequently.1 (hd (lift x))).and_eventually
        ((j.open_source.preimage continuous_proj).mem_nhds
          (by rwa [mem_preimage, proj_lift]))).mono fun y hy => by
            rw [InstantonKnot.MetricBundle.read, Function.comp_apply, hbD hy.2 hy.1, map_zero])
    rw [InstantonKnot.MetricBundle.read, Function.comp_apply, proj_lift] at h2
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h2
  have hR (k : T.cover.Index) (p : ℍ[ℝ]) : @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ])
      fun y => F.cover.turn k y ((R (proj y)).symm.symm p) := by
    borelize X (Cover I X) ℍ[ℝ]
    exact (F.cover.stronglyMeasurable_turn k
      ((hRm p).comp continuous_proj.measurable).stronglyMeasurable).measurable
  have hR' (y : X) (p q : ℍ[ℝ]) : (R y).symm (p * q) = (R y).symm p * (R y).symm q :=
    (R y).injective (by simp [hmul])
  refine ⟨S, hS, hSm, fun y => (R y).symm, hR, hR',
    (hb.regauge (R := fun y => (R y).symm) hS hSm hR hR').isIdentification fun x hx =>
      ⟨LinearIsometryEquiv.self_trans_symm _, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
        (Matrix.mem_specialOrthogonalGroup_iff.1 (hS (j x))).1, hb0 hx⟩, fun y hy => ?_⟩
  by_cases hyj : y ∈ j.target
  · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hyj, j.right_inv hyj⟩
    obtain ⟨h2, h3⟩ := hone hx (hy x hx rfl)
    exact ⟨h2, congrArg LinearIsometryEquiv.symm h3⟩
  · obtain ⟨h2, h3⟩ := h1 y hyj
    exact ⟨h2, congrArg LinearIsometryEquiv.symm h3⟩

end FurtherProofs.Orbifold
