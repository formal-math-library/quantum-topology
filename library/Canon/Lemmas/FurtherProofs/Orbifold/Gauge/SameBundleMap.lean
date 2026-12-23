/-
Maps of bundles over orbifolds with the same isomorphisms of the fibres.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field

/-!
# Maps of bundles with the same isomorphisms of the fibres

At regular points a map of bundles is determined by the isomorphisms of the fibres: they fix its
matrices and the difference of the connections.  If this difference vanishes there, it is zero
everywhere.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isBundleMap_regauge`: the identity with other frames
  and other identifications of the fibres.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.eq_of_regular`: regular points.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.shift_eq_zero`: differences which vanish at
  the regular points.
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Set Manifold Filter

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **Other frames and other identifications of the fibres**: the identity is a map of bundles. -/
theorem isBundleMap_regauge (F : QuaternionBundle T) {S : X → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel X] fun x => S x i j) {R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hR : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
      F.cover.turn k y ((R (proj y)).symm p))
    (hmul : ∀ x p q, R x (p * q) = R x p * R x q) :
    (F.regauge hS hm R hR hmul).IsBundleMap F (.refl X) (fun x => (R x).symm) S 0 where
  exists_lift {x} _ := by
    have h1 (x : X) (p q : ℍ[ℝ]) : (R x).symm (p * q) = (R x).symm p * (R x).symm q :=
      (R x).injective (by simp [hmul])
    refine ⟨_, fun y => (R (proj y)).symm, fun y => S (proj y), 0, isLift_refl x, ⟨
      contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun {y} i _ => ?_, fun y => h1 (proj y),
        fun k l y _ hk hl => ?_, fun _ _ => rfl, fun {y φ} i _ _ => ?_⟩,
          fun _ _ => ⟨rfl, rfl, rfl⟩⟩
    · show mfderiv I I id y (∑ l, S (proj y) i l • T.cover.frame l y) = _
      rw [mfderiv_id]
      rfl
    · refine (F.cover.contMDiffAt_change hk hl).congr_of_eventuallyEq (.of_forall fun z => ?_)
      exact ContinuousLinearMap.ext fun p =>
        congrArg (F.cover.turn k z) ((R (proj z)).symm_apply_apply _)
    · refine (F.cover.deriv_regauge (S := S ∘ proj) (fun y => hS (proj y)) (fun i j =>
        (hm i j).comp continuous_proj.borel_measurable) (R ∘ proj) hR i φ y).trans ?_
      refine (sub_eq_self.2 ?_).symm
      exact (congrArg₂ (· - ·) (zero_mul _) (mul_zero _)).trans (sub_zero 0)
  map_mul x p q := (R x).injective (by simp [hmul])
  re_eq_zero _ _ := rfl

end

namespace IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U U' : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B B' : X' → Matrix (Fin n) (Fin n) ℝ} {b b' : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : F'.IsBundleMap F j U B b) {x : X'} (hx : x ∈ j.source)
include h hx

/-- **At regular points** the matrices and the difference of the connections are determined by the
isomorphisms of the fibres. -/
theorem eq_of_regular (h' : F'.IsBundleMap F j U' B' b')
    (hr : lift x ∈ (regular : Set (Cover I' X')))
    (hU : ∀ y ∈ j.source, lift y ∈ (regular : Set (Cover I' X')) → U y = U' y) :
    B x = B' x ∧ b x = b' x := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  obtain ⟨e', W', C', c', he'⟩ := h'.exists_lift hx
  have hB : B x = B' x := by
    have h1 := he.toIsLift.derivMatrix_eq T' T he.lift_mem_source hr (e₁ := e')
    rw [proj_lift] at h1
    rw [← he.derivMatrix_eq, ← he'.derivMatrix_eq, h1 he'.toIsLift]
  refine ⟨hB, PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)⟩
  · rw [Quaternion.re_sub, h.re_eq_zero, h'.re_eq_zero, sub_zero]
  have h2 : lift (j x) ∈ (regular : Set (Cover I X)) := by
    rw [← he.apply_lift]
    exact (he.mem_regular_iff he.lift_mem_source).2 hr
  obtain ⟨u, hu, h3⟩ := F.exists_read_eventuallyEq h2 (T.cover.mem_source_index _)
    (F.cover.turn (T.cover.index (lift (j x))) (lift (j x)) (U x v))
  have h4 : u (j x) = U x v := by
    have h5 := (F.cover.turn _ _).injective h3.self_of_nhds
    rwa [Function.comp_apply, proj_lift] at h5
  have h5 : (fun y => (U y).symm (u (j y))) =ᶠ[𝓝 x] fun y => (U' y).symm (u (j y)) := by
    have h6 : ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I' X')) := by
      have h7 := (isOpenMap_proj (I := I') (X := X')).map_nhds_eq (x := lift x)
        continuous_proj.continuousAt
      rw [proj_lift] at h7
      rw [← h7, eventually_map]
      filter_upwards [isOpen_regular.mem_nhds hr] with z hz using lift_mem_regular_iff.2 hz
    filter_upwards [h6, j.open_source.mem_nhds hx] with y hy hyj
    rw [hU y hyj hy]
  have h6 := h.deriv_comp i hx (hu.isSmoothAt _).isDiffAt
  have h7 := h'.deriv_comp i hx (hu.isSmoothAt _).isDiffAt
  rw [← MetricBundle.deriv_congr_of_eventuallyEq h5, h6, ← hB, ← hU x hx hr, h4,
    LinearIsometryEquiv.symm_apply_apply] at h7
  have h8 := sub_right_inj.1 h7
  rw [Ring.lie_def, Ring.lie_def] at h8
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h8, sub_self]

omit [I.Boundaryless] [T2Space X] in
/-- A difference of connections which vanishes at the regular points is zero. -/
theorem shift_eq_zero (h0 : ∀ᶠ y in 𝓝 x, lift y ∈ (regular : Set (Cover I' X')) → b y = 0) :
    b x = 0 := by
  have h1 := OrbifoldSpace.eq_of_eventually_regular (h.isSmoothAt_shift hx).continuousAt
    (continuousAt_const (y := 0)) ?_
  · rw [InstantonKnot.MetricBundle.read, Function.comp_apply, proj_lift] at h1
    exact (LinearIsometryEquiv.map_eq_zero_iff _).1 h1
  · have h2 : ∀ᶠ y : Cover I' X' in 𝓝 (lift x), lift (proj y) ∈ (regular : Set (Cover I' X')) →
        b (proj y) = 0 :=
      (continuous_proj.tendsto' _ _ (proj_lift x)).eventually h0
    filter_upwards [h2] with y hy hr
    rw [InstantonKnot.MetricBundle.read, Function.comp_apply, hy (lift_mem_regular_iff.2 hr),
      map_zero]

end IsBundleMap

end FurtherProofs.Orbifold.QuaternionBundle
