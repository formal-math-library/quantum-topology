/-
Bundles over orbifolds which are given ones along disjoint isometric pieces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.EqualFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugePieces
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Bundles which are given along isometric pieces

Let disjoint open pieces of an orbifold with a bundle be isometric to other orbifolds with bundles.
After a change of the frames, of the fibres and of the reference connection the bundle is the given
one on smaller pieces.  The metric does not change, and the frames are determined up to
identifications.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_of_isometries`: the bundle.
* `FurtherProofs.Orbifold.MetricFrame.IsIdentification.regauge`: frames which are turned on a
  piece.
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Set Manifold Filter Function
open FurtherProofs.InstantonKnot (formMap formMap_one_id)

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}

/-- **Turned frames** are identified by the identity if they are so where they are turned, and the
frames which are not turned are identified. -/
theorem MetricFrame.IsIdentification.regauge {T₀ T : MetricFrame I X n}
    {S₀ S : X → Matrix (Fin n) (Fin n) ℝ} (h : T₀.IsIdentification T (.refl X))
    (hS₀ : ∀ x, S₀ x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm₀ : ∀ i l, Measurable[borel X] fun x => S₀ x i l)
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i l, Measurable[borel X] fun x => S x i l) {O : Set X} {hO : IsOpen O}
    (h₁ : (T₀.regauge S₀ hS₀ hm₀).IsIdentification (T.regauge S hS hm) (.ofSet O hO))
    (hoff : ∀ x, x ∉ O → S₀ x = 1 ∧ S x = 1) :
    (T₀.regauge S₀ hS₀ hm₀).IsIdentification (T.regauge S hS hm) (.refl X) := fun x _ => by
  by_cases hx : x ∈ O
  · obtain ⟨e, he⟩ := h₁ x hx
    exact ⟨e, he.toIsLift.congr fun y _ => ⟨mem_univ _, rfl⟩, he.mfderiv_frame⟩
  obtain ⟨e, he⟩ := h x (mem_univ x)
  refine ⟨e, he.toIsLift, fun i {z} hz hzr => ?_⟩
  by_cases hzO : proj z ∈ O
  swap
  · refine Eq.trans ?_ ((he.mfderiv_frame i hz hzr).trans ?_)
    · show mfderiv I I e z (∑ l, S₀ (proj z) i l • T₀.cover.frame l z) = _
      simp [(hoff _ hzO).1, Matrix.one_apply]
    · show _ = ∑ l, S (proj (e z)) i l • T.cover.frame l (e z)
      rw [show proj (e z) = proj z from he.proj_apply hz]
      simp [(hoff _ hzO).2, Matrix.one_apply]
  have hr : z ∈ regular := hzr.resolve_left fun h => hx (by rwa [h, proj_lift] at hzO)
  obtain ⟨e', he'⟩ := h₁ _ hzO
  set T₀' := T₀.regauge S₀ hS₀ hm₀
  set T' := T.regauge S hS hm
  have h1 := he.toIsLift.derivMatrix_eq T₀' T' hz hr
    (he'.toIsLift.congr fun y _ => ⟨mem_univ _, rfl⟩)
  have h2 : T₀'.cover.derivMatrix T'.cover e' (lift (proj z)) = 1 :=
    T'.cover.eq_of_sum_smul_frame_eq (x := e' (lift (proj z))) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T₀'.cover T'.cover e' _ i).symm.trans
        ((he'.mfderiv_frame i he'.lift_mem_source (mem_insert _ _)).trans
          (by simp [Matrix.one_apply]))
  refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T₀'.cover T'.cover e z i).trans ?_
  rw [h1.trans h2]
  simp [Matrix.one_apply]

variable [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {κ : Type*} [Finite κ] {Y : κ → Type*} [∀ k, TopologicalSpace (Y k)]
  [∀ k, OrbifoldSpace I' (Y k)] {T : MetricFrame I X n} {F : QuaternionBundle T}
  {T' : ∀ k, MetricFrame I' (Y k) n} {F' : ∀ k, QuaternionBundle (T' k)}
  {j : ∀ k, OpenPartialHomeomorph (Y k) X} {U : ∀ k, Y k → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B : ∀ k, Y k → Matrix (Fin n) (Fin n) ℝ} {b : ∀ k, Y k → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {χ : X → ℝ}

/-- **A bundle which is the given one along isometric pieces**, where the cut-off function `χ` is
one.  It is the old bundle with other frames, fibres and another reference connection, and nothing
changes off the pieces.  The frames and the fibres are the given ones along all of the pieces. -/
theorem QuaternionBundle.exists_isBundleMap_of_isometries
    (h : ∀ k, (F' k).IsBundleMap F (j k) (U k) (B k) (b k))
    (hB : ∀ k, ∀ x ∈ (j k).source, B k x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hd : Pairwise (onFun Disjoint fun k => (j k).target)) (hχ : IsSmoothFunction I χ)
    (hχj : tsupport χ ⊆ ⋃ k, (j k).target) :
    ∃ (S : X → Matrix (Fin n) (Fin n) ℝ)
      (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel X] fun x => S x i l) (F₁ : QuaternionBundle (T.regauge S hS hm))
      (R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      F₁.IsBundleMap F (.refl X) R S A ∧
        (∀ x, (∀ k, x ∉ (j k).target) → R x = .refl ℝ ℍ[ℝ] ∧ S x = 1 ∧ A x = 0) ∧
        (∀ k, ∀ x ∈ (j k).source, lift x ∈ (regular : Set (Cover I' (Y k))) → R (j k x) = U k x) ∧
        (∀ k, (T' k).IsIdentification (T.regauge S hS hm) (j k) ∧
          (F' k).toMetricBundle.IsCovered F₁.toMetricBundle (j k) fun _ => .refl ℝ ℍ[ℝ]) ∧
        ∀ k (s : Set (Y k)) (hs : IsOpen s), (∀ x ∈ s, χ (j k x) = 1) →
          (F' k).toMetricBundle.IsIdentification F₁.toMetricBundle ((j k).restrOpen s hs) := by
  classical
  have h1 (v : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      formMap 1 (LinearIsometryEquiv.refl ℝ ℍ[ℝ] : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v = v :=
    congrArg (fun L : _ →L[ℝ] _ => L v) formMap_one_id
  obtain ⟨S, hS, hm, R, hR, hRm, hb, hRU, hoff⟩ := exists_forall_isBundleMap (F := F) (F' := F')
    (j := j) (U := U) (fun k => (h k).isIsometry (hB k)) (fun k => (h k).map_mul)
    (fun k => (h k).isCovered) hd
  choose b' hb using hb
  set F₂ := F.regauge hS hm R hR hRm
  have hT (k : κ) : (T' k).IsIdentification (T.regauge S hS hm) (j k) :=
    (hb k).isIdentification_frame fun _ _ => rfl
  have h2 (k : κ) : F₂.IsBundleMap (F' k) (j k).symm (fun _ => .refl ℝ ℍ[ℝ]) (fun _ => 1)
      fun y => -b' k ((j k).symm y) := by
    have h3 := (hb k).symm (hT k).isPositive
    simp only [inv_one, h1] at h3
    exact h3
  let a (x : X) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
    if h : ∃ k, x ∈ (j k).target then -b' h.choose ((j h.choose).symm x) else 0
  have ha {k : κ} {x : X} (hx : x ∈ (j k).target) : a x = -b' k ((j k).symm x) := by
    have h : ∃ k, x ∈ (j k).target := ⟨k, hx⟩
    have hk : h.choose = k := by_contra fun hk => (hd hk).le_bot ⟨h.choose_spec, hx⟩
    rw [show a x = -b' h.choose ((j h.choose).symm x) from dif_pos h, hk]
  have ha' {x : X} (hx : ∀ k, x ∉ (j k).target) : a x = 0 := dif_neg (not_exists.2 hx)
  have hA : F₂.IsConnection fun x => χ x • a x := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩
    · by_cases hx : x ∈ tsupport χ
      · obtain ⟨k, hk⟩ := mem_iUnion.1 (hχj hx)
        refine (((h2 k).isSmoothAt_shift hk).smul (hχ.isSmoothFunctionAt x)
          ).congr_of_eventuallyEq ?_
        filter_upwards [(j k).open_target.mem_nhds hk] with y hy
        rw [ha hy]
      · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
        simp [hz]
    · by_cases hx : ∃ k, x ∈ (j k).target
      · obtain ⟨k, hk⟩ := hx
        simp [ha hk, (hb k).re_eq_zero]
      · simp [ha' (not_exists.1 hx)]
  have h3 : (F₂.recentre hA.1).IsBundleMap F (.refl X) (fun x => (R x).symm) S
      fun x => -(χ x • a x) := by
    have h3 := (F₂.isBundleMap_recentre hA).trans (F.isBundleMap_regauge hS hm hR hRm)
    simp only [OpenPartialHomeomorph.trans_refl, one_mul, LinearIsometryEquiv.refl_trans,
      Pi.zero_apply, map_zero, add_zero] at h3
    exact h3
  refine ⟨S, hS, hm, F₂.recentre hA.1, _, _, h3, fun x hx => ?_, fun k x hx hr => ?_,
    fun k => ⟨hT k, fun x hx => ?_⟩, fun k s hs hsχ => ?_⟩
  · rw [(hoff x hx).1, (hoff x hx).2, ha' hx, smul_zero, neg_zero]
    exact ⟨rfl, rfl, rfl⟩
  · have h4 := hRU k (lift x) hr (by rwa [proj_lift])
    rw [proj_lift] at h4
    exact congrArg LinearIsometryEquiv.symm h4
  · obtain ⟨e, W, he⟩ := (hb k).isCovered x hx
    exact ⟨e, W, he.toIsLift, he.isCovered, he.apply_eq⟩
  · refine (((hb k).recentre hA).restrOpen hs).isIdentification fun x hx => ⟨rfl, rfl, ?_⟩
    rw [hsχ x hx.2, one_smul, ha ((j k).map_source hx.1), (j k).left_inv hx.1]
    exact (congrArg (b' k x + ·) (h1 _)).trans (add_neg_cancel _)

end FurtherProofs.Orbifold
