/-
Isomorphisms of bundles over an orbifold are isomorphisms over its regular part.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections

/-!
# Maps of bundles over the regular part

An isomorphism of two bundles of quaternion algebras over an orbifold, which may have another metric
for each of them, is one over the regular part, with the same matrices between the frames and the
same difference of the reference connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.onRegular_frame`: the frames.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.onRegular`: the restriction.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T T' : MetricFrame I X n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B : X → Matrix (Fin n) (Fin n) ℝ} {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [I.Boundaryless] in
/-- The matrices between the frames of the regular part. -/
theorem QuaternionBundle.IsBundleMap.onRegular_frame
    (h : F'.IsBundleMap F (.refl X) U B b) (i : Fin n) (x : RegularPart I X) :
    T'.onRegular.frame i x = ∑ l, B x.1 i l • T.onRegular.frame l x := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift (mem_univ x.1)
  obtain ⟨O, hO, hxO, -, hinj⟩ := exists_injOn_proj x.2
  have h1 : e =ᶠ[𝓝 (lift x.1)] id := by
    have h2 := (e.continuousAt he.lift_mem_source).eventually_mem (hO.mem_nhds
      (by rw [he.apply_lift]; exact hxO))
    filter_upwards [hO.mem_nhds hxO, h2, e.open_source.mem_nhds he.lift_mem_source]
      with y hy hy' hye using hinj hy' hy (he.proj_apply hye)
  have h2 := he.isBundleMap.mfderiv_frame i he.lift_mem_source
  rw [h1.mfderiv_eq, mfderiv_id, (he.apply_eq he.lift_mem_source (mem_insert _ _)).2.1] at h2
  have h3 {y : Cover I X} (hy : y = lift x.1) (l : Fin n) :
      (T.cover.frame l y : E) = T.cover.frame l (lift x.1) := by rw [hy]
  refine h2.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [proj_lift]
  exact congrArg (B x.1 i l • · : E → E) (h3 he.apply_lift l)

/-- **The restriction of a map of bundles to the regular part.** -/
theorem QuaternionBundle.IsBundleMap.onRegular (h : F'.IsBundleMap F (.refl X) U B b)
    (hT : T'.IsPositive T (.refl X)) :
    F'.onRegular.IsBundleMap F.onRegular (.refl (RegularPart I X)) (fun x => U x.1)
      (fun x => B x.1) fun x => b x.1 := by
  -- sections over the regular part, extended by zero
  have he (φ : RegularPart I X → ℍ[ℝ]) : extend val φ 0 ∘ val = φ :=
    extend_comp isOpenEmbedding_val.injective φ 0
  have hs {φ : RegularPart I X → ℍ[ℝ]} {x : RegularPart I X} (hφ : F.onRegular.IsSmoothAt φ x) :
      F.IsSmoothAt (extend val φ 0) x.1 := by
    refine F.isBelow_onRegular.isSmoothAt_comp_iff.1 ?_
    rwa [he]
  have hs' (φ : RegularPart I X → ℍ[ℝ]) : (fun y : RegularPart I X => (U y.1).symm (φ y)) =
      (fun y => (U y).symm (extend val φ 0 y)) ∘ val :=
    funext fun y => congrArg (U y.1).symm (congrFun (he φ) y).symm
  have hi (i : Fin n) (x : RegularPart I X) : mfderiv I I (OpenPartialHomeomorph.refl
      (RegularPart I X)) x (T'.onRegular.frame i x) = T'.onRegular.frame i x :=
    congrArg (fun L : E →L[ℝ] E => L (T'.onRegular.frame i x)) (mfderiv_id (I := I) (x := x))
  obtain ⟨B', b', hb⟩ := InstantonKnot.QuaternionBundle.exists_isBundleMap (F' := F'.onRegular)
    (F := F.onRegular) (j := .refl (RegularPart I X)) (U := fun x => U x.1)
    ⟨contMDiffOn_id, contMDiffOn_id, fun x _ => ⟨B x.1, h.det_pos hT (mem_univ x.1), fun i =>
      (hi i x).trans (h.onRegular_frame i x)⟩⟩
    (fun x => h.map_mul x.1) (InstantonKnot.MetricBundle.isCovered_of_forall fun φ x _ hφ => by
      refine (congrArg (F'.onRegular.IsSmoothAt · x) (hs' φ)).mpr ?_
      exact F'.isBelow_onRegular.isSmoothAt_comp_iff.2 (h.isSmoothAt_comp (mem_univ _) (hs hφ)))
  have hB : B' = fun x => B x.1 := funext fun x => T.onRegular.eq_of_sum_smul_frame_eq fun i =>
    (hb.mfderiv_frame i (mem_univ x)).symm.trans ((hi i x).trans (h.onRegular_frame i x))
  have hb' : b' = fun x => b x.1 := by
    funext x
    refine PiLp.ext fun i => sub_eq_zero.1
      (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun v => ?_)
    · rw [Quaternion.re_sub, hb.re_eq_zero, h.re_eq_zero, sub_zero]
    -- a section with the value `v`
    set k := T.onRegular.index x
    set φ : RegularPart I X → ℍ[ℝ] := fun y =>
      (F.onRegular.turn k y).symm (F.onRegular.turn k x (U x.1 v))
    have hφ : F.onRegular.IsSmoothAt φ x :=
      (InstantonKnot.MetricBundle.isSmoothAt_iff (T.onRegular.mem_source_index x)).2
        ((contMDiffAt_const (c := F.onRegular.turn k x (U x.1 v))).congr_of_eventuallyEq
          (.of_forall fun y => (F.onRegular.turn k y).apply_symm_apply _))
    have hv : (U x.1).symm (φ x) = v := by simp [φ]
    have h1 := hb.deriv_comp i (mem_univ x) hφ.isDiffAt
    have h2 := h.deriv_comp i (mem_univ x.1) (hs hφ).isDiffAt
    have h3 := F'.isBelow_onRegular.deriv_comp (h.isSmoothAt_comp (mem_univ _) (hs hφ)).isDiffAt i
    have h4 (l : Fin n) := F.isBelow_onRegular.deriv_comp (hs hφ).isDiffAt l
    have h5 : extend val φ 0 x.1 = φ x := congrFun (he φ) x
    simp only [he] at h4
    have h6 := h1.symm.trans ((congrArg (F'.onRegular.deriv i · x) (hs' φ)).trans (h3.trans h2))
    simp only [hB, OpenPartialHomeomorph.refl_apply, id_eq, ← h4, h5, hv] at h6
    rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm]
    exact sub_eq_zero.2 (sub_right_inj.1 h6)
  rwa [hB, hb'] at hb

end FurtherProofs.Orbifold
