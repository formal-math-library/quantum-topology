import Canon.Lemmas.DefectTQFT.AGS.CiliumEnd
import Canon.Lemmas.FurtherTheory.FatGraph.AnnulusExample
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# The two ends of an annulus

The plane carries the fat graph of one annulus with the cilium in either plaquette: in the disc, and
in the disc round the marked point.  An inversion exchanges the two.

## Main results

* `FurtherTheory.FatGraph.exists_annulus_cilium`
-/

open Set Function Metric Topology FactorizationHomology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FatGraph

open DefectTQFT.AGS

namespace Annulus

/-- The reflection in an axis followed by a dilation. -/
def dilate : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Submodule.span ℝ {EuclideanSpace.single 0 (1 : ℝ)})ᗮ.reflection.toContinuousLinearEquiv.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (3 : ℝ) (by norm_num)))

theorem norm_dilate (v : EuclideanSpace ℝ (Fin 2)) : ‖dilate v‖ = 3 * ‖v‖ := by
  show ‖(3 : ℝ) • (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})ᗮ.reflection v‖ = _
  rw [norm_smul, LinearIsometryEquiv.norm_map]
  norm_num

theorem det_dilate : LinearMap.det dilate.toLinearEquiv.toLinearMap < 0 := by
  have h : dilate.toLinearEquiv.toLinearMap = (3 : ℝ) •
      (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})ᗮ.reflection.toLinearMap := rfl
  rw [h, LinearMap.det_smul, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (by simp)]
  norm_num

/-- The inversion that exchanges the boundary circles of the annulus `1 < ‖x‖ < 3` and keeps the
orientation. -/
def exchange (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  dilate (EuclideanGeometry.inversion 0 1 v)

theorem norm_exchange (v : EuclideanSpace ℝ (Fin 2)) : ‖exchange v‖ = 3 / ‖v‖ := by
  have h : ‖EuclideanGeometry.inversion (0 : EuclideanSpace ℝ (Fin 2)) 1 v‖ = ‖v‖⁻¹ := by
    simpa using EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 2)) v 1
  rw [exchange, norm_dilate, h, div_eq_mul_inv]

theorem exchange_exchange {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    exchange (exchange v) = v := by
  let R := (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})ᗮ.reflection
  have h : ∀ w : EuclideanSpace ℝ (Fin 2), exchange w = (3 * (1 / ‖w‖) ^ 2) • R w := fun w => by
    show (3 : ℝ) • R (EuclideanGeometry.inversion 0 1 w) = _
    rw [EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      map_smul, smul_smul]
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [h (exchange v), norm_exchange, h v, map_smul, smul_smul, Submodule.reflection_reflection]
  refine Eq.trans (congrArg (· • v) ?_) (one_smul ℝ v)
  field_simp

theorem exchange_injective : Injective exchange :=
  dilate.injective.comp (EuclideanGeometry.inversion_injective 0 one_ne_zero)

theorem isLocalDiffeomorphAt_exchange {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ exchange v := by
  let i : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := EuclideanGeometry.inversion 0 1
  have hne : MapsTo i {0}ᶜ {0}ᶜ := fun y hy h =>
    hy ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
  have hsm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ i {0}ᶜ :=
    ContDiffOn.contMDiffOn fun y hy =>
      (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy).contDiffWithinAt
  have h : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ i v :=
    ⟨{  toFun := i
        invFun := i
        source := {0}ᶜ
        target := {0}ᶜ
        map_source' := fun _ h => hne h
        map_target' := fun _ h => hne h
        left_inv' := fun y _ => EuclideanGeometry.inversion_inversion 0 one_ne_zero y
        right_inv' := fun y _ => EuclideanGeometry.inversion_inversion 0 one_ne_zero y
        open_source := isOpen_compl_singleton
        open_target := isOpen_compl_singleton
        contMDiffOn_toFun := hsm
        contMDiffOn_invFun := hsm }, hv, fun _ _ => rfl⟩
  exact IsLocalDiffeomorphAt.comp (𝓡 2) _ h (dilate.toDiffeomorph.isLocalDiffeomorph _)

theorem preservesAt_exchange {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      exchange v := by
  have h := (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff dilate).2 det_dilate
    (EuclideanGeometry.inversion 0 1 v)
  refine Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.preservesAt_neg_left_iff.2 h)
    (Manifold.Orientation.preservesAt_neg_inversion _ hv)
    (dilate.differentiableAt.mdifferentiableAt) (Manifold.mdifferentiableAt_inversion hv)

/-- The plaquette of a point inside the annulus is the disc. -/
theorem isCompact_component {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) :
    IsCompact (connectedComponentIn (ball 0 3 \ closedBall 0 1)ᶜ v) := by
  have hF : IsClosed (ball (0 : EuclideanSpace ℝ (Fin 2)) 3 \ closedBall 0 1)ᶜ :=
    (isOpen_ball.sdiff isClosed_closedBall).isClosed_compl
  have hvF : v ∈ (ball 0 3 \ closedBall 0 1)ᶜ := fun h => h.2 (mem_closedBall_zero_iff.2 hv)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset ?_ ?_
  · rw [connectedComponentIn_eq_image hvF]
    exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
      isClosed_closedBall.isOpen_compl (disjoint_compl_right.mono_left ball_subset_closedBall)
      (fun w hw => ?_) ⟨v, mem_connectedComponentIn hvF, ?_⟩).trans ball_subset_closedBall
    · have h := connectedComponentIn_subset _ _ hw
      simp only [mem_compl_iff, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_and,
        not_not, mem_union] at h ⊢
      by_contra! hh
      linarith [h (by linarith [hh.2])]
    · rw [mem_ball_zero_iff]
      linarith

/-- That of a point outside holds the marked point. -/
theorem not_isCompact_component {v : EuclideanSpace ℝ (Fin 2)} (hv : 3 ≤ ‖v‖) :
    ¬ IsCompact (connectedComponentIn (ball 0 3 \ closedBall 0 1)ᶜ v) := by
  intro h
  obtain ⟨C, hC⟩ := h.isBounded.exists_norm_le
  have hout : IsPreconnected {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ ∈ Ici (3 : ℝ)} :=
    isPreconnected_norm_mem isPreconnected_Ici fun t (ht : 3 ≤ t) =>
      show (0 : ℝ) < t by linarith
  have hsub := hout.subset_connectedComponentIn (F := (ball 0 3 \ closedBall 0 1)ᶜ)
    (show v ∈ _ from hv) fun w (hw : 3 ≤ ‖w‖) h => by linarith [mem_ball_zero_iff.1 h.1]
  have hx : ‖EuclideanSpace.single (0 : Fin 2) (|C| + 3)‖ = |C| + 3 := by
    simp [abs_of_nonneg (show (0 : ℝ) ≤ |C| + 3 by positivity)]
  have := hC _ (hsub (show ‖EuclideanSpace.single (0 : Fin 2) (|C| + 3)‖ ∈ Ici (3 : ℝ) by
    rw [hx]
    exact le_add_of_nonneg_left (abs_nonneg C)))
  rw [hx] at this
  linarith [le_abs_self C]

variable {o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
  {e : FatGraph (standardPattern 0 1) o} (hr : range e.toMap = ball 0 3 \ closedBall 0 1)
include hr

/-- A circle within the annulus is left by the cilium to one side. -/
theorem exists_side : ∃ s ∈ Ico (1 / 2 : ℝ) 1,
    (∀ t : Ioo (0 : ℝ) 1, s < t → ‖e.toMap (ray _ t)‖ < √3) ∨
      ∀ t : Ioo (0 : ℝ) 1, s < t → √3 < ‖e.toMap (ray _ t)‖ := by
  have h1 : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : √3 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  obtain ⟨s, hs, h⟩ := exists_tail e (isCompact_sphere 0 √3) fun v hv => by
    rw [mem_sphere_zero_iff_norm] at hv
    rw [hr]
    exact ⟨by rw [mem_ball_zero_iff, hv]; exact h3, by
      rw [mem_closedBall_zero_iff, hv]; exact h1.not_ge⟩
  have hc : IsPreconnected {t : Ioo (0 : ℝ) 1 | s < t} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_Ioo (a := s) (b := 1) using 1
    ext t
    exact ⟨fun ⟨u, hu, hut⟩ => hut ▸ ⟨hu, u.2.2⟩, fun ht =>
      ⟨⟨t, by linarith [hs.1, ht.1], ht.2⟩, ht.1, rfl⟩⟩
  have hn := hc.image (fun t => ‖e.toMap (ray _ t)‖)
    (e.toMap.continuous.comp continuous_ray).norm.continuousOn
  refine ⟨s, hs, ?_⟩
  by_contra! hh
  obtain ⟨⟨t, ht, hle⟩, u, hu, hle'⟩ := hh
  obtain ⟨w, hw, hw'⟩ := hn.Icc_subset ⟨u, hu, rfl⟩ ⟨t, ht, rfl⟩ ⟨hle', hle⟩
  exact h w hw (mem_sphere_zero_iff_norm.2 hw')

/-- The cilium may end at the inner circle. -/
theorem closure_cilium_subset {s : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) 1)
    (h : ∀ t : Ioo (0 : ℝ) 1, s < t → ‖e.toMap (ray _ t)‖ < √3) :
    closure (e.toMap '' cilium (standardPattern 0 1)) ⊆ ball 0 3 := fun x hx => by
  by_cases hx' : x ∈ range e.toMap
  · exact (hr ▸ hx').1
  · have h3 : √3 < 3 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    refine closedBall_subset_ball h3 (closure_minimal ?_ isClosed_closedBall
      (mem_closure_tail hs.2 hx hx'))
    rintro _ ⟨t, ht, rfl⟩
    exact mem_closedBall_zero_iff.2 (h t ht).le

/-- Or at the outer one. -/
theorem not_closure_cilium_subset {s : ℝ} (hs : s ∈ Ico (1 / 2 : ℝ) 1)
    (h : ∀ t : Ioo (0 : ℝ) 1, s < t → √3 < ‖e.toMap (ray _ t)‖) :
    ¬ closure (e.toMap '' cilium (standardPattern 0 1)) ⊆ ball 0 3 := by
  have h1 : (1 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨x, hx, hx'⟩ := exists_end e hs
  have hn : √3 ≤ ‖x‖ := closure_minimal (t := {v : EuclideanSpace ℝ (Fin 2) | √3 ≤ ‖v‖}) (by
    rintro _ ⟨t, ht, rfl⟩
    exact (h t ht).le) (isClosed_le continuous_const continuous_norm) hx
  refine fun hsub => hx' (hr ▸ ⟨hsub (closure_mono ?_ hx), fun h' => ?_⟩)
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, mem_cilium_iff.2 ⟨t, hs.1.trans (le_of_lt ht), rfl⟩, rfl⟩
  · linarith [mem_closedBall_zero_iff.1 h']

end Annulus

open Annulus in
/-- **The fat graphs of one annulus in the plane with the cilium in either plaquette**: the first
ends in the disc inside the annulus, the second in the disc round the marked point. -/
theorem exists_annulus_cilium :
    ∃ e e' : FatGraph (standardPattern 0 1) (Manifold.Orientation.euclidean 2),
      range e.toMap = ball 0 3 \ closedBall 0 1 ∧ range e'.toMap = ball 0 3 \ closedBall 0 1 ∧
        closure (e.toMap '' cilium (standardPattern 0 1)) ⊆ ball 0 3 ∧
          ¬ closure (e'.toMap '' cilium (standardPattern 0 1)) ⊆ ball 0 3 := by
  obtain ⟨e, hr, -⟩ := exists_fatGraphEmbedding_annulus (Manifold.Orientation.euclidean 2)
  have h0 : ∀ m, 1 < ‖e.toMap m‖ ∧ ‖e.toMap m‖ < 3 := fun m => by
    obtain ⟨h, h'⟩ := hr ▸ mem_range_self (f := e.toMap) m
    exact ⟨not_le.1 fun h'' => h' (mem_closedBall_zero_iff.2 h''), mem_ball_zero_iff.1 h⟩
  have hne : ∀ m, e.toMap m ≠ 0 := fun m h => by
    have := (h0 m).1
    rw [h, norm_zero] at this
    linarith
  obtain ⟨he, hd, ho, hc, hp⟩ := e.isFatGraphEmbedding
  have hd' : IsLocalDiffeomorph (orthantCorners ∅) (𝓡 2) ∞ (exchange ∘ e.toMap) := fun m =>
    IsLocalDiffeomorphAt.comp (𝓡 2) _ (hd m) (isLocalDiffeomorphAt_exchange (hne m))
  have hr' : range (exchange ∘ e.toMap) = range e.toMap := by
    have hsub : ∀ v, 1 < ‖v‖ ∧ ‖v‖ < 3 → exchange v ∈ range e.toMap := fun v hv => by
      have h1 : 0 < ‖v‖ := by linarith [hv.1]
      rw [hr]
      refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
      · rw [norm_exchange, div_lt_iff₀ h1]
        linarith [hv.1]
      · rw [mem_closedBall_zero_iff, norm_exchange, div_le_iff₀ h1] at h
        linarith [hv.2]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨m, rfl⟩
      exact hsub _ (h0 m)
    · rintro _ ⟨m, rfl⟩
      obtain ⟨m', hm'⟩ := hsub _ (h0 m)
      exact ⟨m', (congrArg exchange hm').trans (exchange_exchange (hne m))⟩
  let e' : FatGraph (standardPattern 0 1) (Manifold.Orientation.euclidean 2) :=
    { toMap := ⟨exchange ∘ e.toMap, hd'.contMDiff.continuous⟩
      isFatGraphEmbedding := ⟨.of_continuous_injective_isOpenMap hd'.contMDiff.continuous
        (exchange_injective.comp he.injective) hd'.isOpenMap, hd', fun m =>
          Manifold.Orientation.PreservesAt.comp (f := e.toMap) (g := exchange)
            (preservesAt_exchange (hne m)).neg (ho m)
            ((isLocalDiffeomorphAt_exchange (hne m)).mdifferentiableAt (by simp))
            ((hd m).mdifferentiableAt (by simp)), by
          show IsCompact (closure (range (exchange ∘ e.toMap)))
          rwa [hr'], by
          show ∀ x ∈ (range (exchange ∘ e.toMap))ᶜ,
            IsPlaquette ↥(connectedComponentIn (range (exchange ∘ e.toMap))ᶜ x)
          rwa [hr']⟩ }
  have hr₂ : range e'.toMap = ball 0 3 \ closedBall 0 1 := hr'.trans hr
  have hn : ∀ m, ‖e'.toMap m‖ = 3 / ‖e.toMap m‖ := fun m => norm_exchange _
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨s, hs, h | h⟩ := exists_side hr
  · refine ⟨e, e', hr, hr₂, closure_cilium_subset hr hs h,
      not_closure_cilium_subset hr₂ hs fun t ht => ?_⟩
    rw [hn, lt_div_iff₀ (by linarith [(h0 (ray _ t)).1])]
    have := h t ht
    have : 0 < √3 := by positivity
    nlinarith
  · refine ⟨e', e, hr₂, hr, closure_cilium_subset hr₂ hs fun t ht => ?_,
      not_closure_cilium_subset hr hs h⟩
    rw [hn, div_lt_iff₀ (by linarith [(h0 (ray _ t)).1])]
    have := h t ht
    have : 0 < √3 := by positivity
    nlinarith

end FurtherTheory.FatGraph
