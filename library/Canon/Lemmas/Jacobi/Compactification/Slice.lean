/-
Sets with smooth corner parametrisations.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Manifolds with corners inside a vector space

A subset of a normed space which near each of its points is the image of an open part of the
quadrant under a smooth map with a smooth left inverse on the space is a manifold with corners,
smoothly immersed by the inclusion.

## Main definitions

* `Jacobi.Compactification.CornerSlice`: such a parametrisation about a point.
* `Jacobi.Compactification.cornerChartedSpace`: the charts.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology Classical

noncomputable section

namespace Jacobi.Compactification

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V} {z₀ z₁ : V}

/-- A corner parametrisation of a set about a point. -/
structure CornerSlice (n : ℕ) (C : Set V) (z₀ : V) where
  /-- The coordinates. -/
  g : V → EuclideanSpace ℝ (Fin n)
  /-- The parametrisation. -/
  e : EuclideanSpace ℝ (Fin n) → V
  /-- The part of the space described. -/
  O : Set V
  /-- The coordinates used. -/
  U : Set (EuclideanSpace ℝ (Fin n))
  isOpen_O : IsOpen O
  mem_O : z₀ ∈ O
  isOpen_U : IsOpen U
  contDiffOn_g : ContDiffOn ℝ ∞ g O
  contDiffOn_e : ContDiffOn ℝ ∞ e U
  g_mem : ∀ z ∈ C ∩ O, g z ∈ U ∧ ∀ i, 0 ≤ g z i
  e_g : ∀ z ∈ C ∩ O, e (g z) = z
  e_mem : ∀ w ∈ U, (∀ i, 0 ≤ w i) → e w ∈ C ∩ O ∧ g (e w) = w

namespace CornerSlice

variable (S : CornerSlice n C z₀) (S' : CornerSlice n C z₁)

/-- The chart of a corner parametrisation. -/
def chart (hz : z₀ ∈ C) : OpenPartialHomeomorph C (EuclideanQuadrant n) where
  toFun z := (modelWithCornersEuclideanQuadrant n).symm (S.g z)
  invFun x := if h : S.e x.1 ∈ C then ⟨S.e x.1, h⟩ else ⟨z₀, hz⟩
  source := {z : C | (z : V) ∈ S.O}
  target := {x : EuclideanQuadrant n | x.1 ∈ S.U}
  map_source' z hz' := by
    obtain ⟨hU, hpos⟩ := S.g_mem z ⟨z.2, hz'⟩
    change ((modelWithCornersEuclideanQuadrant n).symm (S.g z)).1 ∈ S.U
    rwa [show ((modelWithCornersEuclideanQuadrant n).symm (S.g z)).1 = S.g z from
      (modelWithCornersEuclideanQuadrant n).right_inv ⟨⟨S.g z, hpos⟩, rfl⟩]
  map_target' x hx := by
    have h := (S.e_mem x.1 hx x.2).1
    change ((dite _ _ _ : C) : V) ∈ S.O
    rw [dif_pos h.1]
    exact h.2
  left_inv' z hz' := by
    obtain ⟨hU, hpos⟩ := S.g_mem z ⟨z.2, hz'⟩
    have hval : ((modelWithCornersEuclideanQuadrant n).symm (S.g z)).1 = S.g z :=
      (modelWithCornersEuclideanQuadrant n).right_inv ⟨⟨S.g z, hpos⟩, rfl⟩
    simp only [hval]
    rw [dif_pos (by rw [S.e_g z ⟨z.2, hz'⟩]; exact z.2)]
    exact Subtype.ext (S.e_g z ⟨z.2, hz'⟩)
  right_inv' x hx := by
    obtain ⟨h, hg⟩ := S.e_mem x.1 hx x.2
    simp only [dif_pos h.1, hg]
    exact (modelWithCornersEuclideanQuadrant n).left_inv x
  open_source := S.isOpen_O.preimage continuous_subtype_val
  open_target := S.isOpen_U.preimage continuous_subtype_val
  continuousOn_toFun := (modelWithCornersEuclideanQuadrant n).continuous_symm.comp_continuousOn
    (S.contDiffOn_g.continuousOn.comp continuous_subtype_val.continuousOn fun _ h => h)
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine (S.contDiffOn_e.continuousOn.comp continuous_subtype_val.continuousOn
      fun _ h => h).congr fun x hx => ?_
    simp only [Function.comp_apply, dif_pos (S.e_mem x.1 hx x.2).1.1]

theorem chart_apply_val (hz : z₀ ∈ C) {z : C} (h : (z : V) ∈ S.O) :
    (S.chart hz z).1 = S.g z :=
  (modelWithCornersEuclideanQuadrant n).right_inv
    ⟨⟨S.g z, (S.g_mem z ⟨z.2, h⟩).2⟩, rfl⟩

theorem coe_chart_symm (hz : z₀ ∈ C) {x : EuclideanQuadrant n} (h : x.1 ∈ S.U) :
    ((S.chart hz).symm x : V) = S.e x.1 := by
  change ((dite _ _ _ : C) : V) = S.e x.1
  rw [dif_pos (S.e_mem x.1 h x.2).1.1]

end CornerSlice

variable (S : ∀ z : C, CornerSlice n C (z : V))

/-- The charts of the parametrisations about all points. -/
@[reducible]
def cornerChartedSpace : ChartedSpace (EuclideanQuadrant n) C where
  atlas := range fun z => (S z).chart z.2
  chartAt z := (S z).chart z.2
  mem_chart_source z := (S z).mem_O
  chart_mem_atlas z := mem_range_self z

theorem mem_range_model_iff {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ range (modelWithCornersEuclideanQuadrant n) ↔ ∀ i, 0 ≤ y i :=
  ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩

theorem isManifold_cornerChartedSpace :
    letI := cornerChartedSpace S
    IsManifold (modelWithCornersEuclideanQuadrant n) ∞ C := by
  let := cornerChartedSpace S
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  set I := modelWithCornersEuclideanQuadrant n
  intro y hy
  obtain ⟨⟨hy₁, hy₂⟩, x, rfl⟩ := hy
  rw [I.left_inv] at hy₁ hy₂
  change x.1 ∈ (S a).U at hy₁
  change ((((S a).chart a.2).symm x : C) : V) ∈ (S b).O at hy₂
  have hcoe : ((S a).chart a.2).symm x = (S a).e x.1 := (S a).coe_chart_symm a.2 hy₁
  have hmem : (S a).e x.1 ∈ (S b).O := hcoe ▸ hy₂
  have hsmooth : ContDiffWithinAt ℝ ∞ ((S b).g ∘ (S a).e) univ x.1 :=
    (((S b).contDiffOn_g.contDiffAt ((S b).isOpen_O.mem_nhds hmem)).comp x.1
      ((S a).contDiffOn_e.contDiffAt ((S a).isOpen_U.mem_nhds hy₁))).contDiffWithinAt
  refine (hsmooth.mono (subset_univ _)).congr (fun y hy => ?_) ?_
  · obtain ⟨⟨hy₁', hy₂'⟩, x', rfl⟩ := hy
    rw [I.left_inv] at hy₁' hy₂'
    change x'.1 ∈ (S a).U at hy₁'
    change ((((S a).chart a.2).symm x' : C) : V) ∈ (S b).O at hy₂'
    simp only [Function.comp_apply, OpenPartialHomeomorph.coe_trans, I.left_inv]
    exact ((S b).chart_apply_val b.2 hy₂').trans
      (congrArg (S b).g ((S a).coe_chart_symm a.2 hy₁'))
  · change ((((S b).chart b.2) (((S a).chart a.2).symm (I.symm (I x)))) : EuclideanQuadrant n).1
      = (S b).g ((S a).e x.1)
    rw [I.left_inv]
    exact ((S b).chart_apply_val b.2 hy₂).trans (congrArg (S b).g hcoe)

/-- The extended chart about a point is the coordinate map. -/
theorem extChartAt_corner_apply (a : C) {z : C} (h : (z : V) ∈ (S a).O) :
    letI := cornerChartedSpace S
    extChartAt (modelWithCornersEuclideanQuadrant n) a z = (S a).g z :=
  (S a).chart_apply_val a.2 h

/-- The inverse of the extended chart is the parametrisation. -/
theorem coe_extChartAt_corner_symm (a : C) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (S a).U)
    (hpos : ∀ i, 0 ≤ y i) :
    letI := cornerChartedSpace S
    ((extChartAt (modelWithCornersEuclideanQuadrant n) a).symm y : V) = (S a).e y := by
  let := cornerChartedSpace S
  obtain ⟨x, rfl⟩ := mem_range_model_iff.2 hpos
  change ((((S a).chart a.2).symm ((modelWithCornersEuclideanQuadrant n).symm _) : C) : V) = _
  rw [(modelWithCornersEuclideanQuadrant n).left_inv]
  exact (S a).coe_chart_symm a.2 hy

/-- The interior points are those with positive coordinates in their own parametrisation. -/
theorem isInteriorPoint_corner_iff (a : C) :
    letI := cornerChartedSpace S
    (modelWithCornersEuclideanQuadrant n).IsInteriorPoint a ↔ ∀ i, 0 < (S a).g a i := by
  let := cornerChartedSpace S
  rw [ModelWithCorners.IsInteriorPoint, extChartAt_corner_apply S a (S a).mem_O,
    show range (modelWithCornersEuclideanQuadrant n) =
      {y : EuclideanSpace ℝ (Fin n) | ∀ i, (0 : ℝ) ≤ y i} from range_euclideanQuadrant n,
    interior_euclideanQuadrant]
  rfl

/-- The inclusion is smooth. -/
theorem contMDiff_corner_val :
    letI := cornerChartedSpace S
    ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, V) ∞ (Subtype.val : C → V) := by
  let := cornerChartedSpace S
  intro a
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  rw [extChartAt_corner_apply S a (S a).mem_O]
  obtain ⟨hU, hpos⟩ := (S a).g_mem a ⟨a.2, (S a).mem_O⟩
  refine (((S a).contDiffOn_e.contDiffAt
    ((S a).isOpen_U.mem_nhds hU)).contDiffWithinAt).congr_of_eventuallyEq
    ?_ ?_
  · refine eventually_of_mem (inter_mem_nhdsWithin _ ((S a).isOpen_U.mem_nhds hU)) fun y hy => ?_
    simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    exact coe_extChartAt_corner_symm S a hy.2 (mem_range_model_iff.1 hy.1)
  · simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    exact coe_extChartAt_corner_symm S a hU hpos

/-- A function which is near each point the restriction of a smooth one is smooth. -/
theorem contMDiff_corner_of_local {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : C → W}
    (h : ∀ z : C, ∃ O : Set V, IsOpen O ∧ (z : V) ∈ O ∧ ∃ G : V → W, ContDiffOn ℝ ∞ G O ∧
      ∀ z' : C, (z' : V) ∈ O → F z' = G z') :
    letI := cornerChartedSpace S
    ContMDiff (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, W) ∞ F := by
  let := cornerChartedSpace S
  intro a
  obtain ⟨O, hO, haO, G, hG, hFG⟩ := h a
  refine ((hG.contDiffAt (hO.mem_nhds haO)).contMDiffAt.comp a
    (contMDiff_corner_val S a)).congr_of_eventuallyEq
    ?_
  exact eventually_of_mem ((hO.preimage continuous_subtype_val).mem_nhds haO) fun z hz => hFG z hz

/-- The derivative of a restriction is that of the function after the parametrisation. -/
theorem mfderiv_corner_eq (a : C) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : C → W}
    {G : V → W} {O : Set V} (hO : IsOpen O) (haO : (a : V) ∈ O) (hG : ContDiffOn ℝ ∞ G O)
    (hFG : ∀ z' : C, (z' : V) ∈ O → F z' = G z') :
    letI := cornerChartedSpace S
    (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, W) F a :
        EuclideanSpace ℝ (Fin n) →L[ℝ] W) =
      (fderiv ℝ G a).comp (fderiv ℝ (S a).e ((S a).g a)) := by
  let := cornerChartedSpace S
  obtain ⟨hU, hpos⟩ := (S a).g_mem a ⟨a.2, (S a).mem_O⟩
  set I := modelWithCornersEuclideanQuadrant n
  have hdiff : MDifferentiableAt I 𝓘(ℝ, W) F a := by
    have h := ((hG.contDiffAt (hO.mem_nhds haO)).contMDiffAt.comp a (contMDiff_corner_val S a))
    exact (h.congr_of_eventuallyEq (eventually_of_mem
      ((hO.preimage continuous_subtype_val).mem_nhds haO) fun z hz => hFG z hz)).mdifferentiableAt
        (by simp)
  rw [hdiff.mfderiv]
  have hx : (extChartAt I a) a = (S a).g a := extChartAt_corner_apply S a (S a).mem_O
  have heq : (S a).e ((S a).g a) = a := (S a).e_g _ ⟨a.2, (S a).mem_O⟩
  rw [hx]
  have hchain : HasFDerivAt (G ∘ (S a).e)
      ((fderiv ℝ G a).comp (fderiv ℝ (S a).e ((S a).g a))) ((S a).g a) := by
    refine HasFDerivAt.comp _ ?_ (((S a).contDiffOn_e.contDiffAt
      ((S a).isOpen_U.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt
    rw [heq]
    exact ((hG.contDiffAt (hO.mem_nhds haO)).differentiableAt (by simp)).hasFDerivAt
  refine ((hchain.hasFDerivWithinAt (s := range I)).congr_of_eventuallyEq ?_ ?_).fderivWithin
    (I.uniqueDiffOn _ (mem_range_model_iff.2 hpos))
  · have hcont : ContinuousAt (S a).e ((S a).g a) :=
      (S a).contDiffOn_e.continuousOn.continuousAt ((S a).isOpen_U.mem_nhds hU)
    refine eventually_of_mem (inter_mem_nhdsWithin _ (inter_mem ((S a).isOpen_U.mem_nhds hU)
      (hcont.preimage_mem_nhds (heq.symm ▸ hO.mem_nhds haO)))) fun y hy => ?_
    have hsymm := coe_extChartAt_corner_symm S a hy.2.1 (mem_range_model_iff.1 hy.1)
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    rw [hFG _ (hsymm ▸ hy.2.2), hsymm]
  · have hsymm := coe_extChartAt_corner_symm S a hU hpos
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq]
    rw [hFG _ (hsymm.symm ▸ heq.symm ▸ haO), hsymm]

/-- The inclusion is an immersion. -/
theorem injective_mfderiv_corner_val (a : C) :
    letI := cornerChartedSpace S
    Function.Injective
      (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, V) (Subtype.val : C → V) a) := by
  let := cornerChartedSpace S
  obtain ⟨hU, hpos⟩ := (S a).g_mem a ⟨a.2, (S a).mem_O⟩
  have heq : (S a).e ((S a).g a) = a := (S a).e_g _ ⟨a.2, (S a).mem_O⟩
  have h := mfderiv_corner_eq S a (F := (Subtype.val : C → V)) (G := id) isOpen_univ (mem_univ _)
    contDiff_id.contDiffOn fun _ _ => rfl
  rw [fderiv_id] at h
  intro u v huv
  change (mfderiv (modelWithCornersEuclideanQuadrant n) 𝓘(ℝ, V) (Subtype.val : C → V) a :
    EuclideanSpace ℝ (Fin n) →L[ℝ] V) u = (mfderiv (modelWithCornersEuclideanQuadrant n)
      𝓘(ℝ, V) (Subtype.val : C → V) a : EuclideanSpace ℝ (Fin n) →L[ℝ] V) v at huv
  rw [h] at huv
  -- the coordinates are a left inverse
  set Q : Set (EuclideanSpace ℝ (Fin n)) := range (modelWithCornersEuclideanQuadrant n)
  have hQ : UniqueDiffWithinAt ℝ Q ((S a).g a) :=
    (modelWithCornersEuclideanQuadrant n).uniqueDiffOn _ (mem_range_model_iff.2 hpos)
  have hcomp : HasFDerivWithinAt ((S a).g ∘ (S a).e)
      ((fderiv ℝ (S a).g a).comp (fderiv ℝ (S a).e ((S a).g a))) Q ((S a).g a) := by
    refine (HasFDerivAt.comp _ ?_ (((S a).contDiffOn_e.contDiffAt
      ((S a).isOpen_U.mem_nhds hU)).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
    rw [heq]
    exact (((S a).contDiffOn_g.contDiffAt ((S a).isOpen_O.mem_nhds (S a).mem_O)).differentiableAt
      (by simp)).hasFDerivAt
  have hid : HasFDerivWithinAt ((S a).g ∘ (S a).e)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) Q ((S a).g a) :=
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq (eventually_of_mem
      (inter_mem_nhdsWithin _ ((S a).isOpen_U.mem_nhds hU)) fun y hy =>
        ((S a).e_mem y hy.2 (mem_range_model_iff.1 hy.1)).2)
      ((S a).e_mem _ hU hpos).2
  have := hQ.eq hcomp hid
  have h' := congrArg (fderiv ℝ (S a).g a) huv
  exact (DFunLike.congr_fun this u).symm.trans (h'.trans (DFunLike.congr_fun this v))

end Jacobi.Compactification
