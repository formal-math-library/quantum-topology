/-
A chart of a 4-manifold that contains the feet of a 1-handle and an arc between them.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.DumbbellGluing
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OneHandle

/-!
# The chart of the dumbbell

Let a 1-handle be attached to a 4-manifold `B`, and let a half tube in the result run once through
the handle, in the standard way there.  Then the feet of the handle and the part of the tube off the
handle make a chart of `B`, in which they are the standard feet with the standard half tube.

## Main definitions

* `FurtherNotions.RelativeHandlebody.footTime`: the parameter of the half tube, measured from a foot.

## Main results

* `FurtherNotions.RelativeHandlebody.IsOneHandleAttachment.exists_inverse`: the inverse of the attaching
  off the half-balls of radius `1`.
* `FurtherNotions.RelativeHandlebody.IsOneHandleAttachment.exists_chart`: the chart.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A property that holds near the half-ball of radius `1` holds on a larger half-ball. -/
theorem exists_one_lt_forall_norm_le {P : EuclideanHalfSpace 4 → Prop}
    (h : ∀ v, ‖v.1‖ ≤ 1 → ∀ᶠ u in 𝓝 v, P u) : ∃ ρ > 1, ∀ v, ‖v.1‖ ≤ ρ → P v := by
  obtain ⟨a, ha, hK⟩ := ((isCompact_halfBall 2).diff
    (isOpen_interior (s := {v | P v}))).exists_forall_le'
    continuous_subtype_val.norm.continuousOn (a := 1) fun v hv => by
      by_contra hv'
      exact hv.2 (mem_interior_iff_mem_nhds.2 (h v (not_lt.1 hv')))
  obtain ⟨ρ, h1, h2⟩ := exists_between (lt_min ha one_lt_two)
  refine ⟨ρ, h1, fun v hv => ?_⟩
  by_contra hv'
  exact (hK v ⟨hv.trans (h2.le.trans (min_le_right _ _)), fun h => hv' (interior_subset h)⟩).not_gt
    (hv.trans_lt (h2.trans_le (min_le_left _ _)))

/-! ### The feet in the coordinates of the standard half tube -/

/-- The parameter of the standard half tube, measured from a foot. -/
def footTime (b : Bool) (s : ℝ) : ℝ :=
  if b then 1 - s else s

/-- Between the feet the parameter is nonnegative, measured from either foot. -/
theorem footTime_nonneg (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ footTime b s := by
  cases b
  exacts [hs.1, sub_nonneg.2 hs.2]

/-- Strictly between the feet the parameter is positive, measured from either foot. -/
theorem footTime_pos (b : Bool) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < footTime b s := by
  cases b
  exacts [hs.1, sub_pos.2 hs.2]

/-- The parameter of the standard half tube, measured from a foot, is continuous. -/
theorem continuous_footTime (b : Bool) : Continuous (footTime b) := by
  cases b
  exacts [continuous_id, continuous_const.sub continuous_id]

section Model

variable {b : Bool} {s : ℝ} {w : EuclideanHalfSpace 3} {v : EuclideanHalfSpace 4}

/-- The part of the standard half tube in the half-ball of radius `1` in a foot. -/
theorem norm_lt_one_iff_of_modelFoot_eq (h : modelFoot b v = modelTube s w) :
    ‖v.1‖ < 1 ↔ footTime b s < 0 := by
  have hi : ∀ u, modelFoot b u = modelFoot b v ↔ u = v := fun u =>
    (modelFootDiffeomorph b).injective.eq_iff
  cases b
  · simp [footTime, ← exists_modelFoot_false_iff (w := w), ← h, hi]
  · simp [footTime, ← exists_modelFoot_true_iff (w := w), ← h, hi]

/-- The gluing of the feet in the coordinates of the standard half tube. -/
theorem modelFoot_halfInvert (h : modelFoot b v = modelTube s w) :
    modelFoot (!b) (halfInvert v) = modelTube (if b then s - 1 else s + 1) w := by
  cases b
  · exact (modelTube_add_one_eq_iff.2 h.symm).symm
  · refine (modelTube_add_one_eq_iff.1 ?_).symm
    rw [if_pos rfl, sub_add_cancel, halfInvert_halfInvert, h]

/-- The part of the standard half tube off the half-ball of radius `1` in a foot. -/
theorem one_lt_norm_iff_of_modelFoot_eq (h : modelFoot b v = modelTube s w) :
    1 < ‖v.1‖ ↔ 0 < footTime b s := by
  have hv : 0 < ‖v.1‖ := norm_pos_iff.2 fun h0 =>
    modelTube_ne_modelFoot_zero s w b (h.symm.trans (congrArg _ (Subtype.ext h0)))
  have h1 := norm_lt_one_iff_of_modelFoot_eq (modelFoot_halfInvert h)
  rw [norm_halfInvert, inv_lt_one₀ hv] at h1
  rw [h1]
  cases b <;> simp [footTime]

end Model

/-- The points of the dumbbell lie in the half-balls of radius `1` or on the core of the tube. -/
theorem exists_of_mem_dumbbell_one {x : EuclideanHalfSpace 4} (hx : x ∈ dumbbell 1) :
    (∃ b v, ‖v.1‖ ≤ 1 ∧ modelFoot b v = x) ∨
      ∃ s ∈ Ioo (0 : ℝ) 1, modelTube s ⟨0, le_rfl⟩ = x := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  obtain ⟨s, e⟩ := exists_modelTube_zero_eq (fun ⟨b, v, hv, e⟩ =>
    hn ⟨b, v, hv.trans one_half_lt_one.le, e⟩) (Or.inr (hx.resolve_left hn))
  have hs (b : Bool) : 0 < footTime b s := by
    obtain ⟨v, hv⟩ := (modelFootDiffeomorph b).surjective x
    exact (one_lt_norm_iff_of_modelFoot_eq (hv.trans e.symm)).1
      (not_le.1 fun h => hn ⟨b, v, h, hv⟩)
  exact ⟨s, ⟨hs false, sub_pos.1 (hs true)⟩, e⟩

/-- The standard half tube is continuous. -/
theorem continuous_modelTube :
    Continuous fun q : ℝ × EuclideanHalfSpace 3 => modelTube q.1 q.2 :=
  isLocalDiffeomorph_modelTube.contMDiff.continuous

/-- Half-balls in the feet of radius little more than `1` only meet the segment between the feet
near its ends. -/
theorem exists_radius {δ : ℝ} (hδ : 0 < δ) : ∃ ρ ∈ Ioo (1 : ℝ) 2, ∀ b v, ‖v.1‖ ≤ ρ →
    ∀ s ∈ Icc (0 : ℝ) 1, modelFoot b v = modelTube s ⟨0, le_rfl⟩ → |footTime b s| < δ := by
  have : T2Space (EuclideanHalfSpace 4) := IsEmbedding.subtypeVal.t2Space
  have hK (b : Bool) : IsClosed ((fun s => modelTube s ⟨0, le_rfl⟩) ''
      (Icc (0 : ℝ) 1 ∩ {s | δ ≤ |footTime b s|})) :=
    ((isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_footTime b).abs)).image
      (continuous_modelTube.comp (continuous_id.prodMk continuous_const))).isClosed
  obtain ⟨ρ, h1, hρ⟩ := exists_one_lt_forall_norm_le (P := fun v => ∀ b, modelFoot b v ∉
    (fun s => modelTube s ⟨0, le_rfl⟩) '' (Icc (0 : ℝ) 1 ∩ {s | δ ≤ |footTime b s|}))
    fun v hv => by
      refine eventually_all.2 fun b => (modelFootDiffeomorph b).continuous.continuousAt.eventually
        ((hK b).isOpen_compl.mem_nhds ?_)
      rintro ⟨s, ⟨hs, hs'⟩, e⟩
      refine hv.not_gt ((one_lt_norm_iff_of_modelFoot_eq e.symm).2 ?_)
      exact (abs_pos.1 (hδ.trans_le hs')).symm.lt_of_le (footTime_nonneg b hs)
  obtain ⟨ρ', h2, h3⟩ := exists_between (lt_min h1 one_lt_two)
  refine ⟨ρ', ⟨h2, h3.trans_le (min_le_right _ _)⟩, fun b v hv s hs e => not_le.1 fun h => ?_⟩
  exact hρ v (hv.trans (h3.le.trans (min_le_left _ _))) b ⟨s, ⟨hs, h⟩, e.symm⟩

/-! ### 1-handles -/

namespace IsOneHandleAttachment

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {B' : Type*} [TopologicalSpace B'] [ChartedSpace (EuclideanHalfSpace 4) B']
  {β : Bool → EuclideanHalfSpace 4 → B} {g : B → B'}

/-- The half-shells in the feet are not removed. -/
theorem apply_notMem_footCores (h : IsOneHandleAttachment β g) (b : Bool)
    {v : EuclideanHalfSpace 4} (hv : v ∈ halfShell) : β b v ∉ footCores β := by
  rintro ⟨c, u, hu, e⟩
  obtain ⟨-, rfl⟩ := h.foot_injective c b u v (hu.trans (by norm_num)) hv.2.le e
  exact hu.not_gt hv.1

/-- The half-shells in the feet are identified by the inversion. -/
theorem apply_halfInvert (h : IsOneHandleAttachment β g) (b : Bool)
    {v : EuclideanHalfSpace 4} (hv : v ∈ halfShell) :
    g (β (!b) (halfInvert v)) = g (β b v) :=
  ((h.eq_iff _ (h.apply_notMem_footCores b hv) _
    (h.apply_notMem_footCores (!b) (halfInvert_mem_halfShell hv))).2
      (Or.inr ⟨b, v, hv, rfl, rfl⟩)).symm

/-- The feet outside the half-balls of radius `1`. -/
theorem apply_ne_of_one_lt (h : IsOneHandleAttachment β g) {b : Bool} {v : EuclideanHalfSpace 4}
    (h1 : 1 < ‖v.1‖) (h2 : ‖v.1‖ ≤ 2) (c : Bool) (u : EuclideanHalfSpace 4) (hu : ‖u.1‖ ≤ 1) :
    β c u ≠ β b v := by
  intro e
  obtain ⟨-, rfl⟩ := h.foot_injective c b u v (hu.trans one_le_two) h2 e
  exact hu.not_gt h1

/-- Each point of the result off the half-spheres of radius `1` comes from a point off the
half-balls of radius `1`. -/
theorem exists_off_feet (h : IsOneHandleAttachment β g) {y : B'}
    (hy : ∀ v, ‖v.1‖ = 1 → g (β false v) ≠ y) :
    ∃ x, (∀ b v, ‖v.1‖ ≤ 1 → β b v ≠ x) ∧ g x = y := by
  obtain ⟨x, hx, rfl⟩ := h.exists_eq y
  by_cases hn : ∀ b v, ‖v.1‖ ≤ 1 → β b v ≠ x
  · exact ⟨x, hn, rfl⟩
  push Not at hn
  obtain ⟨b, v, hv, rfl⟩ := hn
  have hv2 : v ∈ halfShell := ⟨not_le.1 fun h => hx ⟨b, v, h, rfl⟩, hv.trans_lt one_lt_two⟩
  refine ⟨_, fun c u hu e => ?_, h.apply_halfInvert b hv2⟩
  obtain ⟨rfl, rfl⟩ := h.foot_injective _ _ _ _ (hu.trans one_le_two)
    (halfInvert_mem_halfShell hv2).2.le e
  rw [norm_halfInvert, inv_le_one₀ (norm_pos_iff.2 (val_ne_zero_of_mem_halfShell hv2))] at hu
  have hv1 := hv.antisymm hu
  cases b
  · exact hy v hv1 rfl
  · exact hy _ (by rw [norm_halfInvert, hv1, inv_one]) (h.apply_halfInvert true hv2)

/-- Off the half-balls of radius `1` in the feet the map `g` has an inverse. -/
theorem exists_inverse [T2Space B] (h : IsOneHandleAttachment β g) :
    ∃ E : B' → B, ∀ x, (∀ b v, ‖v.1‖ ≤ 1 → β b v ≠ x) → E (g x) = x ∧
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ E (g x) ∧ ∀ᶠ y in 𝓝 (g x), g (E y) = y := by
  let S : Set B := {x | ∀ b v, ‖v.1‖ ≤ 1 → β b v ≠ x}
  have hS : ∀ x ∈ S, x ∉ footCores β := fun x hx ⟨b, v, hv, e⟩ =>
    hx b v (hv.trans (by norm_num)) e
  have hSo : IsOpen S := by
    have h1 : S = (⋃ b, β b '' {v | ‖v.1‖ ≤ 1})ᶜ := by
      ext x
      simp [S]
    rw [h1, isOpen_compl_iff]
    refine (isCompact_iUnion fun b => (isCompact_halfBall 1).image_of_continuousOn
      fun v hv => ?_).isClosed
    exact (h.foot_isLocalDiffeomorphAt b v
      (hv.trans one_le_two)).contMDiffAt.continuousAt.continuousWithinAt
  have hSg : InjOn g S := by
    intro x hx y hy e
    rcases (h.eq_iff x (hS x hx) y (hS y hy)).1 e with e | ⟨b, v, hv, rfl, rfl⟩
    · exact e
    · exfalso
      rcases le_total ‖v.1‖ 1 with h1 | h1
      · exact hx b v h1 rfl
      · exact hy (!b) _ (by rw [norm_halfInvert]; exact inv_le_one_of_one_le₀ h1) rfl
  have : Nonempty B := ⟨β false ⟨0, le_rfl⟩⟩
  have hE : ∀ x ∈ S, invFunOn g S (g x) = x := fun x hx => hSg.leftInvOn_invFunOn hx
  refine ⟨invFunOn g S, fun x hx => ⟨hE x hx, ?_, ?_⟩⟩
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h.isLocalDiffeomorphAt x (hS x hx))
      ((Diffeomorph.refl (𝓡∂ 4) B ∞).isLocalDiffeomorph x)
      (mem_of_superset (hSo.mem_nhds hx) hE)
  · rw [← (h.isLocalDiffeomorphAt x (hS x hx)).map_nhds_eq', eventually_map]
    exact mem_of_superset (hSo.mem_nhds hx) fun u hu => congrArg g (hE u hu)

/-- A half tube that is standard in the 1-handle near the first foot is standard near both. -/
theorem apply_foot_eq (h : IsOneHandleAttachment β g) {T : Circle × EuclideanHalfSpace 3 → B'}
    {δ : ℝ} (hβT : ∀ s w v, |s| < δ → ‖w.1‖ < δ → modelFoot false v = modelTube s w →
      g (β false v) = T (Circle.exp (2 * Real.pi * s), w))
    {b : Bool} {s : ℝ} {w : EuclideanHalfSpace 3} {v : EuclideanHalfSpace 4} (hv : v ∈ halfShell)
    (hs : |footTime b s| < δ) (hw : ‖w.1‖ < δ) (e : modelFoot b v = modelTube s w) :
    g (β b v) = T (Circle.exp (2 * Real.pi * s), w) := by
  cases b
  · exact hβT s w v hs hw e
  · have h1 := hβT (s - 1) w (halfInvert v) (by rwa [abs_sub_comm]) hw (modelFoot_halfInvert e)
    rw [← h.apply_halfInvert true hv]
    refine h1.trans (congrArg (fun u => T (u, w)) ?_)
    rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, div_one]

/-- The chart near the feet and the segment between them: near the feet it is given by them, and
between them by the inverse of `g` on the half tube. -/
theorem exists_chartGerm [T2Space B] (h : IsOneHandleAttachment β g)
    {T : Circle × EuclideanHalfSpace 3 → B'} (hT : IsHalfTubeFamily fun _ : Fin 1 => T)
    {δ : ℝ} (hδ : 0 < δ)
    (hβT : ∀ s w v, |s| < δ → ‖w.1‖ < δ → modelFoot false v = modelTube s w →
      g (β false v) = T (Circle.exp (2 * Real.pi * s), w))
    (hcore : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, ‖v.1‖ = 1 →
      g (β false v) ≠ T (Circle.exp (2 * Real.pi * s), ⟨0, le_rfl⟩)) :
    ∃ D : EuclideanHalfSpace 4 → B, (∃ ρ > 1, ∀ b v, ‖v.1‖ ≤ ρ → D (modelFoot b v) = β b v) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1,
        IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ D (modelTube s ⟨0, le_rfl⟩) ∧
        ∀ b v, ‖v.1‖ ≤ 1 → β b v ≠ D (modelTube s ⟨0, le_rfl⟩)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ q : ℝ × EuclideanHalfSpace 3 in 𝓝 (s, ⟨0, le_rfl⟩),
        g (D (modelTube q.1 q.2)) = T (Circle.exp (2 * Real.pi * q.1), q.2) := by
  obtain ⟨E, hE⟩ := h.exists_inverse
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ := exists_radius hδ
  let j : ℝ × EuclideanHalfSpace 3 → EuclideanHalfSpace 4 := fun q => modelTube q.1 q.2
  let τ : ℝ × EuclideanHalfSpace 3 → B' := fun q => T (Circle.exp (2 * Real.pi * q.1), q.2)
  have hj : Injective j := fun p q h => Prod.ext_iff.2 (modelTube_injective h)
  have hτ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ τ := fun q =>
    ((Manifold.isLocalDiffeomorph_circleExp_mul Real.two_pi_pos.ne').prodMap
      (Diffeomorph.refl (𝓡∂ 3) _ ∞).isLocalDiffeomorph q).comp _ _ (hT.isLocalDiffeomorph 0 _)
  let D : EuclideanHalfSpace 4 → B :=
    extend (fun p : {p : Bool × EuclideanHalfSpace 4 // ‖p.2.1‖ ≤ ρ} => modelFoot p.1.1 p.1.2)
      (fun p => β p.1.1 p.1.2) fun x => E (τ (invFun j x))
  have hDβ (b : Bool) (v : EuclideanHalfSpace 4) (hv : ‖v.1‖ ≤ ρ) : D (modelFoot b v) = β b v := by
    refine Injective.extend_apply (fun p q e => ?_) _ _ (⟨(b, v), hv⟩ :
      {p : Bool × EuclideanHalfSpace 4 // ‖p.2.1‖ ≤ ρ})
    exact Subtype.ext (Prod.ext_iff.2
      (modelFoot_injective_of_norm_le (p.2.trans hρ2.le) (q.2.trans hρ2.le) e))
  have hDE (q : ℝ × EuclideanHalfSpace 3) (hq : ∀ b v, ‖v.1‖ ≤ ρ → modelFoot b v ≠ j q) :
      D (j q) = E (τ q) := by
    refine (extend_apply' _ _ _ ?_).trans (congrArg (fun p => E (τ p)) (leftInverse_invFun hj q))
    rintro ⟨p, e⟩
    exact hq _ _ p.2 e
  let u (b : Bool) (q : ℝ × EuclideanHalfSpace 3) : EuclideanHalfSpace 4 :=
    (modelFootDiffeomorph b).symm (j q)
  have hu (b : Bool) (q : ℝ × EuclideanHalfSpace 3) : modelFoot b (u b q) = j q :=
    (modelFootDiffeomorph b).apply_symm_apply (j q)
  have hu' {b : Bool} {q : ℝ × EuclideanHalfSpace 3} {v : EuclideanHalfSpace 4}
      (e : modelFoot b v = j q) : v = u b q :=
    (modelFootDiffeomorph b).injective (e.trans (hu b q).symm)
  have huc (b : Bool) : Continuous fun q => ‖(u b q).1‖ :=
    continuous_norm.comp (continuous_subtype_val.comp
      ((modelFootDiffeomorph b).symm.continuous.comp continuous_modelTube))
  have hfoot (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ∀ᶠ q : ℝ × EuclideanHalfSpace 3 in 𝓝 (s, ⟨0, le_rfl⟩), ∀ b v, ‖v.1‖ ≤ ρ →
        modelFoot b v = j q → g (β b v) = τ q := by
    refine eventually_all.2 fun b => ?_
    rcases lt_or_ge ρ ‖(u b (s, ⟨0, le_rfl⟩)).1‖ with h1 | h1
    · filter_upwards [(huc b).continuousAt.eventually (lt_mem_nhds h1)] with q hq v hv e
      rw [hu' e] at hv
      exact absurd hv hq.not_ge
    · have h2 := hρ b _ h1 s hs (hu b _)
      have h3 : 1 ≤ ‖(u b (s, ⟨0, le_rfl⟩)).1‖ := not_lt.1 fun h =>
        ((norm_lt_one_iff_of_modelFoot_eq (hu b (s, ⟨0, le_rfl⟩))).1 h).not_ge
          (footTime_nonneg b hs)
      have h4 : Continuous fun q : ℝ × EuclideanHalfSpace 3 => |footTime b q.1| :=
        ((continuous_footTime b).comp continuous_fst).abs
      have h5 : Continuous fun q : ℝ × EuclideanHalfSpace 3 => ‖q.2.1‖ :=
        continuous_norm.comp (continuous_subtype_val.comp continuous_snd)
      filter_upwards [(huc b).continuousAt.eventually (lt_mem_nhds (one_half_lt_one.trans_le h3)),
        h4.continuousAt.eventually (gt_mem_nhds h2), h5.continuousAt.eventually
          (gt_mem_nhds (by simpa using hδ))] with q hq1 hq2 hq3 v hv e
      refine h.apply_foot_eq hβT ⟨?_, hv.trans_lt hρ2⟩ hq2 hq3 e
      rwa [hu' e]
  have hmid (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      ∃ z, (∀ b v, ‖v.1‖ ≤ 1 → β b v ≠ z) ∧ g z = τ (s, ⟨0, le_rfl⟩) ∧
        ∀ᶠ q : ℝ × EuclideanHalfSpace 3 in 𝓝 (s, ⟨0, le_rfl⟩), D (j q) = E (τ q) := by
    obtain ⟨z, hz, e⟩ := h.exists_off_feet (hcore s hs)
    refine ⟨z, hz, e, ?_⟩
    filter_upwards [hfoot s (Ioo_subset_Icc_self hs),
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hs)] with q hq hq'
    by_cases hn : ∀ b v, ‖v.1‖ ≤ ρ → modelFoot b v ≠ j q
    · exact hDE q hn
    push Not at hn
    obtain ⟨b, v, hv, e⟩ := hn
    rw [← e, hDβ b v hv, ← hq b v hv e]
    exact (hE _ (h.apply_ne_of_one_lt ((one_lt_norm_iff_of_modelFoot_eq e).2
      (footTime_pos b hq')) (hv.trans hρ2.le))).1.symm
  refine ⟨D, ⟨ρ, hρ1, hDβ⟩, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨z, hz, e, hD⟩ := hmid s hs
    obtain ⟨h1, h2, -⟩ := hE z hz
    rw [e] at h1 h2
    have h3 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ D (j (s, ⟨0, le_rfl⟩)) :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j' := E ∘ τ)
        (isLocalDiffeomorph_modelTube (s, ⟨0, le_rfl⟩)) ((hτ _).comp _ _ h2) hD
    exact ⟨h3, fun b v hv => (hz b v hv).trans_eq (h1.symm.trans hD.self_of_nhds.symm)⟩
  · by_cases hb : ∃ b, footTime b s = 0
    · obtain ⟨b, hb⟩ := hb
      have h1 : ‖(u b (s, ⟨0, le_rfl⟩)).1‖ ≤ 1 := not_lt.1 fun h =>
        ((one_lt_norm_iff_of_modelFoot_eq (hu b (s, ⟨0, le_rfl⟩))).1 h).ne' hb
      filter_upwards [hfoot s hs, (huc b).continuousAt.eventually
        (gt_mem_nhds (h1.trans_lt hρ1))] with q hq hq'
      change g (D (j q)) = τ q
      rw [← hu b q, hDβ b _ hq'.le]
      exact hq b _ hq'.le (hu b q)
    · push Not at hb
      obtain ⟨z, hz, e, hD⟩ := hmid s ⟨(hb false).symm.lt_of_le hs.1,
        sub_pos.1 ((hb true).symm.lt_of_le (sub_nonneg.2 hs.2))⟩
      have h1 := (hE z hz).2.2
      rw [e] at h1
      filter_upwards [hD, (hτ _).contMDiffAt.continuousAt.eventually h1] with q hq hq'
      exact (congrArg g hq).trans hq'

/-- **The chart of the dumbbell**, made of the feet of a 1-handle and of a half tube that is
standard in the 1-handle. -/
theorem exists_chart [T2Space B] (h : IsOneHandleAttachment β g)
    {T : Circle × EuclideanHalfSpace 3 → B'} (hT : IsHalfTubeFamily fun _ : Fin 1 => T)
    {δ : ℝ} (hδ : 0 < δ)
    (hβT : ∀ s w v, |s| < δ → ‖w.1‖ < δ → modelFoot false v = modelTube s w →
      g (β false v) = T (Circle.exp (2 * Real.pi * s), w))
    (hcore : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ v, ‖v.1‖ = 1 →
      g (β false v) ≠ T (Circle.exp (2 * Real.pi * s), ⟨0, le_rfl⟩))
    {Z : Set B} (hZ : IsClosed Z) (hZβ : ∀ b v, ‖v.1‖ ≤ 1 → β b v ∉ Z)
    (hZT : ∀ x ∉ footCores β, ∀ u, g x = T (u, ⟨0, le_rfl⟩) → x ∉ Z) :
    ∃ D : EuclideanHalfSpace 4 → B, IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ D ∧ Injective D ∧
      (∀ x, D x ∉ Z) ∧ (∃ ρ > 1, ∀ b v, ‖v.1‖ ≤ ρ → D (modelFoot b v) = β b v) ∧
      ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, ‖w.1‖ < ε →
        g (D (modelTube s w)) = T (Circle.exp (2 * Real.pi * s), w) := by
  obtain ⟨D, ⟨ρ, hρ, hβ⟩, hmid, hD⟩ := h.exists_chartGerm hT hδ hβT hcore
  have hβn (v : EuclideanHalfSpace 4) (hv : ‖v.1‖ ≤ 1) :
      ∀ᶠ u : EuclideanHalfSpace 4 in 𝓝 v, ‖u.1‖ ≤ ρ :=
    (continuous_subtype_val.norm.continuousAt.eventually
      (gt_mem_nhds (hv.trans_lt hρ))).mono fun u hu => hu.le
  have hloc : ∀ x ∈ dumbbell 1, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ D x := by
    intro x hx
    rcases exists_of_mem_dumbbell_one hx with ⟨b, v, hv, rfl⟩ | ⟨s, hs, rfl⟩
    · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := modelFoot b)
        ((modelFootDiffeomorph b).isLocalDiffeomorph v)
        (h.foot_isLocalDiffeomorphAt b v (hv.trans one_le_two)) ((hβn v hv).mono (hβ b))
    · exact (hmid s hs).1
  have hinj : InjOn D (dumbbell 1) := by
    intro x hx y hy e
    rcases exists_of_mem_dumbbell_one hx with ⟨b, v, hv, rfl⟩ | ⟨s, hs, rfl⟩ <;>
      rcases exists_of_mem_dumbbell_one hy with ⟨c, u, hu, rfl⟩ | ⟨t, ht, rfl⟩
    · rw [hβ b v (hv.trans hρ.le), hβ c u (hu.trans hρ.le)] at e
      obtain ⟨rfl, rfl⟩ := h.foot_injective b c v u (hv.trans one_le_two) (hu.trans one_le_two) e
      rfl
    · rw [hβ b v (hv.trans hρ.le)] at e
      exact absurd e ((hmid t ht).2 b v hv)
    · rw [hβ c u (hu.trans hρ.le)] at e
      exact absurd e.symm ((hmid s hs).2 c u hu)
    · have h1 := (hD s (Ioo_subset_Icc_self hs)).self_of_nhds.symm.trans
        ((congrArg g e).trans (hD t (Ioo_subset_Icc_self ht)).self_of_nhds)
      have h2 (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : 2 * Real.pi * r ∈ Ico 0 (2 * Real.pi) :=
        ⟨by have := hr.1; positivity, mul_lt_of_lt_one_right Real.two_pi_pos hr.2⟩
      rw [mul_left_cancel₀ Real.two_pi_pos.ne' (Circle.exp_injOn_Ico (by simp) (h2 s hs) (h2 t ht)
        (congrArg Prod.fst (hT.injective 0 0 _ _ h1).2))]
  have hDZ : ∀ x ∈ dumbbell 1, D x ∉ Z := by
    intro x hx
    rcases exists_of_mem_dumbbell_one hx with ⟨b, v, hv, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [hβ b v (hv.trans hρ.le)]
      exact hZβ b v hv
    · refine hZT _ ?_ _ (hD s (Ioo_subset_Icc_self hs)).self_of_nhds
      rintro ⟨b, v, hv, e⟩
      exact (hmid s hs).2 b v (hv.trans one_half_lt_one.le) e
  obtain ⟨t, ht, htD⟩ := hinj.exists_mem_nhdsSet (isCompact_dumbbell 1)
    (fun x hx => (hloc x hx).contMDiffAt.continuousAt) fun x hx => (hloc x hx).exists_injOn
  have hV : dumbbell 1 ⊆ interior {x | x ∈ t ∧ IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ D x ∧
      D x ∉ Z} := by
    intro x hx
    obtain ⟨Φ, hΦ, hD⟩ := hloc x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [mem_nhdsSet_iff_forall.1 ht x hx, Φ.open_source.mem_nhds hΦ,
      (hloc x hx).contMDiffAt.continuousAt.eventually (hZ.isOpen_compl.mem_nhds (hDZ x hx))]
      with y h1 h2 h3
    exact ⟨h1, ⟨Φ, h2, hD⟩, h3⟩
  obtain ⟨e, he, hei, heV, heq⟩ := exists_squeeze_dumbbell isOpen_interior hV
  have heV' := fun x => interior_subset (heV x)
  refine ⟨D ∘ e, fun x => (he x).comp _ _ (heV' x).2.1,
    fun x y hxy => hei (htD (heV' x).1 (heV' y).1 hxy), fun x => (heV' x).2.2, ?_, ?_⟩
  · refine exists_one_lt_forall_norm_le (P := fun v => ∀ b, D (e (modelFoot b v)) = β b v)
      (fun v hv => eventually_all.2 fun b => ?_) |>.imp fun ρ h => ⟨h.1, fun b v hv => h.2 v hv b⟩
    filter_upwards [hβn v hv, (modelFootDiffeomorph b).continuous.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.1 heq _ (Or.inl ⟨b, v, hv, rfl⟩))] with u hu hu'
    exact (congrArg D hu').trans (hβ b u hu)
  · have h1 : ∀ᶠ w : EuclideanHalfSpace 3 in 𝓝 ⟨0, le_rfl⟩, ∀ s ∈ Icc (0 : ℝ) 1,
        g (D (e (modelTube s w))) = T (Circle.exp (2 * Real.pi * s), w) := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      obtain ⟨t, ht, h1⟩ := modelTube_zero_mem s
      have h2 : ∀ᶠ x in 𝓝 (modelTube s ⟨0, le_rfl⟩), e x = x :=
        eventually_nhdsSet_iff_forall.1 heq _ (Or.inr ⟨t, Ioo_subset_Icc_self ht, h1.symm⟩)
      have h3 : ∀ᶠ q : ℝ × EuclideanHalfSpace 3 in 𝓝 (s, ⟨0, le_rfl⟩),
          g (D (e (modelTube q.1 q.2))) = T (Circle.exp (2 * Real.pi * q.1), q.2) := by
        filter_upwards [hD s hs, continuous_modelTube.tendsto _ h2] with q hq hq'
        exact (congrArg (fun x => g (D x)) hq').trans hq
      exact (continuous_swap.tendsto ((⟨0, le_rfl⟩, s) : EuclideanHalfSpace 3 × ℝ)).eventually h3
    obtain ⟨ε, hε, h2⟩ := (IsInducing.subtypeVal.basis_nhds nhds_basis_ball).eventually_iff.1 h1
    exact ⟨ε, hε, fun s hs w hw => h2 (by simpa using hw) s hs⟩

end IsOneHandleAttachment

end FurtherNotions.RelativeHandlebody

end
