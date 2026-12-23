/-
Trajectories of vector fields on half lines.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Trajectories on half lines

Two facts about integral curves of a vector field that are defined for all positive times: they are
determined by their starting point, and if such a curve converges, its limit is a zero of the field.
-/

open Filter Set
open scoped Manifold Topology

namespace Published2.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {X : ∀ x : M, TangentSpace I x} {γ δ : ℝ → M}

/-- An integral curve that ends at time `0` and one that starts there, at the same point, join to
an integral curve. -/
theorem isMIntegralCurveOn_ite {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (hγ : IsMIntegralCurveOn γ X (Ioc a 0)) (hδ : IsMIntegralCurveOn δ X (Ico 0 b))
    (h : γ 0 = δ 0) : IsMIntegralCurveOn (fun t => if t ≤ 0 then γ t else δ t) X (Ioo a b) := by
  set c : ℝ → M := fun t => if t ≤ 0 then γ t else δ t with hc
  have h₁ : EqOn c γ (Iic 0) := fun t ht => if_pos ht
  have h₂ : EqOn c δ (Ici 0) := fun t ht => by
    rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht'
    · exact (if_pos le_rfl).trans h
    · exact if_neg ht'.not_ge
  have hc₁ : IsMIntegralCurveOn c X (Ioc a 0) := fun t ht => by
    have := (hγ t ht).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s hs => h₁ hs.2) (h₁ ht.2)
    rwa [← h₁ ht.2] at this
  have hc₂ : IsMIntegralCurveOn c X (Ico 0 b) := fun t ht => by
    have := (hδ t ht).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun s hs => h₂ hs.1) (h₂ ht.1)
    rwa [← h₂ ht.1] at this
  intro t ht
  rcases lt_trichotomy t 0 with h0 | rfl | h0
  · exact ((hc₁ t ⟨ht.1, h0.le⟩).hasMFDerivAt (Ioc_mem_nhds ht.1 h0)).hasMFDerivWithinAt
  · refine ((hc₁ 0 ⟨ha, le_rfl⟩).union (hc₂ 0 ⟨le_rfl, hb⟩)).mono ?_
    rw [Ioc_union_Ico_eq_Ioo ha hb]
  · exact ((hc₂ t ⟨h0.le, ht.2⟩).hasMFDerivAt (Ico_mem_nhds h0 ht.2)).hasMFDerivWithinAt

/-- On a Hausdorff manifold without boundary two integral curves of a `C¹` field that run for all
positive times and start at the same point are equal. -/
theorem eqOn_Ici_of_isMIntegralCurveOn [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M] [T2Space M]
    (hX : ContMDiff I I.tangent 1 fun x => (⟨x, X x⟩ : TangentBundle I M))
    (hγ : IsMIntegralCurveOn γ X (Ici 0)) (hδ : IsMIntegralCurveOn δ X (Ici 0))
    (h : γ 0 = δ 0) : EqOn γ δ (Ici 0) := by
  obtain ⟨β, hβ0, hβ⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (t₀ := 0) (x₀ := γ 0) (v := X) (hX (γ 0))
  obtain ⟨ε, hε, hβ⟩ := isMIntegralCurveAt_iff'.1 hβ
  have hβ' : IsMIntegralCurveOn β X (Ioc (-ε) 0) := hβ.mono fun t ht => by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨ht.1, ht.2.trans_lt hε⟩
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with rfl | ht'
  · exact h
  have h₁ := isMIntegralCurveOn_ite (neg_lt_zero.2 hε) (by linarith : 0 < t + 1) hβ'
    (hγ.mono Ico_subset_Ici_self) hβ0
  have h₂ := isMIntegralCurveOn_ite (neg_lt_zero.2 hε) (by linarith : 0 < t + 1) hβ'
    (hδ.mono Ico_subset_Ici_self) (hβ0.trans h)
  have h₃ := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
    ⟨neg_lt_zero.2 hε, by linarith⟩ hX h₁ h₂ (by simp) ⟨by linarith, by linarith⟩ (x := t)
  simpa [ht'.not_ge] using h₃

/-- If an integral curve of a continuous field runs for all positive times and converges, then its
limit is a zero of the field. -/
theorem eq_zero_of_tendsto_atTop [IsManifold I 1 M] {p : M}
    (hX : ContinuousAt (fun x => (⟨x, X x⟩ : TangentBundle I M)) p)
    (hγ : IsMIntegralCurveOn γ X (Ici 0)) (hp : Tendsto γ atTop (𝓝 p)) : X p = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : E, w = X p := ⟨_, rfl⟩
  -- the field in the chart at `p`
  have hcoord : Tendsto (fun x => tangentCoordChange I x p x (X x)) (𝓝 p) (𝓝 w) := by
    have h := ((FiberBundle.continuousAt_totalSpace E _).1 hX).2
    have h' : tangentCoordChange I p p p (X p) = X p :=
      tangentCoordChange_self (mem_extChartAt_source (I := I) p)
    rw [hw]
    exact (congrArg 𝓝 h') ▸ h.tendsto
  by_contra hne
  have hw0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hne (hw.symm.trans h)
  obtain ⟨l, -, hl⟩ := exists_dual_vector ℝ w hw0
  have hpos : 0 < l w := by
    rw [hl]
    exact lt_of_le_of_ne (norm_nonneg w) hw0.symm
  have h₁ : ∀ᶠ t in atTop, l w / 2 < l (tangentCoordChange I (γ t) p (γ t) (X (γ t))) :=
    ((l.continuous.tendsto _).comp (hcoord.comp hp)).eventually_const_lt (half_lt_self hpos)
  have h₂ : ∀ᶠ t in atTop, γ t ∈ (extChartAt I p).source :=
    hp.eventually (extChartAt_source_mem_nhds (I := I) p)
  obtain ⟨T, hT⟩ := (h₁.and (h₂.and (eventually_gt_atTop (0 : ℝ)))).exists_forall_of_atTop
  -- the coordinate `l` of the curve grows at least linearly
  set c : ℝ → ℝ := fun t => l (extChartAt I p (γ t)) with hc
  have hderiv : ∀ t ∈ Ici T, HasDerivAt c
      (l (tangentCoordChange I (γ t) p (γ t) (X (γ t)))) t := by
    intro t ht
    obtain ⟨-, hsrc, h0⟩ := hT t ht
    have hγt := (hγ t h0.le).hasMFDerivAt (Ici_mem_nhds h0)
    have hsrc' : γ t ∈ (chartAt H p).source := extChartAt_source I p ▸ hsrc
    have h := (hasMFDerivAt_extChartAt (I := I) hsrc').comp t hγt
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    have h' := (l.hasFDerivAt.comp t h).hasDerivAt
    have hval : mfderiv I I (chartAt H p) (γ t) ((1 : ℝ) • X (γ t)) =
        tangentCoordChange I (γ t) p (γ t) (X (γ t)) := by
      rw [one_smul]
      exact DFunLike.congr_fun (mfderiv_chartAt_eq_tangentCoordChange (I := I) hsrc') _
    exact h'.congr_deriv (congrArg l hval)
  have hgrow : ∀ t ∈ Ici T, l w / 2 * (t - T) ≤ c t - c T := fun t ht =>
    (convex_Ici T).mul_sub_le_image_sub_of_le_deriv
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv s (interior_subset hs)).deriv]
        exact (hT s (interior_subset hs)).1.le) T self_mem_Ici t ht ht
  have hlim : Tendsto c atTop (𝓝 (l (extChartAt I p p))) :=
    (l.continuous.tendsto _).comp ((continuousAt_extChartAt (I := I) p).tendsto.comp hp)
  have hlin : Tendsto (fun t => l w / 2 * (t - T)) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-T) tendsto_id).const_mul_atTop (half_pos hpos)
  have : Tendsto (fun t => c t - c T) atTop atTop :=
    tendsto_atTop_mono' _ (eventually_atTop.2 ⟨T, hgrow⟩) hlin
  exact not_tendsto_nhds_of_tendsto_atTop this _ (hlim.sub_const (c T))

end Published2.Morse
