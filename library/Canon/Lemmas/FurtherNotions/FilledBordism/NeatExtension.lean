import Canon.Lemmas.Checks.BordismB.SeamFunction
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Embeddings in a half-space extend to the other side

An embedding of a manifold with boundary in a half-space, with the boundary on the bounding
hyperplane and across it there, extends to every closed manifold that contains the manifold with
boundary as a part, so that the other points go to the other side of the hyperplane.

## Main definitions and results

* `FurtherNotions.IsNeat`: the map embeds a manifold with boundary in the half-space.
* `FurtherNotions.IsNeat.exists_extension`: the extension.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {n k r : ℕ} [NeZero n] {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W]

structure IsNeat (j : W → (Fin (r + 1) → ℝ) × (Fin k → ℝ)) : Prop where
  contMDiff : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) ∞ j
  injective : Injective j
  injective_mfderiv x :
    Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) j x)
  nonneg x : 0 ≤ (j x).1 0
  isBoundaryPoint_iff x : (𝓡∂ n).IsBoundaryPoint x ↔ (j x).1 0 = 0
  exists_mfderiv_ne_zero x : (𝓡∂ n).IsBoundaryPoint x →
    ∃ v, (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) j x v).1 0 ≠ 0

/-- The first coordinate of the half-space grows in the inward directions. -/
theorem IsNeat.mfderiv_pos {j : W → (Fin (r + 1) → ℝ) × (Fin k → ℝ)} (hj : IsNeat (n := n) j)
    {w : W} (hw : (𝓡∂ n).IsBoundaryPoint w) {v : EuclideanSpace ℝ (Fin n)} (hv : 0 < v 0) :
    0 < (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) j w v).1 0 := by
  set u := extChartAt (𝓡∂ n) w w
  let p : (Fin (r + 1) → ℝ) × (Fin k → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let D : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    p.comp (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) j w)
  have hrange : range (𝓡∂ n) = {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace n
  have hu : 0 ≤ u 0 := hrange.subset (mem_range_self _)
  have hD : HasFDerivWithinAt (fun y => (j ((extChartAt (𝓡∂ n) w).symm y)).1 0) D
      {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} u := by
    have h := (hj.contMDiff.mdifferentiableAt (x := w) (by simp)).hasMFDerivAt.2
    rw [hrange] at h
    exact p.hasFDerivAt.comp_hasFDerivWithinAt u h
  have hmin : IsLocalMinOn (fun y => (j ((extChartAt (𝓡∂ n) w).symm y)).1 0)
      {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} u := by
    refine Eventually.of_forall fun y => ?_
    change (j ((extChartAt (𝓡∂ n) w).symm u)).1 0 ≤ _
    rw [extChartAt_to_inv, (hj.isBoundaryPoint_iff w).1 hw]
    exact hj.nonneg _
  have h₀ (t : EuclideanSpace ℝ (Fin n)) (ht : 0 ≤ t 0) : 0 ≤ D t := by
    refine hmin.hasFDerivWithinAt_nonneg hD (mem_posTangentConeAt_of_segment_subset ?_)
    rw [segment_eq_image']
    rintro _ ⟨s, hs, rfl⟩
    have : 0 ≤ s * t 0 := mul_nonneg hs.1 ht
    simpa using add_nonneg hu this
  have h₁ (t : EuclideanSpace ℝ (Fin n)) (ht : t 0 = 0) : D t = 0 := by
    refine le_antisymm ?_ (h₀ t ht.ge)
    have h := h₀ (-t) (by simp [ht])
    rwa [map_neg, neg_nonneg] at h
  refine (h₀ v hv.le).lt_of_ne' fun h => ?_
  obtain ⟨t, ht⟩ := hj.exists_mfderiv_ne_zero w hw
  let t : EuclideanSpace ℝ (Fin n) := t
  have h₂ := h₁ (t - (t 0 / v 0) • v) (by simp [hv.ne'])
  rw [map_sub, map_smul, h, smul_zero, sub_zero] at h₂
  exact ht h₂

/-- An embedding in the half-space extends across the boundary, in a chart, so that the further
points go to the other side of the hyperplane. -/
theorem IsNeat.exists_extension_nhds [IsManifold (𝓡∂ n) ∞ W]
    {j : W → (Fin (r + 1) → ℝ) × (Fin k → ℝ)} (hj : IsNeat (n := n) j) (w : W) :
    ∃ (f : EuclideanSpace ℝ (Fin n) → (Fin (r + 1) → ℝ) × (Fin k → ℝ))
      (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U ∧ extChartAt (𝓡∂ n) w w ∈ U ∧
      ContDiffOn ℝ ∞ f U ∧ (∀ u ∈ U, 0 ≤ u 0 → f u = j ((extChartAt (𝓡∂ n) w).symm u)) ∧
      ∀ u ∈ U, u 0 < 0 → (f u).1 0 < 0 := by
  set c := extChartAt (𝓡∂ n) w with hc
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he₀ : ℓ e₀ = 1 := by simp [ℓ, e₀]
  have hrange : range (𝓡∂ n) = {y : EuclideanSpace ℝ (Fin n) | 0 ≤ ℓ y} :=
    range_modelWithCornersEuclideanHalfSpace n
  obtain ⟨V, hV, hVc⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) w)
  rw [hrange] at hVc
  have hjc : ContDiffOn ℝ ∞ (j ∘ c.symm) (V ∩ {y | 0 ≤ ℓ y}) :=
    (hj.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm w)).contDiffOn.mono hVc
  obtain ⟨f, U, hU, hwU, hf, hfj⟩ :=
    SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds ℓ he₀ (a := 0) hjc hV
  have hw0 : 0 ≤ ℓ (c w) := hrange.subset (mem_range_self _)
  obtain hw | hw := hw0.lt_or_eq
  · exact ⟨f, U ∩ {u | 0 < ℓ u}, hU.inter (isOpen_lt continuous_const ℓ.continuous), ⟨hwU, hw⟩,
      hf.mono inter_subset_left, fun u hu => hfj u hu.1, fun u hu h => absurd hu.2 h.le.not_gt⟩
  have hbd : (𝓡∂ n).IsBoundaryPoint w :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ w)).2 hw.symm
  -- the derivative of the first coordinate in the inward direction
  let p : (Fin (r + 1) → ℝ) × (Fin k → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)
  have hfd (u) (hu : u ∈ U) : HasFDerivAt f (fderiv ℝ f u) u :=
    ((hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hfw : fderiv ℝ f (c w) = mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) j w := by
    have h := (hj.contMDiff.mdifferentiableAt (x := w) (by simp)).hasMFDerivAt.2
    refine ((𝓡∂ n).uniqueDiffOn _ (mem_range_self _)).eq (hfd _ hwU).hasFDerivWithinAt
      (h.congr_of_eventuallyEq ?_ (hfj _ hwU hw0))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hwU), self_mem_nhdsWithin]
      with u hu hu'
    exact hfj u hu (hrange.subset hu')
  have hpos : ∀ᶠ u in 𝓝 (c w), 0 < p (fderiv ℝ f u e₀) := by
    have h : 0 < p (fderiv ℝ f (c w) e₀) := by
      rw [hfw]
      exact hj.mfderiv_pos hbd (one_pos.trans_eq he₀.symm)
    refine ContinuousAt.eventually_lt continuousAt_const ?_ h
    exact p.continuous.continuousAt.comp (((hf.continuousOn_fderiv_of_isOpen hU
      (by simp)).continuousAt (hU.mem_nhds hwU)).clm_apply continuousAt_const)
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (hU.mem_nhds hwU) hV) hpos)
  -- the projection to the boundary hyperplane
  let P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun u => u - ℓ u • e₀
  have hP : Continuous P := by fun_prop
  have hPw : P (c w) = c w := by simp [P, ← hw]
  refine ⟨f, Metric.ball (c w) ε ∩ P ⁻¹' Metric.ball (c w) ε,
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage hP),
    ⟨Metric.mem_ball_self hε, by simp [hPw, hε]⟩, hf.mono fun u hu => (hB hu.1).1.1,
    fun u hu => hfj u (hB hu.1).1.1, fun u hu hu0 => ?_⟩
  have hPu : ℓ (P u) = 0 := by simp [P, he₀]
  have h₀ : p (f (P u)) = 0 := by
    rw [hfj _ (hB hu.2).1.1 hPu.ge]
    have ht : P u ∈ c.target := hVc ⟨(hB hu.2).1.2, hPu.ge⟩
    refine (hj.isBoundaryPoint_iff _).1
      ((Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := w) ?_).2 ?_)
    · rw [← extChartAt_source (𝓡∂ n)]
      exact c.map_target ht
    · rw [← hc, c.right_inv ht]
      exact hPu
  obtain ⟨z, hz, h⟩ := domain_mvt (f := fun u => p (f u)) (f' := fun u => p.comp (fderiv ℝ f u))
    (fun u hu => (p.hasFDerivAt.comp u (hfd u (hB hu).1.1)).hasFDerivWithinAt)
    (convex_ball (c w) ε) hu.1 hu.2
  have hz' : 0 < p (fderiv ℝ f z e₀) := (hB ((convex_ball (c w) ε).segment_subset hu.1 hu.2 hz)).2
  have h₁ : P u - u = (-ℓ u) • e₀ := by simp [P]
  rw [h₀, h₁, map_smul, smul_eq_mul] at h
  have h₂ : 0 < -ℓ u * p (fderiv ℝ f z e₀) := mul_pos (neg_pos.2 hu0) hz'
  change p (f u) < 0
  have h₃ : 0 - p (f u) = -ℓ u * p (fderiv ℝ f z e₀) := h
  linarith

/-- An embedding in the half-space of a manifold that lies in a closed one extends to the closed
one so that the further points go to the other side of the hyperplane. -/
theorem IsNeat.exists_extension [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W] {N : Type}
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
    [IsManifold (𝓡∂ n) ∞ N] {i : W → N} (hi : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ i) (hinj : Injective i)
    (hbij : ∀ w, Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) i w))
    {j : W → (Fin (r + 1) → ℝ) × (Fin k → ℝ)} (hj : IsNeat (n := n) j) {O : Set (Fin k → ℝ)}
    (hO : IsOpen O) (hOc : Convex ℝ O) (hOn : O.Nonempty) (hjO : ∀ w, (j w).2 ∈ O) :
    ∃ J : N → (Fin (r + 1) → ℝ) × (Fin k → ℝ),
      ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin k → ℝ)) ∞ J ∧ (∀ w, J (i w) = j w) ∧
      (∀ x ∉ range i, (J x).1 0 < 0) ∧ ∀ x, (J x).2 ∈ O := by
  let t : N → Set ((Fin (r + 1) → ℝ) × (Fin k → ℝ)) := fun x =>
    {y | (∀ w, i w = x → y = j w) ∧ (x ∉ range i → y.1 0 < 0) ∧ y.2 ∈ O}
  have ht (x) : Convex ℝ (t x) := by
    intro y hy z hz a b ha hb hab
    refine ⟨fun w hw => ?_, fun hx => ?_, hOc hy.2.2 hz.2.2 ha hb hab⟩
    · rw [hy.1 w hw, hz.1 w hw, ← add_smul, hab, one_smul]
    · exact (convex_Iio (0 : ℝ)) (hy.2.1 hx) (hz.2.1 hx) ha hb hab
  have hpos (b w : W) : 0 ≤ extChartAt (𝓡∂ n) b w 0 :=
    (range_modelWithCornersEuclideanHalfSpace n).subset (mem_range_self _)
  obtain ⟨J, hJ⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) (𝓡∂ n) ht fun x => by
    by_cases hx : x ∈ range i
    · obtain ⟨b, rfl⟩ := hx
      obtain ⟨U, L, hU, hbU, hL, hLi, hLr⟩ :=
        Checks.EmbeddedPiece.exists_local_leftInverse hi hinj hbij b
      obtain ⟨f, V, hV, hbV, hf, hfj, hf0⟩ := hj.exists_extension_nhds b
      have hV' : IsOpen (V ∩ (fun u => (f u).2) ⁻¹' O) :=
        (continuous_snd.comp_continuousOn hf.continuousOn).isOpen_inter_preimage hV hO
      refine ⟨U ∩ L ⁻¹' (V ∩ (fun u => (f u).2) ⁻¹' O),
        (hL.continuousOn.isOpen_inter_preimage hU hV').mem_nhds ⟨hbU, ?_⟩, f ∘ L,
        (contMDiffOn_iff_contDiffOn.2 hf).comp (hL.mono inter_subset_left) fun y hy => hy.2.1,
        fun y hy => ⟨fun w hw => ?_, fun hy' => ?_, hy.2.2⟩⟩
      · rw [mem_preimage, (hLi b hbU).2]
        exact ⟨hbV, by rw [mem_preimage, hfj _ hbV (hpos b b), extChartAt_to_inv]; exact hjO b⟩
      · subst hw
        have h := hLi w hy.1
        have hV := hy.2.1
        rw [h.2] at hV
        rw [comp_apply, h.2, hfj _ hV (hpos b w), (extChartAt (𝓡∂ n) b).left_inv h.1]
      · exact hf0 _ hy.2.1 (not_le.1 fun h => hy' ((hLr y hy.1).2 h))
    · obtain ⟨o, ho⟩ := hOn
      refine ⟨(range i)ᶜ, (isCompact_range hi.continuous).isClosed.isOpen_compl.mem_nhds hx,
        fun _ => (fun _ => -1, o), contMDiffOn_const, fun y hy => ⟨fun w hw => ?_, fun _ => ?_, ho⟩⟩
      · exact absurd ⟨w, hw⟩ hy
      · norm_num
  exact ⟨J, J.contMDiff, fun w => (hJ (i w)).1 w rfl, fun x => (hJ x).2.1, fun x => (hJ x).2.2⟩

end FurtherNotions
