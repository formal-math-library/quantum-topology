/-
The ratio of a family of functions vanishing on the boundary to a regular equation of it.
-/
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRatio

/-!
# Families of ratios of functions vanishing on the boundary

On a surface `M` with boundary let `h` be a regular equation of the boundary and let `H t` be a
smooth family of functions which vanish on the boundary.  If `H t = q t * h` with every `q t`
continuous, then `q` is smooth in both variables.  In a chart at a boundary point this is
Hadamard's lemma with the parameter as a further coordinate.

## Main results

* `FurtherTheorems.FRSCovariance.contMDiff_ratio`: the ratio is smooth in both variables.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.FRSCovariance

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- The parameter as a third coordinate. -/
noncomputable def withParameter (z : ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z.2 0, z.2 1, z.1]

/-- The first two coordinates. -/
noncomputable def planePart (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[y 0, y 1]

/-- Adding the parameter as a coordinate is smooth. -/
theorem contDiff_withParameter : ContDiff ℝ ∞ withParameter := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  · exact contDiff_fst

/-- Forgetting the third coordinate is smooth. -/
theorem contDiff_planePart : ContDiff ℝ ∞ planePart := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff

/-- Forgetting the parameter after adding it gives back the point of the plane. -/
@[simp]
theorem planePart_withParameter (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    planePart (withParameter z) = z.2 := by
  ext i
  fin_cases i <;> rfl

/-- The first coordinate is that of the point. -/
@[simp]
theorem withParameter_zero (z : ℝ × EuclideanSpace ℝ (Fin 2)) : withParameter z 0 = z.2 0 := rfl

/-- The third coordinate is the parameter. -/
@[simp]
theorem withParameter_two (z : ℝ × EuclideanSpace ℝ (Fin 2)) : withParameter z 2 = z.1 := rfl

/-- Forgetting the third coordinate does not increase distances. -/
theorem dist_planePart_le (y z : EuclideanSpace ℝ (Fin 3)) :
    dist (planePart y) (planePart z) ≤ dist y z := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  simp [Fin.sum_univ_succ, planePart]

/-- **Ratios in families.**  A smooth family of functions which vanish on the boundary, divided by
a regular equation of the boundary, is smooth in both variables. -/
theorem contMDiff_ratio {h : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hnn : ∀ y, 0 ≤ h y)
    (hzero : ∀ y, h y = 0 ↔ y ∈ (𝓡∂ 2).boundary M)
    (hreg : ∀ y ∈ (𝓡∂ 2).boundary M, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h y ≠ 0)
    {H : ℝ × M → ℝ} (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ H)
    (hH0 : ∀ t, ∀ x ∈ (𝓡∂ 2).boundary M, H (t, x) = 0)
    {q : ℝ × M → ℝ} (hq : ∀ t, Continuous fun x => q (t, x)) (hqe : ∀ z, H z = q z * h z.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ q := by
  have : IsManifold (𝓡∂ 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rintro ⟨t₀, x₀⟩
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint x₀ with hx | hx
  · -- inside it is a quotient
    have hne : h x₀ ≠ 0 := fun h0 =>
      (Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary) hx ((hzero x₀).1 h0)
    have hsnd : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => h z.2) (t₀, x₀) :=
      (hs.comp contMDiff_snd).contMDiffAt
    refine ((hH (t₀, x₀)).div₀ hsnd hne).congr_of_eventuallyEq ?_
    filter_upwards [hsnd.continuousAt.eventually_ne hne] with z hz
    rw [Pi.div_apply, hqe, mul_div_cancel_right₀ _ hz]
  · obtain ⟨ε, hε, G, hG, hGy⟩ := Manifold.HalfSpace.exists_halfBall_eq_coord_mul hx hs hnn
      (fun y hy => (hzero y).2 hy) (hreg x₀ hx)
    set φ := extChartAt (𝓡∂ 2) x₀ with hφ
    set K : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 ≤ y 0} ∩ ball (φ x₀) ε with hK
    have hp : φ x₀ 0 = 0 :=
      (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x₀)).1 hx
    set p : EuclideanSpace ℝ (Fin 3) := withParameter (t₀, φ x₀) with hpdef
    have hproj : ∀ y ∈ {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 0} ∩ ball p ε, planePart y ∈ K :=
      fun y hy => ⟨hy.1, by
        have := (dist_planePart_le y p).trans_lt (mem_ball.1 hy.2)
        rwa [hpdef, planePart_withParameter] at this⟩
    -- the family in the chart
    set F : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => H (y 2, φ.symm (planePart y)) with hF
    have hFs : ContDiffOn ℝ ∞ F ({y | 0 ≤ y 0} ∩ ball p ε) := by
      rw [← contMDiffOn_iff_contDiffOn]
      refine hH.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.contMDiffOn
      · exact ((contMDiffOn_extChartAt_symm x₀).mono fun y hy => (hGy y hy).1).comp
          contDiff_planePart.contMDiff.contMDiffOn hproj
    obtain ⟨G', hG', hF'⟩ := Manifold.HalfSpace.exists_eq_coord_mul (n := 3) (p := p)
      ((withParameter_zero _).trans hp) hε hFs fun y hy hy0 => by
        refine hH0 _ _
          ((Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := x₀) ?_).2 ?_)
        · rw [← extChartAt_source (𝓡∂ 2)]
          exact φ.map_target (hGy _ (hproj y hy)).1
        · rw [← hφ, φ.right_inv (hGy _ (hproj y hy)).1]
          exact hy0
    -- near the point the ratio is a quotient of smooth functions
    have hmem : ∀ t : ℝ, ∀ x ∈ φ.source, withParameter (t, φ x) ∈ ball p ε →
        withParameter (t, φ x) ∈ {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 0} ∩ ball p ε :=
      fun t x hx hb => by
        refine ⟨?_, hb⟩
        have := extChartAt_target_subset_range (I := 𝓡∂ 2) x₀ (φ.map_source hx)
        rwa [range_modelWithCornersEuclideanHalfSpace] at this
    have hwp : ∀ t : ℝ, ContinuousOn (fun x => withParameter (t, φ x)) φ.source := fun t =>
      contDiff_withParameter.continuous.comp_continuousOn
        (continuousOn_const.prodMk (continuousOn_extChartAt x₀))
    have hmaps : ∀ t : ℝ, ∀ x ∈ φ.source, withParameter (t, φ x) ∈ ball p ε → φ x ∈ K :=
      fun t x hx hb => by
        have := hproj _ (hmem t x hx hb)
        rwa [planePart_withParameter] at this
    have hloc : ∀ t : ℝ, ∀ x ∈ φ.source, withParameter (t, φ x) ∈ ball p ε →
        q (t, x) = G' (withParameter (t, φ x)) / G (φ x) := by
      intro t
      set O : Set M := φ.source ∩ (fun x => withParameter (t, φ x)) ⁻¹' ball p ε with hO
      have hOo : IsOpen O :=
        (hwp t).isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball
      have key : EqOn (fun x => q (t, x)) (fun x => G' (withParameter (t, φ x)) / G (φ x)) O := by
        refine EqOn.of_subset_closure (s := O ∩ (𝓡∂ 2).interior M) (fun x hx => ?_)
          (hq t).continuousOn ?_ inter_subset_left
          ((𝓡∂ 2).dense_interior.open_subset_closure_inter hOo)
        · -- at an interior point divide by the regular equation
          have hxK := hmaps t x hx.1.1 hx.1.2
          obtain ⟨-, hpos, heq⟩ := hGy _ hxK
          have hF'' := hF' _ (hmem t x hx.1.1 hx.1.2)
          rw [φ.left_inv hx.1.1] at heq
          simp only [hF, withParameter_two, withParameter_zero, planePart_withParameter,
            φ.left_inv hx.1.1] at hF''
          rw [hqe, heq] at hF''
          have hne : φ x 0 ≠ 0 := fun h0 => by
            have hz : h x = 0 := by rw [heq, h0, zero_mul]
            exact (Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary) hx.2 ((hzero x).1 hz)
          rw [eq_div_iff hpos.ne']
          refine mul_left_cancel₀ hne ?_
          rw [← hF'']
          ring
        · refine ContinuousOn.div ?_ ?_ fun x hx => (hGy _ (hmaps t x hx.1 hx.2)).2.1.ne'
          · exact hG'.continuousOn.comp ((hwp t).mono inter_subset_left)
              fun x hx => hmem t x hx.1 hx.2
          · exact hG.continuousOn.comp ((continuousOn_extChartAt x₀).mono inter_subset_left)
              fun x hx => hmaps t x hx.1 hx.2
      exact fun x hx hb => key ⟨hx, hb⟩
    -- hence it is smooth there
    set N : Set (ℝ × M) := (univ ×ˢ φ.source) ∩
      (fun z => withParameter (z.1, φ z.2)) ⁻¹' ball p ε with hN
    have hφs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun z : ℝ × M => φ z.2) (univ ×ˢ φ.source) :=
      ((contMDiffOn_extChartAt (x := x₀)).mono fun y hy => by simpa [hφ] using hy).comp
        contMDiffOn_snd fun z hz => hz.2
    have hws : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun z : ℝ × M => withParameter (z.1, φ z.2)) (univ ×ˢ φ.source) :=
      contDiff_withParameter.contMDiff.comp_contMDiffOn (contMDiffOn_fst.prodMk_space hφs)
    have hNo : IsOpen N := hws.continuousOn.isOpen_inter_preimage
      (isOpen_univ.prod (isOpen_extChartAt_source x₀)) isOpen_ball
    have hN0 : (t₀, x₀) ∈ N := ⟨⟨mem_univ _, mem_extChartAt_source x₀⟩, mem_ball_self hε⟩
    have hquot : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => G' (withParameter (z.1, φ z.2)) / G (φ z.2)) N := by
      refine ContMDiffOn.div₀ ?_ ?_ fun z hz => (hGy _ (hmaps _ _ hz.1.2 hz.2)).2.1.ne'
      · exact hG'.contMDiffOn.comp (hws.mono inter_subset_left)
          fun z hz => hmem _ _ hz.1.2 hz.2
      · exact hG.contMDiffOn.comp (hφs.mono inter_subset_left) fun z hz => hmaps _ _ hz.1.2 hz.2
    exact (hquot.contMDiffAt (hNo.mem_nhds hN0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hNo.mem_nhds hN0) fun z hz => hloc _ _ hz.1.2 hz.2)

end FurtherTheorems.FRSCovariance
