/-
Parallel functions of flat connections of class `C¹` on a framed three-manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.GlobalGauge
import Canon.Lemmas.FurtherTheory.EmptyLink.FlatForm

/-!
# Flat connections of class `C¹` near a point

Near every point of a framed three-manifold a flat connection with continuously differentiable
components is carried to the trivial connection by a gauge transformation of class `C¹`.

* `FurtherTheory.EmptyLink.exists_parallel_nhds`: the gauge transformation.
-/

open Metric Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open FarTopology.InstantonClosed (chartForm chartForm_apply_field lieBracket_chartVectorField
  norm_curvature_le inner_imaginary_mul)

noncomputable section

namespace FurtherTheory.EmptyLink

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A flat form of class `C¹` on a ball with imaginary quaternion values has a parallel function
with values in the unit quaternions. -/
theorem exists_unit_parallel {x₀ : E} {r : ℝ} (hr : 0 < r) {β : E → E →L[ℝ] ℍ[ℝ]}
    (hβ : ContDiffOn ℝ 1 β (ball x₀ r)) (hre : ∀ x ∈ ball x₀ r, ∀ v, (β x v).re = 0)
    (hflat : ∀ x ∈ ball x₀ r, ∀ v w, fderiv ℝ β x v w - fderiv ℝ β x w v +
      (β x v * β x w - β x w * β x v) = 0) :
    ∃ u : E → ℍ[ℝ], u x₀ = 1 ∧ ContDiffOn ℝ 1 u (ball x₀ r) ∧ (∀ x ∈ ball x₀ r, ‖u x‖ = 1) ∧
      ∀ x ∈ ball x₀ r, ∀ v, fderiv ℝ u x v = -(β x v * u x) := by
  have hmem : ∀ {x}, x ∈ ball (0 : E) r → x + x₀ ∈ ball x₀ r := fun hx => by
    simpa [dist_eq_norm] using hx
  have hmem' : ∀ {x}, x ∈ ball x₀ r → x - x₀ ∈ ball (0 : E) r := fun hx => by
    simpa [dist_eq_norm] using hx
  obtain ⟨u, hu0, hu⟩ := exists_parallel (β := fun x => β (x + x₀))
    (hβ.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx => hmem hx)
    fun x hx v w => by
      rw [fderiv_comp_add_right]
      exact hflat _ (hmem hx) v w
  have hd : ∀ x ∈ ball x₀ r, HasFDerivAt (fun x => u (x - x₀))
      (-(((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (u (x - x₀))).comp (β x))) x := fun x hx => by
    have h := (hu _ (hmem' hx)).comp x ((hasFDerivAt_id x).sub_const x₀)
    rw [sub_add_cancel] at h
    exact h
  have hc : ContinuousOn (fun x => u (x - x₀)) (ball x₀ r) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  refine ⟨fun x => u (x - x₀), by simpa using hu0 hr, ?_, fun x hx => ?_, fun x hx v => ?_⟩
  · refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) isOpen_ball).2
      ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp,
        contDiffOn_zero.2 (ContinuousOn.congr ?_ fun x hx => (hd x hx).fderiv)⟩
    exact (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.continuous.comp_continuousOn hc).clm_comp
      hβ.continuousOn).neg
  · have hn : ∀ y ∈ ball x₀ r, HasFDerivAt (fun x => ‖u (x - x₀)‖ ^ 2) (0 : E →L[ℝ] ℝ) y :=
      fun y hy => by
        refine (hd y hy).norm_sq.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
        simp [inner_imaginary_mul (hre y hy v)]
    have h := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x₀ r).isPreconnected
      (fun y hy => (hn y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hn y hy).fderiv) hx (mem_ball_self hr)
    simp only [sub_self, hu0 hr, norm_one, one_pow] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  · rw [(hd x hx).fderiv]
    simp

end Euclidean

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {b : Form M}

/-- A form of class `C¹` read in a chart is of class `C¹`. -/
theorem contDiffOn_chartForm_one (p : M) (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a)) :
    ContDiffOn ℝ 1 (chartForm e p b) (extChartAt (𝓡 3) p).target := by
  refine (ContDiffOn.sum fun j _ => ?_).clm_comp
    ((Manifold.contDiffOn_inverse_frameCoordinateFrame e.isFrame fun y hy => hy).of_le (by simp))
  exact (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) ℍ[ℝ]
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)).contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 ((hb j).comp_contMDiffOn (contMDiffOn_extChartAt_symm p)))

/-- **A flat form of class `C¹` read in a chart is flat.** -/
theorem chartForm_flat (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a))
    (hflat : starCurvature e b = 0) (p : M) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) p).target) (v w : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (chartForm e p b) y v w - fderiv ℝ (chartForm e p b) y w v +
      (chartForm e p b y v * chartForm e p b y w - chartForm e p b y w * chartForm e p b y v) =
        0 := by
  set G := chartForm e p b
  set X : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun k => Manifold.chartVectorField (e.toFun k) p
  have hT : (extChartAt (𝓡 3) p).target ∈ 𝓝 y :=
    (Manifold.isOpen_extChartAt_target_of_boundaryless p).mem_nhds hy
  have hG : DifferentiableAt ℝ G y :=
    ((contDiffOn_chartForm_one p hb).contDiffAt hT).differentiableAt one_ne_zero
  have hX : ∀ k, DifferentiableAt ℝ (X k) y := fun k => ((Manifold.contDiffOn_chartVectorField
    (Manifold.contMDiff_totalSpace_of_isLocalFrameOn e.isFrame k) p).contDiffAt
      hT).differentiableAt (by simp)
  -- the curvature on the fields
  have hd : ∀ k l, fderiv ℝ G y (X k y) (X l y) + G y (fderiv ℝ (X l) y (X k y)) =
      e.deriv k (b l) ((extChartAt (𝓡 3) p).symm y) := by
    intro k l
    have h1 := congrArg (fun T => T (X k y))
      (hG.hasFDerivAt.clm_apply (hX l).hasFDerivAt).fderiv
    have h2 : (fun z => G z (X l z)) =ᶠ[𝓝 y] b l ∘ (extChartAt (𝓡 3) p).symm :=
      eventually_of_mem hT fun z hz => chartForm_apply_field p b hz l
    simp only [h2.fderiv_eq, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at h1
    rw [Manifold.fderiv_comp_extChartAt_symm_chartVectorField (e.toFun k) p hy
      ((hb l _).mdifferentiableAt one_ne_zero)] at h1
    exact (add_comm _ _).trans h1.symm
  have hF : ∀ i j, fderiv ℝ G y (X i y) (X j y) - fderiv ℝ G y (X j y) (X i y) +
      (G y (X i y) * G y (X j y) - G y (X j y) * G y (X i y)) = 0 := fun i j => by
    have hsum : G y (fderiv ℝ (X j) y (X i y)) - G y (fderiv ℝ (X i) y (X j y)) =
        ∑ k, Manifold.structureFunction e.isFrame i j k ((extChartAt (𝓡 3) p).symm y) •
          b k ((extChartAt (𝓡 3) p).symm y) := by
      rw [← map_sub]
      refine (congrArg (G y) (lieBracket_chartVectorField e.isFrame p hy i j)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, chartForm_apply_field p b hy k]
    have h := norm_le_zero_iff.1 (norm_curvature_le (e := e) (A := b) (C := 0)
      (x := (extChartAt (𝓡 3) p).symm y)
      (fun a => norm_le_zero_iff.2 (congrFun (congrFun hflat a) _)) i j)
    rw [← hsum, ← hd i j, ← hd j i, Ring.lie_def, ← chartForm_apply_field p b hy i,
      ← chartForm_apply_field p b hy j] at h
    rw [← h]
    abel
  -- all vectors are combinations of the fields
  set Ti := (Manifold.frameCoordinateFrame p (ContinuousLinearEquiv.refl ℝ _) e.toFun y).inverse
  have hexp : ∀ v, ∑ i, Ti v i • X i y = v := fun v => by
    conv_rhs => rw [← (Manifold.isInvertible_frameCoordinateFrame
      (L := ContinuousLinearEquiv.refl ℝ _) e.isFrame hy).self_apply_inverse v,
      Manifold.frameCoordinateFrame_apply]
    simp [Ti, X, Manifold.frameCoordinateField]
  set P := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).bilinearComp (G y) (G y)
  set S := (fderiv ℝ G y - (fderiv ℝ G y).flip) + (P - P.flip)
  have hS : ∀ i j, S (X i y) (X j y) = 0 := hF
  show S v w = 0
  rw [← hexp v, ← hexp w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, hS, smul_zero, Finset.sum_const_zero]

/-- **Parallel functions near a point.**  A flat connection of class `C¹` is carried to the trivial
one, near every point, by a gauge transformation of class `C¹` near the constant `1`. -/
theorem exists_parallel_nhds (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a))
    (hre : ∀ a x, (b a x).re = 0) (hflat : starCurvature e b = 0) (p : M) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ u : M → ℍ[ℝ], ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 u U ∧
      ∀ x ∈ U, ‖u x‖ = 1 ∧ ‖u x - 1‖ < ε ∧ ∀ a, e.deriv a u x = -(b a x * u x) := by
  set χ := extChartAt (𝓡 3) p
  have hT : IsOpen χ.target := Manifold.isOpen_extChartAt_target_of_boundaryless p
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT (χ p) (mem_extChartAt_target p)
  obtain ⟨u, hu0, hu, hu1, hud⟩ := exists_unit_parallel hr
    ((contDiffOn_chartForm_one (e := e) p hb).mono hrT)
    (fun x _ v => by
      simp only [chartForm, ContinuousLinearMap.comp_apply, sum_apply,
        ContinuousLinearMap.smulRight_apply]
      exact Finset.sum_induction _ (fun q : ℍ[ℝ] => q.re = 0) (fun q q' h h' => by simp [h, h'])
        (by simp) fun j _ => by simp [hre])
    fun x hx v w => chartForm_flat hb hflat p (hrT hx) v w
  have hcont : ContinuousAt u (χ p) :=
    (hu.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr)))
  obtain ⟨r', hr', hur'⟩ := Metric.continuousAt_iff.1 hcont ε hε
  refine ⟨(chartAt _ p).source ∩ χ ⁻¹' ball (χ p) (min r r'),
    isOpen_extChartAt_preimage p isOpen_ball,
    ⟨mem_chart_source _ p, mem_ball_self (lt_min hr hr')⟩, fun z => u (χ z), ?_, fun z hz => ?_⟩
  · exact (contMDiffOn_iff_contDiffOn.2 hu).comp
      ((contMDiffOn_extChartAt (x := p)).mono fun z hz => hz.1)
      fun z hz => ball_subset_ball (min_le_left _ _) hz.2
  have hzr : χ z ∈ ball (χ p) r := ball_subset_ball (min_le_left _ _) hz.2
  refine ⟨hu1 _ hzr, ?_, fun a => ?_⟩
  · have h := hur' (ball_subset_ball (min_le_right _ _) hz.2)
    rwa [hu0, dist_eq_norm] at h
  have hy : χ z ∈ χ.target := hrT hzr
  have hzy : χ.symm (χ z) = z := χ.left_inv (by rw [extChartAt_source]; exact hz.1)
  have hux : DifferentiableAt ℝ u (χ z) :=
    (hu.differentiableOn one_ne_zero _ hzr).differentiableAt (isOpen_ball.mem_nhds hzr)
  have humz : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => u (χ z)) z :=
    hux.mdifferentiableAt.comp z
      ((contMDiffAt_extChartAt' (x := p) (n := ∞) hz.1).mdifferentiableAt (by simp))
  have h := Manifold.fderiv_comp_extChartAt_symm_chartVectorField (e.toFun a) p hy
    (h := fun z => u (χ z)) (by rw [hzy]; exact humz)
  have hev : ((fun z => u (χ z)) ∘ χ.symm) =ᶠ[𝓝 (χ z)] u :=
    eventually_of_mem (hT.mem_nhds hy) fun y hy => by simp [χ.right_inv hy]
  rw [hzy, hev.fderiv_eq, hud _ hzr, chartForm_apply_field p b hy, hzy] at h
  exact h.symm

end FurtherTheory.EmptyLink
