/-
Bounds at glued connections which do not depend on the length of the neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Constants
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Gap
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Glue
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Interpolation
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OtherMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Nearby

/-!
# Bounds at glued connections

Let two connections over the halves of an orbifold with a long neck be close to each other on the
neck.  The constants of the estimates at the glued connection are bounded by those at the two
connections, and do not depend on the length of the neck.  The metrics may be changed off the neck.

## Main definition

* `FurtherProofs.Orbifold.neckBound K`: the constant.

## Main results

* `FurtherProofs.Orbifold.LongNeck.isSliceBound_glue`: the glued connection.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.InstantonKnot (abs_deriv_neckLeft_le neckSlope neckSlope_nonneg)
open FurtherProofs.PropertyP (FormSpace IsSobolevPiece twoPartsConst neckLeft
  contDiff_neckLeft lateNeckTime_neg)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L] [I'.Boundaryless] {E'' : Type*}
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I'' R] [I''.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I' L 4}
  {T'' : MetricFrame I'' R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {G : T.Stretch} {G' : T'.Stretch}
  {G'' : T''.Stretch} {X : LongNeck T' s T'' s' T r} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {a : L → FormSpace} {b : R → FormSpace}
  {y : M} {ε : ℝ} {K : ℝ≥0}

/-- The constant at glued connections. -/
def neckBound (K : ℝ≥0) : ℝ≥0 := 4 * K + twoPartsConst 4 1 K + 12

namespace LongNeck

omit [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] in
/-- The components of a one-form which is given on the left half. -/
private theorem components_left (h : X.IsHalfMetric G G') {A : M → FormSpace} (hy : X.time y < r)
    (hA : A y = a (X.left.symm y)) : G.components A y = G'.components a (X.left.symm y) := by
  obtain ⟨h1, h2⟩ := X.apply_left_symm hy
  have h3 := h.apply_eq (x := X.left.symm y) (by linarith)
  rw [X.left.right_inv h1] at h3
  ext i : 1
  simp only [G.components_apply, G'.components_apply, h3, hA]

omit [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] in
/-- The glued connection is close to `a` on the left half, also for the new metrics. -/
private theorem norm_components_glue_sub_le (h : X.IsHalfMetric G G')
    (hab : ∀ y, |X.time y| ≤ r / 2 → ‖b (X.right.symm y) - a (X.left.symm y)‖ ≤ ε) (hε : 0 ≤ ε)
    (hy : X.time y ≤ r / 2) :
    ‖G.components (X.glue a b) y - G'.components a (X.left.symm y)‖ ≤ ε := by
  have hr := X.pos
  rcases le_or_gt (X.time y) (-(r / 2)) with h0 | h0
  · rw [components_left h (by linarith) (X.glue_eq a b h0), sub_self, norm_zero]
    exact hε
  · obtain ⟨h1, h2⟩ := X.apply_left_symm (y := y) (by linarith)
    rw [G.components_of_eq_one _ (h.eq_one_of_mem ⟨by linarith, by linarith⟩),
      G'.components_of_eq_one _ (h.eq_one (by linarith)), X.glue_sub, norm_smul,
      Real.norm_of_nonneg (X.swap.weight_nonneg y)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (X.swap.weight_le_one y)).trans
      (hab y (abs_le.2 ⟨h0.le, hy⟩))

omit [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] in
/-- Connections which are close to a bounded one are bounded. -/
private theorem norm_components_glue_le (h' : X.IsHalfMetric G G') (h'' : X.swap.IsHalfMetric G G'')
    (ha : ∀ x, ‖G'.components a x‖ ≤ K) (hb : ∀ x, ‖G''.components b x‖ ≤ K) (y : M) :
    ‖G.components (X.glue a b) y‖ ≤ K := by
  have hr := X.pos
  rcases le_or_gt (X.time y) (-(r / 2)) with h0 | h0
  · rw [components_left h' (by linarith) (X.glue_eq a b h0)]
    exact ha _
  rcases le_or_gt (r / 2) (X.time y) with h1 | h1
  · have h2 := X.swap.glue_eq b a (y := y) (by rw [swap_time]; linarith)
    rw [swap_glue] at h2
    rw [components_left h'' (by rw [swap_time]; linarith) h2]
    exact hb _
  · obtain ⟨-, h2⟩ := X.apply_left_symm (y := y) (by linarith)
    obtain ⟨-, h3⟩ := X.swap.apply_left_symm (y := y) (by rw [swap_time]; linarith)
    rw [swap_time] at h3
    have h4 := ha (X.left.symm y)
    have h5 := hb (X.right.symm y)
    rw [G'.components_of_eq_one _ (h'.eq_one (by linarith))] at h4
    rw [G''.components_of_eq_one _ (h''.eq_one (by rw [← swap_left, h3]; linarith))] at h5
    rw [G.components_of_eq_one _ (h'.eq_one_of_mem ⟨by linarith, by linarith⟩), glue]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (X.weight_nonneg y),
      Real.norm_of_nonneg (X.swap.weight_nonneg y)]
    refine (add_le_add (mul_le_mul_of_nonneg_left h4 (X.weight_nonneg y))
      (mul_le_mul_of_nonneg_left h5 (X.swap.weight_nonneg y))).trans_eq ?_
    rw [← add_mul, X.weight_add, one_mul]

omit [I.Boundaryless] [I'.Boundaryless] [I''.Boundaryless] in
/-- The gradient of the weights. -/
private theorem abs_frameDeriv_weight_le (X : LongNeck T' s T'' s' T r) (i : Fin 4) (y : M) :
    |T.frameDeriv i X.weight y| ≤ 2 * neckSlope / r := by
  have h1 (t : ℝ) : |deriv (fun t => neckLeft t ^ 2) t| ≤ 2 * neckSlope := by
    have h2 : HasDerivAt neckLeft (deriv neckLeft t) t :=
      (contDiff_neckLeft.differentiable (by simp)).differentiableAt.hasDerivAt
    have h3 : deriv (fun t => neckLeft t ^ 2) t = 2 * (neckLeft t * deriv neckLeft t) := by
      refine (h2.pow 2).deriv.trans ?_
      simp
      ring
    rw [h3, abs_mul, abs_mul, abs_two]
    gcongr
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (abs_deriv_neckLeft_le t)
  have h2 := X.isNeckTime.sum_sq_frameDeriv_comp_le X.pos (contDiff_neckLeft.pow 2) h1 y
  exact abs_le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun i => T.frameDeriv i X.weight y ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)).trans h2)
      (div_nonneg (mul_nonneg zero_le_two neckSlope_nonneg) X.pos.le)


omit [I''.Boundaryless] in
/-- The self-dual curvature of a connection which is given on the left half. -/
private theorem selfDualCurvature_left (h : X.IsHalfMetric G G')
    (hF' : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) {A : M → FormSpace}
    (hA : F.IsConnection A) (hy : X.time y < r) (hAa : A =ᶠ[𝓝 y] a ∘ X.left.symm) (i : Fin 3) :
    (F.stretch G).selfDualCurvature (G.components A) i y =
      (F'.stretch G').selfDualCurvature (G'.components a) i (X.left.symm y) := by
  obtain ⟨h1, -⟩ := X.apply_left_symm hy
  have h2 := X.left.map_target h1
  have h3 : A ∘ X.left =ᶠ[𝓝 (X.left.symm y)] a := by
    have h4 := (X.left.continuousAt h2).tendsto
    rw [X.left.right_inv h1] at h4
    filter_upwards [h4.eventually hAa, X.left.open_source.mem_nhds h2] with x hx hx'
    exact hx.trans (congrArg a (X.left.left_inv hx'))
  have h5 := QuaternionBundle.equation_comp hF' (G := G) (G' := G') (fun x hx => h.apply_eq (by
    rwa [X.isNeckHalf_left.source_eq] at hx)) h2 (hA.1.isSmoothAt _) h3
  rw [X.left.right_inv h1] at h5
  exact (congrArg (fun v : FormSpace => v i.succ) h5).symm

omit [I''.Boundaryless] in
/-- The self-dual curvature on the neck, where the metric is not changed. -/
private theorem selfDualCurvature_neck (h : X.IsHalfMetric G G')
    (hF' : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left) (ha : F'.IsConnection a)
    (hy : X.time y ∈ Ico (-r) r) (i : Fin 3) : F.forms.IsDiffAt (a ∘ X.left.symm) y ∧
      F.selfDualCurvature (a ∘ X.left.symm) i y =
        (F'.stretch G').selfDualCurvature (G'.components a) i (X.left.symm y) := by
  obtain ⟨h1, h0⟩ := X.apply_left_symm hy.2
  refine ⟨(hF'.symm.forms.isDiffAt_comp_iff h1).2 (ha.1.isDiffAt _), ?_⟩
  rw [QuaternionBundle.selfDualCurvature_comp hF'.symm h1 (ha.1.isDiffAt _)]
  have h2 (j k : Fin 4) : (F'.stretch G').curvature (G'.components a) j k (X.left.symm y) =
      F'.curvature a j k (X.left.symm y) := by
    rw [F'.curvature_stretch G' (ha.1.isSmoothAt _), h.eq_one (by linarith [hy.1])]
    simp [PropertyP.rotated, Matrix.one_apply]
  simp only [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, h2]


/-- The self-dual curvature of the glued connection. -/
private theorem norm_selfDualCurvature_glue_le (h' : X.IsHalfMetric G G')
    (h'' : X.swap.IsHalfMetric G G'')
    (hF' : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hF'' : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    (ha' : ∀ i x, ‖(F'.stretch G').selfDualCurvature (G'.components a) i x‖ ≤ K)
    (hb' : ∀ i x, ‖(F''.stretch G'').selfDualCurvature (G''.components b) i x‖ ≤ K)
    (hab : ∀ y, |X.time y| ≤ r / 2 → ‖b (X.right.symm y) - a (X.left.symm y)‖ ≤ ε) (hε : ε ≤ 1)
    (hr : neckSlope ≤ r) (i : Fin 3) (y : M) :
    ‖(F.stretch G).selfDualCurvature (G.components (X.glue a b)) i y‖ ≤ K + 12 := by
  have hr0 := X.pos
  have hA := X.isConnection_glue hF' hF'' ha hb
  have hc : Continuous X.time := X.isNeckTime.contMDiff.continuous
  rcases lt_or_ge (X.time y) (-(r / 2)) with h0 | h0
  · rw [selfDualCurvature_left h' hF' hA (by linarith) (a := a) ?_]
    · exact (ha' i _).trans (by norm_num)
    · filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h0] with z hz
      exact X.glue_eq a b (le_of_lt hz)
  rcases lt_or_ge (r / 2) (X.time y) with h1 | h1
  · rw [selfDualCurvature_left h'' hF'' hA (by rw [swap_time]; linarith) (a := b) ?_]
    · exact (hb' i _).trans (by norm_num)
    · filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h1] with z hz
      rw [← swap_glue]
      exact X.swap.glue_eq b a (by rw [swap_time]; linarith [show r / 2 < X.time z from hz])
  obtain ⟨h2, h3⟩ := selfDualCurvature_neck h' hF' ha (y := y) ⟨by linarith, by linarith⟩ i
  obtain ⟨h4, h5⟩ := selfDualCurvature_neck h'' hF'' hb (y := y)
    ⟨by rw [swap_time]; linarith, by rw [swap_time]; linarith⟩ i
  have h6 : X.glue a b = fun z => AffineMap.lineMap ((a ∘ X.left.symm) z) ((b ∘ X.right.symm) z)
      (X.swap.weight z) := by
    funext z
    rw [AffineMap.lineMap_apply_module']
    exact eq_add_of_sub_eq (X.glue_sub a b z)
  have h7 (j k : Fin 4) : (F.stretch G).curvature (G.components (X.glue a b)) j k y =
      F.curvature (X.glue a b) j k y := by
    rw [F.curvature_stretch G (hA.1.isSmoothAt _), h'.eq_one_of_mem ⟨by linarith, by linarith⟩]
    simp [PropertyP.rotated, Matrix.one_apply]
  have h8 : (F.stretch G).selfDualCurvature (G.components (X.glue a b)) i y =
      F.selfDualCurvature (X.glue a b) i y := by
    simp only [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, h7]
  have h9 := QuaternionBundle.norm_selfDualCurvature_lineMap_sub_le h2 h4
    (X.swap.contMDiff_weight.isDiffFunctionAt _)
    ⟨X.swap.weight_nonneg y, X.swap.weight_le_one y⟩ (X.swap.abs_frameDeriv_weight_le · y)
    (hab y (abs_le.2 ⟨h0, h1⟩)) i
  have h10 := hab y (abs_le.2 ⟨h0, h1⟩)
  have h11 : 2 * neckSlope / r ≤ 2 := (div_le_iff₀ hr0).2 (by linarith)
  have h12 := X.swap.weight_nonneg y
  have h13 := X.swap.weight_le_one y
  have h14 := (norm_nonneg _).trans h10
  rw [h8, h6, add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h9.trans ?_) ?_)
  · refine (mul_le_mul (by linarith : _ ≤ (12 : ℝ)) (h10.trans hε) (norm_nonneg _)
      (by norm_num)).trans_eq (mul_one _)
  · rw [AffineMap.lineMap_apply_module, h3, h5]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h13), Real.norm_of_nonneg h12]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ha' i _) (sub_nonneg.2 h13))
      (mul_le_mul_of_nonneg_left (hb' i _) h12)).trans_eq (by ring)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [T2Space L]
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R] [T2Space R]

/-- The gap at the glued connection. -/
private theorem hasGap_glue (h' : X.IsHalfMetric G G') (h'' : X.swap.IsHalfMetric G G'')
    (hF' : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hF'' : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    (hK' : (F'.stretch G').HasGap (G'.components a) K)
    (hK'' : (F''.stretch G'').HasGap (G''.components b) K)
    (hab : ∀ y, |X.time y| ≤ r / 2 → ‖b (X.right.symm y) - a (X.left.symm y)‖ ≤ ε) (hε0 : 0 ≤ ε)
    (hr : 2 < r) (hsmall : 4 * (K * (neckSlope / (r - 2) + 2 * ε)) ≤ 1) :
    (F.stretch G).HasGap (G.components (X.glue a b)) (4 * K) := by
  have hF₁ := isIdentification_stretch_left h' h'' hr hF'
  have hF₂ := isIdentification_stretch_right h' h'' hr hF''
  have hA := X.isConnection_glue hF' hF'' ha hb
  refine (X.stretch h' h'' hr).hasGap hF₁ hF₂ hK' hK'' (ε := ε) (fun y hy => ?_)
    (fun y hy => ?_) hε0 (fun C hC => ((F.isConnection_components G).2 hA).1.memLp_restrict ∞ hC)
    hsmall
  · have h1 := time_lt_of_stretch h' h'' hr hy
    exact norm_components_glue_sub_le h' hab hε0 (by linarith)
  · have h1 := time_lt_of_stretch (X := X.swap) h'' (by simpa only [swap_swap] using h') hr (y := y)
      (by
        rw [stretch_time] at hy ⊢
        rw [swap_time, lateNeckTime_neg]
        linarith)
    have h2 := norm_components_glue_sub_le (X := X.swap) (a := b) (b := a) h'' (fun y hy => by
      rw [swap_time, abs_neg] at hy
      exact (norm_sub_rev _ _).trans_le (hab y hy)) hε0 (y := y) (by linarith)
    rwa [swap_glue] at h2

/-- **The constants of the estimates at the glued connection** do not depend on the length of the
neck. -/
theorem isSliceBound_glue (h' : X.IsHalfMetric G G')
    (h'' : X.swap.IsHalfMetric G G'')
    (hF' : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hF'' : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (ha : F'.IsConnection a) (hb : F''.IsConnection b)
    (hK' : (F'.stretch G').IsSliceBound (G'.components a) K)
    (hK'' : (F''.stretch G'').IsSliceBound (G''.components b) K)
    (hC' : (F'.stretch G').HasGap (G'.components a) K)
    (hC'' : (F''.stretch G'').HasGap (G''.components b) K)
    (hS' : (T'.stretch G').IsSobolevPiece univ K)
    (hS'' : (T''.stretch G'').IsSobolevPiece univ K)
    (hab : ∀ y, |X.time y| ≤ r / 2 → ‖b (X.right.symm y) - a (X.left.symm y)‖ ≤ ε)
    (hε : ε ∈ Icc 0 1) (hr : neckSlope + 3 < r)
    (hsmall : 4 * (K * (neckSlope / (r - 2) + 2 * ε)) ≤ 1) :
    (F.stretch G).IsSliceBound (G.components (X.glue a b)) (neckBound K) ∧
      (F.stretch G).HasGap (G.components (X.glue a b)) (neckBound K) ∧
        (T.stretch G).IsSobolevPiece univ (neckBound K) := by
  have hs := neckSlope_nonneg
  have hr2 : 2 < r := by linarith
  have hF₁ := isIdentification_stretch_left h' h'' hr2 hF'
  have hF₂ := isIdentification_stretch_right h' h'' hr2 hF''
  have hS := (X.stretch h' h'' hr2).isSobolevPiece (by linarith) hS' hS''
  have h1 : 4 * K ≤ neckBound K := by
    rw [neckBound, add_assoc]
    exact le_self_add
  have h2 : twoPartsConst 4 1 K + 1 ≤ neckBound K := by
    rw [neckBound, add_assoc]
    exact le_add_left (by gcongr; norm_num)
  have h3 : K + 12 ≤ neckBound K := by
    rw [neckBound]
    gcongr
    exact (le_mul_of_one_le_left' (by norm_num)).trans le_self_add
  have h4 := (X.stretch h' h'' hr2).isCurvatureBound (F := (F.stretch G).imaginaryForms)
    (hF₁.forms.restrict _ _) (hF₂.forms.restrict _ _) hK'.isCurvatureBound hK''.isCurvatureBound
  have h5 := (hasGap_glue h' h'' hF' hF'' ha hb hC' hC'' hab hε.1 hr2 hsmall).mono h1
  refine ⟨⟨⟨(neckBound K).coe_nonneg, fun u hu i j x => (h4.norm_extDeriv_le u hu i j x).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_self_add.trans h3)) (norm_nonneg _))⟩,
    fun J => ((F.stretch G).imaginaryForms.isEmbedded hS J).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.2 h2) _),
    fun x => (norm_components_glue_le h' h'' hK'.norm_le hK''.norm_le x).trans
      (NNReal.coe_le_coe.2 (le_self_add.trans h3)),
    fun i x => (norm_selfDualCurvature_glue_le h' h'' hF' hF'' ha hb hK'.curvature_le
      hK''.curvature_le hab hε.2 (by linarith) i x).trans (NNReal.coe_le_coe.2 h3),
    h5.hasPrimitives⟩, h5, hS.mono le_rfl (le_self_add.trans h2)⟩

end LongNeck

end FurtherProofs.Orbifold
