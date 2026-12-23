/-
Variations along a flow line become orthogonal to the gauge orbits exponentially fast.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.NearPair
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Solutions

/-!
# Variations and gauge orbits along a flow line

Let a path `w` of variations along a flow line between non-degenerate monopoles tend to zero at both
ends and solve the linearised equation up to a path of gauge directions with compact support in
time.  Then the function `S* w`, which measures the part of `w` along the gauge orbits, decays
exponentially.

## Main results

* `FurtherProofs.MonopoleKnot.exists_norm_le_of_eventually`: bounded families.
* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_fieldNorm_velocity_le`: the velocity decays.
* `FurtherProofs.MonopoleKnot.IsFlowLine.exists_abs_orbitAdjoint_le`: the theorem.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- A continuous family over a compact space which is close to continuous functions at both ends is
bounded. -/
theorem exists_norm_le_of_eventually {Y V : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [NormedAddCommGroup V] {f : ℝ → Y → V} (hf : Continuous fun p : ℝ × Y => f p.1 p.2)
    {g g' : Y → V} (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ᶠ t in atBot, ∀ y, ‖f t y - g y‖ < 1) (h' : ∀ᶠ t in atTop, ∀ y, ‖f t y - g' y‖ < 1) :
    ∃ C : ℝ, ∀ t y, ‖f t y‖ ≤ C := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 h
  obtain ⟨b, hb⟩ := eventually_atTop.1 h'
  obtain ⟨A, hA⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn hg'.continuousOn
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max (max (1 + A) (1 + B)) C, fun t y => ?_⟩
  rcases le_total t a with h1 | h1
  · refine le_max_of_le_left (le_max_of_le_left ?_)
    linarith [norm_le_norm_sub_add (f t y) (g y), ha t h1 y, hA y (mem_univ y)]
  rcases le_total b t with h2 | h2
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    linarith [norm_le_norm_sub_add (f t y) (g' y), hb t h2 y, hB y (mem_univ y)]
  · exact le_max_of_le_right (hC (t, y) ⟨⟨h1, h2⟩, mem_univ y⟩)

/-- A continuous family over a compact space which vanishes outside a bounded interval decays
exponentially. -/
theorem exists_norm_le_exp_of_eq_zero {Y V : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [NormedAddCommGroup V] {f : ℝ → Y → V} (hf : Continuous fun p : ℝ × Y => f p.1 p.2) {R δ : ℝ}
    (hδ : 0 ≤ δ) (hR : ∀ t, R ≤ |t| → ∀ y, f t y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t y, ‖f t y‖ ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨D, hD⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := Y))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|D| * Real.exp (δ * R), by positivity, fun t y => ?_⟩
  rcases le_total R |t| with ht | ht
  · rw [hR t ht, norm_zero]
    positivity
  · refine (hD (t, y) ⟨abs_le.1 ht, mem_univ y⟩).trans ((le_abs_self D).trans ?_)
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (abs_nonneg D) (Real.one_le_exp (by nlinarith))

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The adjoint of the infinitesimal action vanishes at zero. -/
theorem orbitAdjoint_zero (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u))
    (hx : IsSmoothField x) : orbitAdjoint e.isFrame u x 0 = 0 := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  funext y
  have h1 := orbitAdjoint_add (e := e) hn hx h0 h0 y
  rwa [add_zero, left_eq_add] at h1

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The adjoint of the infinitesimal action on a smooth family. -/
theorem isSmoothFamily_orbitAdjoint
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)) (hz : IsSmoothFamily z)
    {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) :
    FarTopology.InstantonClosed.IsSmoothFamily fun t => orbitAdjoint e.isFrame u (z t) (w t) := by
  have h1 : ∀ i, FarTopology.InstantonClosed.IsSmoothFamily fun s y => (w s).1 y i := fun i =>
    contMDiff_pi_space.1 hw.1 i
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      spinorSMul (direction e.isFrame u y) Complex.I 1 :=
    contMDiff_spinorSMul hn contMDiff_const contMDiff_const
  have h2 := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiff
    (hz.2.prodMk_space (hc.comp contMDiff_snd))
  refine ((contMDiff_const (c := (1 / 2 : ℝ))).mul (contMDiff_finsetSum fun i _ =>
    (FarTopology.InstantonClosed.contMDiff_deriv_family e (h1 i) i).add
      (((contMDiff_frameDivergence e.isFrame i).comp contMDiff_snd).mul (h1 i)))).add
        (((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
          (h2.prodMk_space hw.2)).congr fun p => ?_)
  simp [spinorSMul]

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- The adjoint of the infinitesimal action on pairs and variations that converge. -/
theorem tendsto_orbitAdjoint {l : Filter ℝ} {w : ℝ → MonopoleFloer.Field Y}
    {h : MonopoleFloer.Field Y} (hw : ∀ t, IsSmoothField (w t)) (hh : IsSmoothField h)
    (hz : TendsToField e.toFun l z x) (hl : TendsToField e.toFun l w h) (y : Y) :
    Tendsto (fun t => orbitAdjoint e.isFrame u (z t) (w t) y) l
      (𝓝 (orbitAdjoint e.isFrame u x h y)) := by
  have h1 : ∀ i, TendsSmoothly e.toFun l (fun t y => (w t).1 y i) fun y => h.1 y i := fun i =>
    tendsSmoothly_clm_apply e.isFrame (fun t => (hw t).1) hh.1
      (A := fun _ => ContinuousLinearMap.proj i) contMDiff_const hl.1
  refine ((tendsto_finsetSum _ fun i _ => ?_).const_mul _).add ?_
  · refine Tendsto.add ?_ ((tendsto_of_tendsSmoothly (h1 i) y).const_mul _)
    exact Metric.tendsto_nhds.2 fun ε hε => (h1 i [i] ε hε).mono fun t ht => by
      rw [dist_eq_norm]
      exact ht y
  · exact ((tendsto_of_tendsSmoothly hz.2 y).mul_const _).inner (tendsto_of_tendsSmoothly hl.2 y)

variable
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame e.isFrame u q)
  (hx : IsMonopole e.isFrame u q x ∧ IsNondegenerate e.isFrame u q (blowUp e.toFun x))
  (hy : IsMonopole e.isFrame u q y ∧ IsNondegenerate e.isFrame u q (blowUp e.toFun y))
  (hz : IsFlowLine e.isFrame u q x y z)

include hu hu0 hq

omit [ConnectedSpace Y] in
/-- The adjoint of the infinitesimal action along a path of variations. -/
theorem hasDerivAt_orbitAdjoint_pairFlow {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w)
    (hz : IsSmoothFamily z) (hflow : ∀ t, timeDeriv 1 z t = -gradient e.isFrame u q (z t)) (t : ℝ)
    (y : Y) : HasDerivAt (fun s => orbitAdjoint e.isFrame u (z s) (w s) y)
      (orbitAdjoint e.isFrame u (z t) (pairFlow e.isFrame u q z w t) y +
        2 * ⟪spinorSMul (direction e.isFrame u y) Complex.I ((timeDeriv 1 z t).2 y), (w t).2 y⟫)
      t := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hg := isSmoothMap_gradient hn hq.smooth
  have hzt := isSmoothField_slice hz t
  have hwt := isSmoothField_slice hw t
  refine (hasDerivAt_orbitAdjoint hz hw t y).congr_deriv ?_
  rw [pairFlow, orbitAdjoint_add hn hzt
    (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) t)
    (isSmoothField_fieldDerivative hg hzt hwt), orbitAdjoint_fieldDerivative hu hu0 hq hzt hwt,
    hflow]
  simp only [spinorSMul, Prod.snd_neg, Pi.neg_apply, neg_mul, inner_neg_left]
  ring

include hx hy hz

/-- **The velocity of a flow line** is a path of sections that decays. -/
theorem IsFlowLine.exists_velocity_mem
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    (hT : SolvableOperator (freeOperator (he := e.isFrame) hn)) : ∃ δ > 0,
      (fun t => pairSection e.isFrame (isSmoothField_slice
        (MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1) t)) ∈
          InstantonKnot.weightedPaths hT (-δ) δ := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨δ, hδ, w, hw, hd⟩ :=
    (hz.isExponentialPath hu hu0 hT hq hx.1 hy.1 hx.2 hy.2).exists_velocity
  refine ⟨δ, hδ, ?_⟩
  convert hw using 1
  funext t
  have h1 := (h.hasDerivAt_embed (isSmoothFamily_pathSection ⟨z, hz.smooth⟩)
    (hasDerivAt_pairSection hz.smooth t) 0).unique (hd 0 t)
  simp only [SolvableOperator.embed_zero] at h1
  exact Completion.coe_injective _ h1

/-- **The velocity of a flow line decays** exponentially in every order. -/
theorem IsFlowLine.exists_fieldNorm_velocity_le : ∃ δ > 0, ∀ k, ∃ A : ℝ, 0 ≤ A ∧
    ∀ t, fieldNorm e.toFun k (timeDeriv 1 z t) ≤ A * Real.exp (-δ * |t|) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨δ, hδ, hw⟩ := hz.exists_velocity_mem hu hu0 hq hx hy hT
  refine ⟨δ, hδ, fun k => (h.exists_norm_triple_le_exp hδ hw k).imp fun A hA => ⟨hA.1, fun t => ?_⟩⟩
  have h1 := (hA.2 t).2
  rwa [pairSection, FrameFields.coe_mk, LinearEquiv.symm_apply_apply] at h1

/-- **Variations along a flow line become orthogonal to the gauge orbits** exponentially fast, if
they tend to zero and solve the linearised equation up to gauge directions with compact support in
time. -/
theorem IsFlowLine.exists_abs_orbitAdjoint_le {w : ℝ → MonopoleFloer.Field Y}
    (hw : IsSmoothFamily w) (hl : TendsToField e.toFun atBot w 0)
    (hr : TendsToField e.toFun atTop w 0) {g : ℝ → Y → ℝ}
    (hg : FarTopology.InstantonClosed.IsSmoothFamily g) {R : ℝ} (hR : ∀ t, R ≤ |t| → g t = 0)
    (hwg : ∀ t, pairFlow e.isFrame u q z w t = -orbitDirection e.isFrame u (z t) (g t)) :
    ∃ δ > 0, ∃ C : ℝ, ∀ t y, |orbitAdjoint e.isFrame u (z t) (w t) y| ≤
      C * Real.exp (-δ * |t|) := by
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hzt := isSmoothField_slice hz.smooth
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hS := isSmoothFamily_orbitDirection (e := e) hn hz.smooth hg
  obtain ⟨δ, hδ, hv⟩ := hz.exists_fieldNorm_velocity_le hu hu0 hq hx hy
  obtain ⟨A, hA, hA'⟩ := hv 2
  obtain ⟨B, hB, hB'⟩ := exists_norm_le_fieldNorm e.isFrame
  obtain ⟨W, hW⟩ := exists_norm_le_of_eventually hw.2.continuous (g := fun _ => 0)
    (g' := fun _ => 0) continuous_const continuous_const (hl.2 [] 1 one_pos) (hr.2 [] 1 one_pos)
  have hk : IsSmoothFamily fun t => pairFlow e.isFrame u q z w t := by
    rw [funext hwg]
    exact ⟨hS.1.neg, hS.2.neg⟩
  obtain ⟨D, -, hD⟩ := exists_norm_le_exp_of_eq_zero (R := R)
    (f := fun t => orbitAdjoint e.isFrame u (z t) (pairFlow e.isFrame u q z w t))
    (isSmoothFamily_orbitAdjoint hn hz.smooth hk).continuous hδ.le fun t ht y => by
      rw [hwg, hR t ht, orbitDirection_zero, neg_zero, orbitAdjoint_zero hn (hzt t), Pi.zero_apply]
  have hf := hasDerivAt_orbitAdjoint_pairFlow (e := e) hu hu0 hq hw hz.smooth hz.flow
  set M := D + 2 * (B * A * W)
  have hb : ∀ t y, ‖orbitAdjoint e.isFrame u (z t) (pairFlow e.isFrame u q z w t) y +
      2 * ⟪spinorSMul (direction e.isFrame u y) Complex.I ((timeDeriv 1 z t).2 y), (w t).2 y⟫‖ ≤
        M * Real.exp (-δ * |t|) := fun t y => by
    have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW t y)
    rw [add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hD t y) ?_)
    rw [norm_mul, Real.norm_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) two_pos.le
    rw [SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I]
    have h1 := (hB' _ (isSmoothField_slice
      (MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1) t) y).2
    calc _ ≤ B * (A * Real.exp (-δ * |t|)) * W :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (hA' t) hB)) (hW t y) (norm_nonneg _)
            (by positivity)
      _ = B * A * W * Real.exp (-δ * |t|) := by ring
  refine ⟨δ, hδ, M / δ, fun t p => ?_⟩
  rcases le_total 0 t with ht | ht
  · have h1 := norm_sub_le_exp hδ (hf · p) (fun t ht => by simpa [abs_of_nonneg ht] using hb t p)
      (tendsto_orbitAdjoint (isSmoothField_slice hw) h0 hz.tendsto_atTop hr p) ht
    rwa [orbitAdjoint_zero hn hy.1.smooth, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
      ← congrArg (-δ * ·) (abs_of_nonneg ht)] at h1
  · have h1 := norm_sub_le_exp hδ (fun t => (hf (-t) p).scomp t (hasDerivAt_neg t))
      (fun t ht => by
        rw [neg_one_smul, norm_neg]
        simpa [abs_of_nonneg ht] using hb (-t) p)
      ((tendsto_orbitAdjoint (isSmoothField_slice hw) h0 hz.tendsto_atBot hl p).comp
        tendsto_neg_atTop_atBot) (neg_nonneg.2 ht)
    simpa [orbitAdjoint_zero hn hx.1.smooth, abs_of_nonpos ht] using h1

end FurtherProofs.MonopoleKnot
