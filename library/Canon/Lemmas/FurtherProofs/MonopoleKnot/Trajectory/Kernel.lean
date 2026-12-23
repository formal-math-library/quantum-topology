/-
Decaying variations along a trajectory and the kernel of the linearised equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothJet
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Variations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Velocity
import Canon.Lemmas.VonNeumann.Modular.Kernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The kernel of the linearised equations

A variation along a trajectory which solves the linearised flow equation and decays modulo gauge
becomes, after an infinitesimal gauge transformation, a solution of the linearised monopole
equations with gauge fixing on the cylinder.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_operator_eq_zero`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory MonopoleFloer
open SeibergWitten (direction contMDiff_direction)
open FarTopology.InstantonClosed (FrameFields exists_norm_le_jetNorm)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- If the images of a sequence under an operator which is onto tend to zero, a limit of its images
under another operator is the image of an element of the kernel. -/
private theorem exists_apply_eq_zero {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {A : X →L[ℝ] Y} (hA : Function.Surjective A)
    (hk : FiniteDimensional ℝ A.ker) (B : X →L[ℝ] Z) {J : ℕ → X} {w : Z}
    {b m : ℝ} (h1 : ∀ n : ℕ, ‖A (J n)‖ ≤ b / (n + 1) * m)
    (h2 : Tendsto (fun n => B (J n)) atTop (𝓝 w)) : ∃ K, A K = 0 ∧ B K = w := by
  obtain ⟨C, hC, h⟩ := A.exists_preimage_norm_le hA
  choose g hg using h
  have h3 : Tendsto (fun n => g (A (J n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hg _).2.trans (mul_le_mul_of_nonneg_left (h1 n) hC.le)) ?_
    simpa [div_eq_mul_one_div b] using
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul b).mul_const m).const_mul C
  have h4 : Tendsto (fun n => B (J n - g (A (J n)))) atTop (𝓝 w) := by
    simpa using h2.sub ((B.continuous.tendsto 0).comp h3)
  obtain ⟨K, hK, hKw⟩ := (Submodule.closed_of_finiteDimensional
    (A.ker.map B.toLinearMap)).mem_of_tendsto h4
      (.of_forall fun n => ⟨J n - g (A (J n)), by simp [(hg _).1], rfl⟩)
  exact ⟨K, hK, hKw⟩

/-- Square integrable functions are limits of their cut-offs in the direction of the time. -/
private theorem tendsto_cutoffs {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure (ℝ × Y)} (b : ContDiffBump (0 : ℝ)) (hb : b.rIn = 1)
    {v : ℝ × Y → E} (hv : MemLp v 2 μ) {w : ℕ → Lp E 2 μ}
    (hw : ∀ n : ℕ, w n =ᵐ[μ] fun p => b (p.1 / (n + 1)) • v p) :
    Tendsto w atTop (𝓝 (hv.toLp v)) := by
  have h3 (n : ℕ) {p : ℝ × Y} (h1 : w n p = b (p.1 / (n + 1)) • v p) (h2 : hv.toLp v p = v p) :
      (⇑(w n) - ⇑(hv.toLp v)) p = (b (p.1 / (n + 1)) - 1) • v p := by
    rw [sub_smul, one_smul, Pi.sub_apply, h1, h2]
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top
    hv.norm (.of_forall fun n => (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
    (.of_forall fun n => ?_) ?_
  · filter_upwards [hw n, hv.coeFn_toLp] with p h1 h2
    rw [h3 n h1 h2, norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 b.le_one)]
    exact sub_le_self _ b.nonneg
  · filter_upwards [ae_all_iff.2 hw, hv.coeFn_toLp] with p h1 h2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|p.1|⌉₊] with n h4
    have hn : (0 : ℝ) < n + 1 := n.cast_add_one_pos
    have h5 : b (p.1 / (n + 1)) = 1 := b.one_of_mem_closedBall <| by
      rw [mem_closedBall_zero_iff, norm_div, Real.norm_of_nonneg hn.le, hb]
      exact (div_le_one hn).2 ((Nat.le_ceil _).trans (by exact_mod_cast h4.trans n.le_succ))
    rw [h3 n (h1 n) h2, h5, sub_self, zero_smul]

/-- **Each decaying variation is a solution** of the extended equation which decays exponentially,
up to gauge directions. -/
private theorem exists_triple {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {x y : MonopoleFloer.Field Y} {z w : ℝ → MonopoleFloer.Field Y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y))
    (hz : IsFlowLine he u q x y z) (hw : DecaysBetween he u x y w) (h0 : pairFlow he u q z w = 0) :
    ∃ (c : ℝ → Y → ℝ) (κ : ℝ → MonopoleFloer.Field Y) (F : ℝ → Y → ℝ),
      FarTopology.InstantonClosed.IsSmoothFamily c ∧ IsSmoothFamily κ ∧
      FarTopology.InstantonClosed.IsSmoothFamily F ∧
      (∀ t, ((fun y => deriv (fun s => c s y) t, timeDeriv 1 κ t) : Extended Y) +
        pairHessian he u q (z t) (c t, κ t) = 0) ∧
      (∀ t, w t = κ t + orbitDirection he u (z t) (F t)) ∧
      ∃ r > 0, ∃ C : ℝ, ∀ t y, ‖extendedSection (c t, κ t) y‖ ≤ C * Real.exp (-r * |t|) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨r, hr, v, hv, hs, F, hF, -, hwv⟩ := hz.exists_solution hu hu0 (hn := hn) (hT := hT) hq hx
    hy hw h0
  have hvs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) :=
    (h.isSmoothFamily_iff (hasSmoothCore_freeOperator hu hu0 hn hT)).2 (contDiff_embed_of_mem hv)
  obtain ⟨h1, h2⟩ := hasDerivAt_triple h hq.isSmoothMap (isSmoothField_slice hz.smooth) hvs hs
  obtain ⟨hc, hκ⟩ := isSmoothFamily_triple hvs
  have h3 : extendedSection.symm ⇑((0 : ℝ → FrameFields e.isFrame SpinorPair) 0) = 0 :=
    map_zero extendedSection.symm
  obtain ⟨B, hB, hB'⟩ := exists_norm_le_jetNorm (V := SpinorPair) e.isFrame
    finrank_euclideanSpace_fin
  obtain ⟨A, hA⟩ := h.exists_jetNorm_le 2
  obtain ⟨C, hC, h4⟩ := exists_norm_embed_le_exp hr hv 2
  refine ⟨_, _, F, hc, hκ, hF, fun t => Prod.ext (funext fun y => ?_) ?_, hwv, r, hr, B * (|A| * C),
    fun t y => ?_⟩
  · refine (congrArg (· + _) (h1 t y).deriv).trans ?_
    exact (congrArg (· - _ + _) (congrFun (congrArg Prod.fst h3) y)).trans (by simp [pairHessian])
  · refine (congrArg (· + _) (h2 t)).trans ?_
    exact (congrArg (· - _ + _) (congrArg Prod.snd h3)).trans (by simp [pairHessian])
  · refine (congrArg (fun s : Y → SpinorPair => ‖s y‖)
      (extendedSection.apply_symm_apply ⇑(v t))).trans_le ((hB' _ (v t).contMDiff y).trans ?_)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hA _).trans (mul_le_mul (le_abs_self A) (h4 t) (norm_nonneg _)
      (abs_nonneg A))) hB

namespace SliceDatum

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  {c : ℝ → D.Slice → ℝ} {κ : ℝ → MonopoleFloer.Field D.Slice}

/-- Paths which decay exponentially are square integrable. -/
private theorem memLp_pathEquiv (hc : FarTopology.InstantonClosed.IsSmoothFamily c)
    (hκ : IsSmoothFamily κ) {r C : ℝ} (hr : 0 < r)
    (h : ∀ t y, ‖extendedSection (c t, κ t) y‖ ≤ C * Real.exp (-r * |t|)) :
    MemLp (D.pathEquiv (c, κ)) 2 D.metric.cylinder.volume := by
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)) := isSmooth_path.2 ⟨hc, hκ⟩
  have hm := hs.stronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
  have : IsFiniteMeasure D.metric.volume :=
    SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have : SecondCountableTopology D.Slice :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have h1 : Integrable (fun p : ℝ × D.Slice => C ^ 2 * Real.exp (-(2 * r) * |p.1|))
      D.metric.cylinder.volume := by
    rw [MetricFrame.volume_cylinder]
    exact ((TomitaTakesaki.integrable_exp_neg_abs (mul_pos two_pos hr)).comp_fst _).const_mul _
  refine h1.mono' (hm.norm.measurable.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  obtain ⟨A, hA⟩ := D.exists_isometry p.2
  have h2 : ‖D.pathEquiv (c, κ) p‖ ≤ C * Real.exp (-r * |p.1|) :=
    (congrArg norm (hA p.1 c κ)).trans_le ((A.norm_map _).trans_le (h p.1 p.2))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, ← Real.exp_nat_mul] at h3
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine h3.trans_eq ?_
  congr 2
  push_cast
  ring

/-- **The linearised equations on a solution with a cut-off.** -/
private theorem operator_ae_eq (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hc : FarTopology.InstantonClosed.IsSmoothFamily c) (hκ : IsSmoothFamily κ)
    (h : ∀ t, ((fun y => deriv (fun s => c s y) t, timeDeriv 1 κ t) : Extended D.Slice) +
      pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, κ t) = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 fun p => φ p.1 • D.pathEquiv (c, κ) p) :
    D.operator (D.pathEquiv (0, z)) J =ᵐ[D.metric.cylinder.volume]
      fun p => deriv φ p.1 • D.pathEquiv (c, κ) p := by
  have hv := isAsymptotic_flowLine hz hx hy
  obtain ⟨L, hL, -, -⟩ := hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx hy hv
  have h1 (ψ : ℝ → ℝ) : (fun p => ψ p.1 • D.pathEquiv (c, κ) p) =
      D.pathEquiv (fun t => ψ t • c t, fun t => ψ t • κ t) :=
    funext fun p => (toPath_smul D.isLocalFrameOn D.contMDiff_field D.field_ne_zero c κ p ψ).symm
  have hφc : FarTopology.InstantonClosed.IsSmoothFamily fun t => φ t • c t :=
    (hφ.contMDiff.comp contMDiff_fst).mul hc
  have hφκ := isSmoothFamily_smul hκ hφ
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have h3 (t : ℝ) : ((fun y => deriv (fun s => φ s • c s y) t, timeDeriv 1 (fun s => φ s • κ s) t) :
      Extended D.Slice) + pairHessian D.isLocalFrameOn D.field D.perturbation (z t)
        (φ t • c t, φ t • κ t) = (deriv φ t • c t, deriv φ t • κ t) := by
    have hφt := (hφ.differentiable (by simp) t).hasDerivAt
    have h4 (y : D.Slice) : HasDerivAt (fun s => c s y) (deriv (fun s => c s y) t) t :=
      ((hc.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
        (by simp) t).hasDerivAt
    have h5 (y : D.Slice) := hasDerivAt_timeDeriv hκ t y
    have h6 (y : D.Slice) := hasDerivAt_timeDeriv hφκ t y
    have h7 : ((fun y => deriv (fun s => φ s • c s y) t, timeDeriv 1 (fun s => φ s • κ s) t) :
        Extended D.Slice) = φ t • (fun y => deriv (fun s => c s y) t, timeDeriv 1 κ t) +
          (deriv φ t • c t, deriv φ t • κ t) :=
      Prod.ext (funext fun y => (hφt.smul (h4 y)).deriv) (Prod.ext
        (funext fun y => (h6 y).1.unique (hφt.smul (h5 y).1))
        (funext fun y => (h6 y).2.unique (hφt.smul (h5 y).2)))
    have h8 := pairHessian_smul hn D.isTame.smooth (isSmoothField_slice hz.smooth t)
      (w := (c t, κ t)) ⟨FarTopology.InstantonClosed.contMDiff_slice hc t, isSmoothField_slice hκ t⟩
        (φ t)
    refine (congrArg₂ (· + ·) h7 h8).trans ?_
    rw [add_right_comm, ← smul_add, h, smul_zero, zero_add]
  have hJ' := h1 φ ▸ hJ
  have h4 : (L (0, J)).1 =ᵐ[D.metric.cylinder.volume]
      D.pathEquiv (fun t => deriv φ t • c t, fun t => deriv φ t • κ t) := by
    filter_upwards [(hL 0 J _ hJ').1] with p h2
    refine (h2.unique (D.hasDerivAt_sliceEquation_pathEquiv _ () hz.smooth hφc hφκ p)).trans
      (congrArg (fun w => D.pathEquiv w p) ?_)
    exact Prod.ext (funext fun t => congrArg Prod.fst (h3 t))
      (funext fun t => congrArg Prod.snd (h3 t))
  exact (EventuallyEq.of_eq (congrArg (fun f : Lp PairSpace 2 D.metric.cylinder.volume => ⇑f)
    (fst_linearization_apply hx hy hv hL J).symm)).trans (h4.trans (.of_eq (h1 _).symm))

/-- The norm of the linearised equations on a solution with a cut-off. -/
private theorem norm_operator_le (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    (hc : FarTopology.InstantonClosed.IsSmoothFamily c) (hκ : IsSmoothFamily κ)
    (h : ∀ t, ((fun y => deriv (fun s => c s y) t, timeDeriv 1 κ t) : Extended D.Slice) +
      pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, κ t) = 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 fun p => φ p.1 • D.pathEquiv (c, κ) p) {B : ℝ}
    (hB : ∀ t, ‖deriv φ t‖ ≤ B) {w : Lp PairSpace 2 D.metric.cylinder.volume}
    (hw : w =ᵐ[D.metric.cylinder.volume] D.pathEquiv (c, κ)) :
    ‖D.operator (D.pathEquiv (0, z)) J‖ ≤ B * ‖w‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [operator_ae_eq hx hy hz hc hκ h hφ hJ, hw] with p h3 h4
  rw [h3, h4, norm_smul]
  exact mul_le_mul_of_nonneg_right (hB p.1) (norm_nonneg _)

/-- **Square integrable fields are limits of their cut-offs** in the direction of the time. -/
private theorem exists_cutoffs {v : ℝ × D.Slice → PairSpace} (hs : D.spinc.pairs.IsSmooth v)
    (hm : MemLp v 2 D.metric.cylinder.volume) :
    ∃ (φ : ℕ → ℝ → ℝ) (J : ℕ → D.spinc.pairs.jets), (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      (∀ n, D.spinc.pairs.IsJet (J n).1 fun p => φ n p.1 • v p) ∧
      (∃ B : ℝ, ∀ n t, ‖deriv (φ n) t‖ ≤ B / (n + 1)) ∧
      Tendsto (fun n => D.spinc.pairs.jetValue (J n)) atTop (𝓝 (hm.toLp v)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ (n : ℕ) (t : ℝ) : ℝ := b (t / (n + 1))
  have hn (n : ℕ) : (0 : ℝ) < n + 1 := n.cast_add_one_pos
  have hφ (n : ℕ) : ContDiff ℝ ∞ (φ n) := b.contDiff.comp (contDiff_id.div_const _)
  have h0 (n : ℕ) (p : ℝ × D.Slice) (hp : p ∉ Icc (-(2 * (n + 1) : ℝ)) (2 * (n + 1)) ×ˢ univ) :
      φ n p.1 • v p = 0 := by
    have h1 : 2 ≤ dist (p.1 / (n + 1)) 0 := by
      rw [dist_zero_right, norm_div, Real.norm_of_nonneg (hn n).le, le_div_iff₀ (hn n)]
      exact le_of_not_ge fun h => hp ⟨abs_le.1 h, mem_univ _⟩
    exact (congrArg (· • v p) (b.zero_of_le_dist h1)).trans (zero_smul ℝ _)
  have hsm (n : ℕ) : D.spinc.pairs.IsSmooth fun p => φ n p.1 • v p :=
    hs.smul ((hφ n).contMDiff.comp contMDiff_fst)
  choose J hJ using fun n => (hsm n).exists_isJet
    (HasCompactSupport.intro (isCompact_Icc.prod isCompact_univ) (h0 n))
  obtain ⟨B, hB⟩ := (b.contDiff.continuous_deriv (n := 1) le_rfl).bounded_above_of_compact_support
    b.hasCompactSupport.deriv
  refine ⟨φ, J, hφ, hJ, ⟨B, fun n t => ?_⟩, ?_⟩
  · have h1 : HasDerivAt (φ n) (deriv b (t / (n + 1)) * (1 / (n + 1))) t :=
      HasDerivAt.comp (h₂ := b) t ((b.contDiff.differentiable (n := 1) one_ne_zero) _).hasDerivAt
        ((hasDerivAt_id t).div_const _)
    rw [h1.deriv, mul_one_div, norm_div, Real.norm_of_nonneg (hn n).le]
    exact div_le_div_of_nonneg_right (hB _) (hn n).le
  · exact tendsto_cutoffs b rfl hm fun n => (hJ n).fst_ae_eq

/-- A limit of the values of jets whose images under an operator tend to zero is the value of an
element of the kernel. -/
private theorem exists_jetValue_eq
    {A : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hA : Function.Surjective A) (hk : FiniteDimensional ℝ A.ker) {J : ℕ → D.spinc.pairs.jets}
    {b m : ℝ} {w : Lp PairSpace 2 D.metric.cylinder.volume}
    (h1 : ∀ n : ℕ, ‖A (J n)‖ ≤ b / (n + 1) * m)
    (h2 : Tendsto (fun n => D.spinc.pairs.jetValue (J n)) atTop (𝓝 w)) :
    ∃ K, A K = 0 ∧ D.spinc.pairs.jetValue K = w :=
  exists_apply_eq_zero hA hk D.spinc.pairs.jetValue h1 h2

/-- **Decaying variations are in the kernel** of the linearised equations with gauge fixing, up to
infinitesimal gauge transformations. -/
theorem exists_operator_eq_zero (hD : D.HasRegularLines) (hx : D.IsGenerator x)
    (hy : D.IsGenerator y) (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
    {w : ℝ → MonopoleFloer.Field D.Slice} (hw : DecaysBetween D.isLocalFrameOn D.field x y w)
    (h0 : pairFlow D.isLocalFrameOn D.field D.perturbation z w = 0) :
    ∃ (J : D.spinc.pairs.jets) (c : ℝ → D.Slice → ℝ) (κ : ℝ → MonopoleFloer.Field D.Slice)
      (F : ℝ → D.Slice → ℝ), FarTopology.InstantonClosed.IsSmoothFamily F ∧
        D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ)) ∧ D.operator (D.pathEquiv (0, z)) J = 0 ∧
          ∀ t, w t = κ t + orbitDirection D.isLocalFrameOn D.field (z t) (F t) := by
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  obtain ⟨c, κ, F, hc, hκ, hF, h1, hwκ, r, hr, C, hC⟩ := exists_triple D.contMDiff_field
    D.field_ne_zero D.isTame hx' hy' hz hw h0
  have hm : MemLp (D.pathEquiv (c, κ)) 2 D.metric.cylinder.volume := memLp_pathEquiv hc hκ hr hC
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)) := isSmooth_path.2 ⟨hc, hκ⟩
  obtain ⟨φ, J, hφ, hJ, ⟨B, hB⟩, h2⟩ := exists_cutoffs hs hm
  have hF' := (isFredholm_operator hx' hy' (isAsymptotic_flowLine hz hx' hy')).1
  have h3 (n : ℕ) : ‖D.operator (D.pathEquiv (0, z)) (J n)‖ ≤ B / (n + 1) * ‖hm.toLp _‖ :=
    norm_operator_le hx' hy' hz hc hκ h1 (hφ n) (hJ n) (hB n) hm.coeFn_toLp
  have h4 := surjective_operator hz hx hy hD
  have h5 := hF'.finite_ker
  have h6 : ∃ K, D.operator (D.pathEquiv (0, z)) K = 0 ∧ D.spinc.pairs.jetValue K = hm.toLp _ :=
    exists_jetValue_eq (A := D.operator (D.pathEquiv (0, z))) (J := J) (b := B) (m := ‖hm.toLp _‖)
      (w := hm.toLp _) h4 h5 h3 h2
  exact h6.elim fun K hK => ⟨K, c, κ, F, hF, hs.isJet ((EventuallyEq.of_eq (congrArg
    (fun f : Lp PairSpace 2 D.metric.cylinder.volume => ⇑f) hK.2)).trans hm.coeFn_toLp), hK.1, hwκ⟩

end SliceDatum

end FurtherProofs.MonopoleKnot
