/-
The linearised equations on the cylinder along a trajectory of regular data.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.FlowLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.RegularLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.CylinderPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineCokernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LinearPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Dimension

/-!
# Trajectories on the cylinder

The trajectories of regular data are solutions of the monopole equations on the cylinder.  The
linearised equations at a trajectory are onto, and the velocity of the trajectory solves them.  If
the trajectory has index one, all solutions are multiples of the velocity.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.surjective_operator`.
* `FurtherProofs.MonopoleKnot.SliceDatum.operator_timeDeriv`.
* `FurtherProofs.MonopoleKnot.SliceDatum.operator_eq_zero_iff`.
* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_linearization`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

/-- The norms of the velocity of a path. -/
private theorem pathNormNat_timeDeriv_le (D : SliceDatum) {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (k : ℕ)
    {φ : ℝ → ℝ} {a : ℝ} (hφ : ∀ s, φ s = s + a) :
    pathNormNat D.frame k (fun s => timeDeriv 1 z (φ s) - 0) ≤
      pathNormNat D.frame (k + 1) fun s => z (φ s) - x := by
  obtain rfl := funext hφ
  have h1 := isSmoothFamily_shift hz a
  have h2 : IsSmoothFamily fun s => z (s + a) - x :=
    ⟨h1.1.sub (hx.1.comp contMDiff_snd), h1.2.sub (hx.2.comp contMDiff_snd)⟩
  refine (congrArg (pathNormNat D.frame k) (funext fun s => ?_)).trans_le
    (pathNormNat_succ_le D.isLocalFrameOn h2 k).2.1
  rw [sub_zero, ← timeDeriv_shift, timeDeriv_one, timeDeriv_one]
  exact Prod.ext (funext fun y => (deriv_sub_const _).symm)
    (funext fun y => (deriv_sub_const _).symm)

/-- An operator of index one which is onto has a line as its kernel. -/
private theorem apply_eq_zero_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : X →L[ℝ] Y} (hA : Function.Surjective A)
    (h1 : A.toLinearMap.index = 1) {J K : X} (hJ : A J = 0) (hJ0 : J ≠ 0) :
    A K = 0 ↔ ∃ c : ℝ, c • J = K := by
  rw [LinearMap.index_of_surjective hA, Nat.cast_eq_one] at h1
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨J, hJ⟩ : A.ker)
      (fun h => hJ0 (congrArg Subtype.val h))).1 h1 ⟨K, h⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul, hJ, smul_zero]

/-- A condition which does not vanish on the kernel makes an operator invertible. -/
private theorem isInvertible_of_snd_ne_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {A : X →L[ℝ] Y}
    (hA : Function.Surjective A) {J : X} (hJ : ∀ K, A K = 0 → ∃ c : ℝ, c • J = K) (hJ0 : A J = 0)
    {L : Unit × X →L[ℝ] Y × ℝ} (hL : ∀ K, (L (0, K)).1 = A K) (h0 : (L (0, J)).2 ≠ 0) :
    L.IsInvertible := by
  refine ⟨.ofBijective L ((Submodule.eq_bot_iff _).2 fun p hp => ?_) (LinearMap.range_eq_top.2
    fun q => ?_), rfl⟩
  · obtain ⟨c, hc⟩ := hJ p.2 ((hL p.2).symm.trans (congrArg Prod.fst hp))
    have h1 : L (c • (0, J)) = 0 := by
      rw [Prod.smul_mk, hc, smul_zero]
      exact hp
    rw [map_smul] at h1
    have h2 : c = 0 := (mul_eq_zero.1 (congrArg Prod.snd h1)).resolve_right h0
    exact Prod.ext rfl (by rw [← hc, h2, zero_smul]; rfl)
  · obtain ⟨K, hK⟩ := hA q.1
    set c := (q.2 - (L (0, K)).2) / (L (0, J)).2
    have h1 : (L (0, J)).1 = 0 := (hL J).trans hJ0
    refine ⟨(0, K) + c • (0, J), (map_add L _ _).trans
      ((congrArg (_ + ·) (map_smul L _ _)).trans (Prod.ext ?_ ?_))⟩
    · rw [Prod.fst_add, Prod.smul_fst, h1, smul_zero, add_zero, hL, hK]
    · exact (congrArg (_ + ·) (div_mul_cancel₀ _ h0)).trans (add_sub_cancel _ _)

/-- The velocity of a moving path does not vanish. -/
theorem ne_zero_of_isJet_timeDeriv {D : SliceDatum} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsSmoothFamily z) (hm : ∃ t, z t ≠ z 0) {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, timeDeriv 1 z))) : J ≠ 0 := by
  rintro rfl
  obtain ⟨t, ht⟩ := hm
  have h1 : D.spinc.pairs.IsSmooth (D.pathEquiv (0, timeDeriv 1 z)) :=
    isSmooth_path.2 ⟨contMDiff_const, MonopoleFloer.isSmoothFamily_timeDeriv hz 1⟩
  have h2 : (fun p => ‖D.pathEquiv (0, timeDeriv 1 z) p‖) =ᵐ[D.metric.cylinder.volume] 0 := by
    filter_upwards [hJ.fst_ae_eq, Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with p h2 h3
    rw [← h2]
    exact (congrArg norm h3).trans norm_zero
  have h3 := (Continuous.ae_eq_iff_eq D.metric.cylinder.volume h1.continuous_norm
    continuous_zero).1 h2
  have h4 : D.pathEquiv (0, timeDeriv 1 z) = D.pathEquiv (0, 0) :=
    (funext fun p => norm_eq_zero.1 (congrFun h3 p)).trans D.pathEquiv_zero.symm
  have h5 : timeDeriv 1 z = 0 := congrArg Prod.snd (D.pathEquiv.injective h4)
  have h6 (y : D.Slice) (s : ℝ) := h5 ▸ hasDerivAt_timeDeriv hz s y
  exact ht (Prod.ext (funext fun y => is_const_of_deriv_eq_zero
    (fun s => (h6 y s).1.differentiableAt) (fun s => (h6 y s).1.deriv) t 0)
    (funext fun y => is_const_of_deriv_eq_zero
      (fun s => (h6 y s).2.differentiableAt) (fun s => (h6 y s).2.deriv) t 0))

variable {D : SliceDatum} {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Λ → (ℝ × D.Slice → PairSpace) → Φ} {l : Λ}
  {L : Λ × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × Φ}

/-- **The linearised equations along a path of sections** with compact support. -/
private theorem exists_fst_linearization_eq (hz : IsSmoothFamily z)
    (hL : ((D.family Λ).problem C).IsLinearization (l, D.pathEquiv (0, z)) L)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
    {V W : ℝ → FrameFields D.isLocalFrameOn SpinorPair}
    (hV : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(V t))
    (hVW : ∀ t y, HasDerivAt (fun s => V s y) (W t y) t) (hVc : ∃ R, ∀ t, R ≤ |t| → V t = 0) :
    ∃ K, (L (0, K)).1 =ᵐ[D.metric.cylinder.volume] D.pathEquiv
      (fun t => (extendedSection.symm ⇑(W t + sliceOperator hn D.isTame.smooth
        (isSmoothField_slice hz t) (V t))).1, fun t => (extendedSection.symm ⇑(W t +
          sliceOperator hn D.isTame.smooth (isSmoothField_slice hz t) (V t))).2) := by
  obtain ⟨S, hS⟩ := hVc
  let c : ℝ → D.Slice → ℝ := fun t => (extendedSection.symm (V t)).1
  let κ : ℝ → MonopoleFloer.Field D.Slice := fun t => (extendedSection.symm (V t)).2
  have hcκ := isSmoothFamily_triple hV
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)) := isSmooth_path.2 hcκ
  have h0 (q : ℝ × D.Slice) (hq : q ∉ Icc (-S) S ×ˢ univ) : D.pathEquiv (c, κ) q = 0 := by
    obtain ⟨A, hA⟩ := D.exists_isometry q.2
    have h2 : V q.1 = 0 := hS _ (not_lt.1 fun h => hq ⟨abs_le.1 h.le, mem_univ _⟩)
    have h3 : extendedSection (c q.1, κ q.1) = 0 :=
      (extendedSection.apply_symm_apply _).trans (congrArg DFunLike.coe h2)
    exact (hA q.1 c κ).trans ((congrArg A (congrFun h3 q.2)).trans (map_zero _))
  obtain ⟨K, hK⟩ := hs.exists_isJet (HasCompactSupport.intro (isCompact_Icc.prod isCompact_univ) h0)
  refine ⟨K, ?_⟩
  filter_upwards [(hL 0 K _ hK).1] with q h1
  refine (h1.unique (D.hasDerivAt_sliceEquation_pathEquiv C l hz hcκ.1 hcκ.2 q)).trans
    (congrArg (fun w => D.pathEquiv w q) ?_)
  have h2 (t : ℝ) : ((fun y => deriv (fun s => c s y) t, timeDeriv 1 κ t) : Extended D.Slice) +
      pairHessian D.isLocalFrameOn D.field D.perturbation (z t) (c t, κ t) =
      extendedSection.symm ⇑(W t + sliceOperator hn D.isTame.smooth (isSmoothField_slice hz t)
        (V t)) := by
    have h2 (y : D.Slice) := hasDerivAt_components (hVW t y)
    have h3 (y : D.Slice) := hasDerivAt_timeDeriv hcκ.2 t y
    have h4 : ((fun y => deriv (fun s => c s y) t, timeDeriv 1 κ t) : Extended D.Slice) =
        extendedSection.symm ⇑(W t) := Prod.ext (funext fun y => (h2 y).1.deriv) (Prod.ext
      (funext fun y => (h3 y).1.unique (h2 y).2.1) (funext fun y => (h3 y).2.unique (h2 y).2.2))
    exact (congrArg (· + _) h4).trans ((map_add extendedSection.symm _ _).trans
      (congrArg (_ + ·) (extendedSection.symm_apply_apply _))).symm
  exact Prod.ext (funext fun t => congrArg Prod.fst (h2 t))
    (funext fun t => congrArg Prod.snd (h2 t))

include hz

/-- The velocity of a trajectory solves the linearised equations. -/
private theorem fst_linearization_timeDeriv
    (hL : ((D.family Λ).problem C).IsLinearization (l, D.pathEquiv (0, z)) L)
    {J : D.spinc.pairs.jets} (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, timeDeriv 1 z))) :
    (L (0, J)).1 = 0 := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have hg := isSmoothMap_gradient hn D.isTame.smooth
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1
  have h1 (t : ℝ) : orbitAdjoint D.isLocalFrameOn D.field (z t) (timeDeriv 1 z t) = 0 := by
    have hs := isSmoothField_slice hz.smooth t
    have h1 := congrArg Prod.fst (pairHessian_smul hn D.isTame.smooth hs
      (w := (0, gradient D.isLocalFrameOn D.field D.perturbation (z t)))
        ⟨contMDiff_const, isSmoothField_apply hg hs⟩ (-1))
    rw [hz.flow t, ← neg_one_smul ℝ]
    refine h1.trans ((congrArg (fun f : D.Slice → ℝ => (-1 : ℝ) • f) ?_).trans (smul_zero _))
    exact orbitAdjoint_gradient D.contMDiff_field D.field_ne_zero D.isTame hs
  have h2 (t : ℝ) : timeDeriv 1 (timeDeriv 1 z) t = -fieldDerivative
      (gradient D.isLocalFrameOn D.field D.perturbation) ![timeDeriv 1 z t] (z t) := by
    have h2 := hg.hasDerivAt_comp hz.smooth t
    rw [timeDeriv_one]
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · exact (congrArg (fun f => deriv (fun s => (f s).1 y) t) (funext hz.flow)).trans
        (h2 y).1.neg.deriv
    · exact (congrArg (fun f => deriv (fun s => (f s).2 y) t) (funext hz.flow)).trans
        (h2 y).2.neg.deriv
  refine Lp.ext ?_
  filter_upwards [(hL 0 J _ hJ).1, Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with p h3 h4
  rw [h4]
  refine h3.unique ((D.hasDerivAt_sliceEquation_pathEquiv C l hz.smooth (c := 0) contMDiff_const hv
    p).congr_deriv ((congrArg (fun w => D.pathEquiv w p) (Prod.ext (funext fun t => ?_)
      (funext fun t => ?_))).trans (congrFun D.pathEquiv_zero p)))
  · refine funext fun y => ?_
    exact (congrArg₂ (· + ·) (deriv_const t 0) (congrFun (h1 t) y)).trans (add_zero 0)
  · refine (congrArg (timeDeriv 1 (timeDeriv 1 z) t + ·) ((congrArg (_ + ·)
      orbitDirection_zero).trans (add_zero _))).trans ?_
    rw [h2, neg_add_cancel]
    rfl

section Limits

variable (hx : D.IsNondegenerate x) (hy : D.IsNondegenerate y)

include hx hy

/-- **Trajectories are fields with limits** on the cylinder. -/
theorem isAsymptotic_flowLine :
    SpincBundle.IsAsymptotic D.cylinder.toEnd (D.pathEquiv (0, z)) fun
      | .inl _ => x
      | .inr _ => y := by
  obtain ⟨δ, hδ, h⟩ := hz.exists_pathNormNat_sub_le D.contMDiff_field D.field_ne_zero D.isTame
    hx.isMorseAt hy.isMorseAt
  have h1 := D.isAsymptotic_pathEquiv (c := 0) (fun t _ => rfl) hz.smooth hx.1.smooth hδ
    fun k => (h k).imp fun K hK t ht => hK t (zero_le_one.trans ht.le)
  refine ⟨isSmooth_path.2 ⟨contMDiff_const, hz.smooth⟩, ?_⟩
  rintro (k | k)
  · exact ⟨0, δ, hδ, h1.1⟩
  · exact ⟨0, δ, hδ, h1.2⟩

/-- **The velocity of a trajectory** is of class `L²_1`. -/
theorem exists_isJet_timeDeriv :
    ∃ J : D.spinc.pairs.jets, D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, timeDeriv 1 z)) := by
  obtain ⟨δ, hδ, h⟩ := hz.exists_pathNormNat_sub_le D.contMDiff_field D.field_ne_zero D.isTame
    hx.isMorseAt hy.isMorseAt
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.smooth 1
  have h1 := D.isAsymptotic_pathEquiv (c := 0) (x := 0) (y := 0) (fun t _ => rfl) hv
    ⟨contMDiff_const, contMDiff_const⟩ hδ fun k => (h (k + 1)).imp fun K hK t ht => by
      have h2 := hK t (zero_le_one.trans ht.le)
      exact ⟨(pathNormNat_timeDeriv_le D hz.smooth hy.1.smooth k fun s => add_comm t s).trans h2.1,
        (pathNormNat_timeDeriv_le D hz.smooth hx.1.smooth k (a := -t - 1) fun s => by ring).trans
          h2.2⟩
  have h2 : ∀ k : Unit ⊕ Unit, ∃ r, ∃ δ > 0,
      (D.cylinder.toEnd k).IsAsymptotic (D.pathEquiv (0, timeDeriv 1 z)) 0 r δ :=
    Sum.rec (fun _ => ⟨0, δ, hδ, h1.1⟩) fun _ => ⟨0, δ, hδ, h1.2⟩
  obtain ⟨J, hJ⟩ := SpincBundle.exists_isSecondJet_of_isAsymptotic D.cylinder.isEndSystem
    (isSmooth_path.2 ⟨contMDiff_const, hv⟩) h2
  exact ⟨D.spinc.pairs.toJet J, hJ.fst⟩

/-- **The velocity of a trajectory** solves the linearised equations with gauge fixing. -/
theorem operator_timeDeriv {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, timeDeriv 1 z))) :
    D.operator (D.pathEquiv (0, z)) J = 0 := by
  have hv := isAsymptotic_flowLine hz hx hy
  obtain ⟨L, hL, -, -⟩ := hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx hy hv
  exact (fst_linearization_apply hx hy hv hL J).symm.trans (fst_linearization_timeDeriv hz hL hJ)

/-- **The kernel of the linearised equations** at a moving trajectory of index one is spanned by the
velocity if the equations are onto. -/
theorem operator_eq_zero_iff_of_surjective
    (hs : Function.Surjective (D.operator (D.pathEquiv (0, z)))) (h1 : D.flow x y = 1)
    (hm : ∃ t, z t ≠ z 0) {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, timeDeriv 1 z))) {K : D.spinc.pairs.jets} :
    D.operator (D.pathEquiv (0, z)) K = 0 ↔ ∃ c : ℝ, c • J = K :=
  apply_eq_zero_iff hs ((isFredholm_operator hx hy (isAsymptotic_flowLine hz hx hy)).2.trans h1)
    (operator_timeDeriv hz hx hy hJ) (ne_zero_of_isJet_timeDeriv hz.smooth hm hJ)

end Limits

variable (hx : D.IsGenerator x) (hy : D.IsGenerator y)

include hx hy

/-- The cokernel of the linearised equations vanishes. -/
private theorem eq_zero_of_inner_linearization (hD : D.HasRegularLines)
    (hL : ((D.family Λ).problem C).IsLinearization (l, D.pathEquiv (0, z)) L)
    {f : Lp PairSpace 2 D.metric.cylinder.volume} (hf : ∀ J, ⟪f, (L (0, J)).1⟫ = 0) : f = 0 := by
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun _ : ℝ × D.Slice => (1 : ℂ) :=
    contMDiff_const
  obtain ⟨U, hU, hUm⟩ := exists_isometry_gauge hg fun _ => norm_one
  have h1 (p : PairSpace) : turnPair 1 p = p := by
    rw [turnPair_apply, phase_one]
    rfl
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have hμ : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
    MetricFrame.volume_cylinder D.metric
  obtain ⟨φ, hφ, hfφ⟩ : ∃ φ : ℝ × D.Slice → SpinorPair, MemLp φ 2 D.metric.cylinder.volume ∧
      f =ᵐ[D.metric.cylinder.volume] fun q => U q (φ q) :=
    ⟨_, memLp_symm_apply (fun s => (hUm s).aestronglyMeasurable) (Lp.memLp f),
      .of_eq (funext fun q => ((U q).apply_symm_apply _).symm)⟩
  rw [hμ] at hφ
  obtain ⟨k, hk, hφk⟩ := hz.exists_isObstruction_of_weak D.contMDiff_field D.field_ne_zero
    (hn := hn) D.isTame (hD.isNondegenerate hx.1) (hD.isNondegenerate hy.1) hφ
    fun V W hV hVW hVc => by
      obtain ⟨K, hK⟩ := exists_fst_linearization_eq hz.smooth hL (hn := hn) hV hVW hVc
      rw [← hμ]
      refine (inner_eq_integral_symm hfφ (hK.trans (.of_eq (funext fun q => ?_)))).1.symm.trans
        (hf K)
      refine (h1 (D.pathEquiv _ q)).symm.trans ((hU _ _ q).trans (congrArg (U q) ?_))
      exact congrFun (extendedSection.apply_symm_apply _) q.2
  rw [← hμ] at hφk
  have h0 := hD.eq_zero_of_isObstruction hx hy hz hk
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [hfφ, hφk] with q h2 h3
  rw [h2, h3, h0]
  exact (congrArg (U q) (congrFun (map_zero extendedSection) q.2)).trans (map_zero _)

/-- **The linearised equations at a trajectory** of regular data are onto. -/
theorem surjective_operator (hD : D.HasRegularLines) :
    Function.Surjective (D.operator (D.pathEquiv (0, z))) := by
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  have hv := isAsymptotic_flowLine hz hx' hy'
  obtain ⟨hF, -⟩ := isFredholm_operator hx' hy' hv
  obtain ⟨L, hL, -, -⟩ := hasDimension_family (l := ()) (C := fun _ _ => ())
    (D.spinc.theory.isCondition_of_contDiff contDiff_const) hx' hy' hv
  have := hF.isClosed_range.completeSpace_coe
  refine LinearMap.range_eq_top.1 ((Submodule.orthogonal_eq_bot_iff).1
    ((Submodule.eq_bot_iff _).2 fun f hf => ?_))
  refine eq_zero_of_inner_linearization hz hx hy hD hL fun J => ?_
  rw [fst_linearization_apply hx' hy' hv hL, real_inner_comm]
  exact hf _ ⟨J, rfl⟩

/-- **The kernel of the linearised equations** at a moving trajectory of index one of regular data
is spanned by the velocity. -/
theorem operator_eq_zero_iff (hD : D.HasRegularLines) (h1 : D.flow x y = 1) (hm : ∃ t, z t ≠ z 0)
    {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, timeDeriv 1 z))) {K : D.spinc.pairs.jets} :
    D.operator (D.pathEquiv (0, z)) K = 0 ↔ ∃ c : ℝ, c • J = K :=
  operator_eq_zero_iff_of_surjective hz (hD.isNondegenerate hx.1) (hD.isNondegenerate hy.1)
    (surjective_operator hz hx hy hD) h1 hm hJ

/-- **Trajectories of index one with a condition** are regular if the condition changes along the
trajectory. -/
theorem isInvertible_linearization (hD : D.HasRegularLines) (h1 : D.flow x y = 1)
    (hm : ∃ t, z t ≠ z 0) {J : D.spinc.pairs.jets}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (0, timeDeriv 1 z)))
    {f : (ℝ × D.Slice → PairSpace) → ℝ} {L}
    (hL : ((D.family Unit).problem fun _ => f).IsLinearization ((), D.pathEquiv (0, z)) L)
    (h0 : (L ((), J)).2 ≠ 0) : L.IsInvertible := by
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  exact isInvertible_of_snd_ne_zero (surjective_operator hz hx hy hD)
    (fun K hK => (operator_eq_zero_iff hz hx hy hD h1 hm hJ).1 hK)
    (operator_timeDeriv hz hx' hy' hJ)
    (fst_linearization_apply hx' hy' (isAsymptotic_flowLine hz hx' hy') hL) h0

end SliceDatum

end FurtherProofs.MonopoleKnot
