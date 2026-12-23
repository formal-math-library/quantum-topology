/-
The cokernel of the linearised monopole equations along a trajectory consists of obstructions.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Products
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SlicePairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialLinear
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.LineObstruction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.PairAction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Weak

/-!
# The cokernel of the linearised equations

A square integrable section over the cylinder which is orthogonal to the linearised equations with
gauge fixing along a trajectory is, in temporal gauge, a decaying solution of the adjoint of the
linearised flow equation which is orthogonal to the gauge orbits.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_jetValue_fderiv_eq`: the linearised equations with
  gauge fixing, in temporal gauge.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isObstruction`: the cokernel.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer WithLp
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Fields of isometries carry square integrable functions to square integrable functions. -/
theorem memLp_symm_apply {α V W : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {U : α → V ≃ₗᵢ[ℝ] W} (hU : ∀ s, AEStronglyMeasurable (fun x => U x s) μ)
    {f : α → W} (hf : MemLp f 2 μ) : MemLp (fun x => (U x).symm (f x)) 2 μ := by
  refine hf.congr_norm ?_ (ae_of_all _ fun x => ((U x).symm.norm_map _).symm)
  have h : (fun x => (U x).symm (f x)) = fun x =>
      ∑ i, ⟪U x (stdOrthonormalBasis ℝ V i), f x⟫ • stdOrthonormalBasis ℝ V i := funext fun x => by
    have h1 := (stdOrthonormalBasis ℝ V).sum_repr' ((U x).symm (f x))
    have h2 (i) : ⟪stdOrthonormalBasis ℝ V i, (U x).symm (f x)⟫ =
        ⟪U x (stdOrthonormalBasis ℝ V i), f x⟫ := by
      rw [← (U x).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    simp only [h2] at h1
    exact h1.symm
  rw [h]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => ((hU _).inner hf.1).smul_const _

/-- The product of square integrable functions after a field of isometries. -/
theorem inner_eq_integral_symm {α V W : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {U : α → V ≃ₗᵢ[ℝ] W} {f g : Lp W 2 μ} {s t : α → V} (hf : f =ᵐ[μ] fun x => U x (s x))
    (hg : g =ᵐ[μ] fun x => U x (t x)) :
    ⟪f, g⟫ = ∫ x, ⟪s x, t x⟫ ∂μ ∧ Integrable (fun x => ⟪s x, t x⟫) μ := by
  have h : (fun x => ⟪f x, g x⟫) =ᵐ[μ] fun x => ⟪s x, t x⟫ := by
    filter_upwards [hf, hg] with x h1 h2
    rw [h1, h2, (U x).inner_map_map]
  exact ⟨(L2.inner_def f g).trans (integral_congr_ae h), (L2.integrable_inner (𝕜 := ℝ) f g).congr h⟩

/-- The values of a linear map to the square integrable functions at a sum. -/
theorem coeFn_map_add {α X V : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] (L : X →L[ℝ] Lp V 2 μ) (a b : X) :
    L (a + b) =ᵐ[μ] L a + L b := by
  rw [map_add]
  exact Lp.coeFn_add _ _

namespace SliceDatum

/-- The values of pairs on the cylinder and of triples on the slice. -/
theorem exists_isometry (D : SliceDatum) (y : D.Slice) : ∃ A : SpinorPair ≃ₗᵢ[ℝ] PairSpace,
    ∀ t c z, D.pathEquiv (c, z) (t, y) = A (extendedSection (c t, z t) y) := by
  let s (v : SpinorPair) : Extended D.Slice := extendedSection.symm fun _ => v
  have h1 (v : SpinorPair) : ‖slicePair.symm (D.toSection (s v) y)‖ = ‖v‖ := by
    rw [slicePair.symm.norm_map, norm_toSection, LinearEquiv.apply_symm_apply]
  let L : SpinorPair →ₗᵢ[ℝ] PairSpace :=
    { toFun := fun v => slicePair.symm (D.toSection (s v) y)
      map_add' := fun v w => by
        have h : s (v + w) = s v + s w := map_add extendedSection.symm (fun _ => v) fun _ => w
        rw [h, toSection_add, Pi.add_apply, map_add]
      map_smul' := fun c v => by
        have h : s (c • v) = c • s v := map_smul extendedSection.symm c fun _ => v
        rw [h, toSection_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
      norm_map' := h1 }
  have h2 (t : ℝ) (c z) : D.pathEquiv (c, z) (t, y) = L (extendedSection (c t, z t) y) := by
    refine slicePair.injective ((D.slicePair_pathEquiv c z (t, y)).trans
      (Eq.trans (sub_eq_zero.1 (norm_eq_zero.1 ?_)) (slicePair.apply_symm_apply _).symm))
    set w : Extended D.Slice := (c t, z t)
    have h := D.norm_toSection (w + (-1 : ℝ) • s (extendedSection w y)) y
    rw [toSection_add, toSection_smul, map_add, map_smul, LinearEquiv.apply_symm_apply] at h
    simpa [← sub_eq_add_neg] using h
  refine ⟨.ofSurjective L fun v => ?_, h2⟩
  obtain ⟨⟨c, z⟩, h⟩ := D.pathEquiv.surjective fun _ => v
  exact ⟨_, (h2 0 c z).symm.trans (congrFun h _)⟩

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {c : ℝ → D.Slice → ℝ} {b z κ : ℝ → MonopoleFloer.Field D.Slice}
  {x y : MonopoleFloer.Field D.Slice} {g : ℝ × D.Slice → ℂ} {v : ℝ × D.Slice → PairSpace}
  {J K : D.spinc.pairs.secondJets} {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}
  {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}

/-- The perturbation of a gauge transform. -/
theorem pathEquiv_gauge (hp : IsTame D.isLocalFrameOn D.field p)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    {w : ℝ × D.Slice → PairSpace} (hw : D.spinc.pairs.IsSmooth w) (x : ℝ × D.Slice) :
    D.pathEquiv (0, fun t => p ((D.pathEquiv.symm (gauge D.metric.cylinder g w)).2 t)) x =
      turnPair (g x) (D.pathEquiv (0, fun t => p ((D.pathEquiv.symm w).2 t)) x) := by
  have h2 := equation_gauge hp hg h1 hw x
  rw [equation, equation, map_add] at h2
  have h3 : D.spinc.equation (gauge D.metric.cylinder g w) x =
      turnPair (g x) (D.spinc.equation w x) := SpincBundle.equation_gauge hg h1 (hw.isDiffAt x)
  rw [h3] at h2
  exact add_left_cancel h2

/-- **The gauge fixing at a gauge transform** of a path. -/
theorem fixing_gauge_turnPair (h1 : ∀ x, ‖g x‖ = 1)
    (hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ))) (x : ℝ × D.Slice) :
    SpincBundle.fixing D.metric.cylinder (gauge D.metric.cylinder g (D.pathEquiv (0, z)))
      (fun x => turnPair (g x) (D.pathEquiv (c, κ) x)) x = turnPair (g x) (D.pathEquiv
        (fun t y => deriv (fun t => c t y) t +
          orbitAdjoint D.isLocalFrameOn D.field (z t) (κ t) y, 0) x) := by
  obtain ⟨h2, h3⟩ := isSmooth_path.1 hs
  have h4 := congrFun (fixing_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (c' := 0)
    (z := z) (h2.prodMk_space (h3.1.prodMk_space h3.2))) x
  refine Eq.trans (ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (map_zero _).symm))
    (congrArg (turnPair (g x)) h4)
  refine Fin.cases ?_ (fun i => rfl) i
  refine congrArg (_ + ·) ?_
  refine (congrArg (⟪·, _⟫) (phase_comm Complex.I (g x) _)).trans (inner_phase_phase (h1 x) _ _)

/-- **The linearised equations with gauge fixing** at a gauge transform of a path. -/
theorem IsEquationMap.ae_jetValue_fderiv_add (hF' : D.IsEquationMap b p F) (hF : ContDiff ℝ ∞ F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B)
    (hp : IsTame D.isLocalFrameOn D.field p) (hz : IsSmoothFamily z)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (hu : gauge D.metric.cylinder g (D.pathEquiv (0, z)) = D.pathEquiv (0, b) + v)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)))
    (hK : D.spinc.pairs.IsSecondJet K.1 fun x => turnPair (g x) (D.pathEquiv (c, κ) x)) :
    D.spinc.targets.jetValue ((fderiv ℝ F J + B) K) =ᵐ[D.metric.cylinder.volume] fun x =>
      turnPair (g x) (D.pathEquiv
        (fun t y => deriv (fun t => c t y) t +
          orbitAdjoint D.isLocalFrameOn D.field (z t) (κ t) y,
        fun t => pairFlow D.isLocalFrameOn D.field p z κ t +
          orbitDirection D.isLocalFrameOn D.field (z t) (c t)) x) := by
  have h2 := hF'.ae_jetValue_fderiv hF hp hz hJ hg h1 hu hs hK
  rw [← hu] at hB
  have h3 := hB K _ hK
  refine (coeFn_map_add D.spinc.targets.jetValue (fderiv ℝ F J K) (B K)).trans
    ((h2.add h3).trans (.of_eq (funext fun x => ?_)))
  refine (congrArg₂ (· + ·) rfl (fixing_gauge_turnPair h1 hs x)).trans
    (((turnPair (g x)).map_add _ _).symm.trans (congrArg (turnPair (g x)) ?_))
  refine (toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero 0 _ _ 0 x).symm.trans ?_
  rw [zero_add, add_zero]
  rfl

/-- Pairs on the cylinder after a gauge transformation are sections on the slices. -/
theorem exists_isometry_gauge (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ x, ‖g x‖ = 1) :
    ∃ U : ℝ × D.Slice → SpinorPair ≃ₗᵢ[ℝ] PairSpace,
      (∀ c κ q, turnPair (g q) (D.pathEquiv (c, κ) q) =
        U q (extendedSection (c q.1, κ q.1) q.2)) ∧ ∀ s, StronglyMeasurable fun q => U q s := by
  choose A hA using D.exists_isometry
  let R (c : Circle) : PairSpace ≃ₗᵢ[ℝ] PairSpace :=
    .ofSurjective ⟨(turnPair c).toLinearMap, norm_turnPair_apply c⟩
      fun v => ⟨turnPair (c⁻¹ : Circle) v, turnPair_turnPair_inv c v⟩
  let U (q : ℝ × D.Slice) : SpinorPair ≃ₗᵢ[ℝ] PairSpace :=
    (A q.2).trans (R ⟨g q, mem_sphere_zero_iff_norm.2 (h1 q)⟩)
  have hU (c κ) (q : ℝ × D.Slice) : turnPair (g q) (D.pathEquiv (c, κ) q) =
      U q (extendedSection (c q.1, κ q.1) q.2) := congrArg (turnPair (g q)) (hA q.2 q.1 c κ)
  refine ⟨U, hU, fun s => ?_⟩
  have h2 := hU (fun _ _ => (extendedValue.symm s).1)
    fun _ => (fun _ => (extendedValue.symm s).2.1, fun _ => (extendedValue.symm s).2.2)
  have h3 (y : D.Slice) : extendedSection (fun _ => (extendedValue.symm s).1,
      fun _ => (extendedValue.symm s).2.1, fun _ => (extendedValue.symm s).2.2) y = s :=
    extendedValue.apply_symm_apply s
  simp only [h3] at h2
  simp only [← h2]
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  exact (isSmooth_turnPair hg (isSmooth_path.2 ⟨contMDiff_const, contMDiff_const,
    contMDiff_const⟩)).stronglyMeasurable

/-- **The linearised equations along a path of sections** with compact support. -/
theorem exists_jetValue_fderiv_eq (hp : IsTame D.isLocalFrameOn D.field p) (hz : IsSmoothFamily z)
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (hu : gauge D.metric.cylinder g (D.pathEquiv (0, z)) = D.pathEquiv (0, b) + v)
    (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B)
    {U : ℝ × D.Slice → SpinorPair ≃ₗᵢ[ℝ] PairSpace}
    (hU : ∀ c κ q, turnPair (g q) (D.pathEquiv (c, κ) q) = U q (extendedSection (c q.1, κ q.1) q.2))
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
    {V W : ℝ → FrameFields D.isLocalFrameOn SpinorPair}
    (hV : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(V t))
    (hVW : ∀ t y, HasDerivAt (fun s => V s y) (W t y) t) (hVc : ∃ R, ∀ t, R ≤ |t| → V t = 0) :
    ∃ K, D.spinc.targets.jetValue ((fderiv ℝ F J + B) K) =ᵐ[D.metric.cylinder.volume] fun q =>
      U q ((W q.1 + sliceOperator hn hp.smooth (isSmoothField_slice hz q.1) (V q.1)) q.2) := by
  obtain ⟨S, hS⟩ := hVc
  let c : ℝ → D.Slice → ℝ := fun t => (extendedSection.symm (V t)).1
  let κ : ℝ → MonopoleFloer.Field D.Slice := fun t => (extendedSection.symm (V t)).2
  have hcκ := isSmoothFamily_triple hV
  have hs : D.spinc.pairs.IsSmooth (D.pathEquiv (c, κ)) := isSmooth_path.2 hcκ
  have h0 (q : ℝ × D.Slice) (hq : q ∉ Icc (-S) S ×ˢ univ) :
      turnPair (g q) (D.pathEquiv (c, κ) q) = 0 := by
    have h2 : V q.1 = 0 := hS _ (not_lt.1 fun h => hq ⟨abs_le.1 h.le, mem_univ _⟩)
    have h3 : extendedSection (c q.1, κ q.1) = 0 :=
      (extendedSection.apply_symm_apply _).trans (congrArg DFunLike.coe h2)
    exact (hU c κ q).trans ((congrArg (U q) (congrFun h3 q.2)).trans (map_zero _))
  have h4 := HasCompactSupport.intro (isCompact_Icc.prod isCompact_univ) h0
  have h5 := (isSmooth_turnPair hg hs).exists_isSecondJet h4
  obtain ⟨K, hK⟩ := h5
  refine ⟨K, (hF'.ae_jetValue_fderiv_add hF hB hp hz hg h1 hu hJ hs hK).trans
    (.of_eq (funext fun q => (hU _ _ q).trans (congrArg (U q) (congrFun ?_ q.2))))⟩
  have h2 (y : D.Slice) := hasDerivAt_components (hVW q.1 y)
  have h3 (y : D.Slice) := hasDerivAt_timeDeriv hcκ.2 q.1 y
  let a : Extended D.Slice := (fun y => deriv (fun t => c t y) q.1, timeDeriv 1 κ q.1)
  let a' := pairHessian D.isLocalFrameOn D.field p (z q.1) (c q.1, κ q.1)
  have h4 : extendedSection a = W q.1 :=
    (extendedSection.symm_apply_eq.1 (Prod.ext (funext fun y => (h2 y).1.deriv.symm) (Prod.ext
      (funext fun y => (h2 y).2.1.unique (h3 y).1)
        (funext fun y => (h2 y).2.2.unique (h3 y).2)))).symm
  have h5 : (fun y => deriv (fun t => c t y) q.1 +
      orbitAdjoint D.isLocalFrameOn D.field (z q.1) (κ q.1) y,
        pairFlow D.isLocalFrameOn D.field p z κ q.1 +
          orbitDirection D.isLocalFrameOn D.field (z q.1) (c q.1)) = a + a' :=
    Prod.ext rfl (add_assoc _ _ _)
  exact (congrArg extendedSection h5).trans ((map_add extendedSection a a').trans
    (congrArg (· + extendedSection a') h4))

/-- **The cokernel of the linearised equations consists of obstructions.** -/
theorem exists_isObstruction (hp : IsTame D.isLocalFrameOn D.field p)
    (hx : IsMonopole D.isLocalFrameOn D.field p x ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame x))
    (hy : IsMonopole D.isLocalFrameOn D.field p y ∧
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field p (blowUp D.frame y))
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z) (h : D.IsGaugedPath b z J v)
    (hF : ContDiff ℝ ∞ F) (hF' : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B)
    {f : Lp PairSpace 2 D.metric.cylinder.volume}
    (hf : ∀ J', ⟪f, D.spinc.targets.jetValue ((fderiv ℝ F J + B) J')⟫ = 0) :
    ∃ k, IsObstruction D.isLocalFrameOn D.field p z k ∧ (k = 0 → f = 0) ∧
      ∀ r, IsTame D.isLocalFrameOn D.field r → ∀ g : Lp PairSpace 2 D.metric.cylinder.volume,
        (g =ᵐ[D.metric.cylinder.volume]
          D.pathEquiv (0, fun t => r ((D.pathEquiv.symm (D.pathEquiv (0, b) + v)).2 t))) →
          ⟪f, g⟫ = ∫ t, fieldInner D.frame (r (z t)) (k t) := by
  obtain ⟨g, hg, h1, hu⟩ := h.isGaugeEquivalent
  obtain ⟨U, hU, hUm⟩ := exists_isometry_gauge hg h1
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) D.Slice
  have hμ : D.metric.cylinder.volume = (volume : Measure ℝ).prod (frameVolume D.frame) :=
    MetricFrame.volume_cylinder D.metric
  -- the section in the gauge of the path
  obtain ⟨φ, hφ, hfφ⟩ : ∃ φ : ℝ × D.Slice → SpinorPair, MemLp φ 2 D.metric.cylinder.volume ∧
      f =ᵐ[D.metric.cylinder.volume] fun q => U q (φ q) :=
    ⟨_, memLp_symm_apply (fun s => (hUm s).aestronglyMeasurable) (Lp.memLp f),
      .of_eq (funext fun q => ((U q).apply_symm_apply _).symm)⟩
  rw [hμ] at hφ
  obtain ⟨k, hk, hφk⟩ := hz.exists_isObstruction_of_weak D.contMDiff_field D.field_ne_zero
    (hn := hn) hp hx hy hφ fun V W hV hVW hVc => by
      obtain ⟨K, hK⟩ := exists_jetValue_fderiv_eq hp hz.smooth hg h1 hu h.isSecondJet hF hF' hB hU
        (hn := hn) hV hVW hVc
      rw [← hμ]
      exact (inner_eq_integral_symm hfφ hK).1.symm.trans (hf K)
  rw [← hμ] at hφk
  refine ⟨k, hk, fun h0 => ?_, fun r hr g' hg' => ?_⟩
  · have h2 : (f : ℝ × D.Slice → PairSpace) =ᵐ[D.metric.cylinder.volume] 0 := by
      filter_upwards [hfφ, hφk] with q h2 h3
      rw [h2, h3, h0]
      exact (congrArg (U q) (congrFun (map_zero extendedSection) q.2)).trans (map_zero _)
    exact (Lp.eq_zero_iff_ae_eq_zero).2 h2
  · have h2 : g' =ᵐ[D.metric.cylinder.volume] fun q =>
        U q (extendedSection (0, r (z q.1)) q.2) := by
      refine hg'.trans (.of_eq (funext fun q => ?_))
      rw [← hu, pathEquiv_gauge hr hg h1 (isSmooth_path.2 ⟨contMDiff_const, hz.smooth⟩),
        D.pathEquiv.symm_apply_apply]
      exact hU _ _ q
    have h3 : f =ᵐ[D.metric.cylinder.volume] fun q => U q (extendedSection (0, k q.1) q.2) :=
      hfφ.trans (hφk.mono fun q h => congrArg (U q) h)
    obtain ⟨h4, h5⟩ := inner_eq_integral_symm h3 h2
    have := isLocallyFiniteMeasure_frameVolume D.isLocalFrameOn
    have := CompactSpace.isFiniteMeasure (μ := frameVolume D.frame)
    refine h4.trans ?_
    rw [hμ] at h5 ⊢
    rw [integral_prod _ h5]
    refine integral_congr_ae (ae_of_all _ fun t => Eq.trans ?_ (fieldInner_comm (k t) (r (z t))))
    refine integral_congr_ae (ae_of_all _ fun y => (inner_extendedSection _ _ y).trans ?_)
    exact (congrArg (· + _) (zero_mul _)).trans (zero_add _)

end SliceDatum

end FurtherProofs.MonopoleKnot
