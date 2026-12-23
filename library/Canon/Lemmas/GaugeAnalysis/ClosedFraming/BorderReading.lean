/-
Borders of paths of pairs as bounded data in a linear weight, and how their readings move.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.HomotopyTermLift
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.LinearReading
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PointwisePath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchPath

/-!
# Borders read in a linear weight

A border whose vectors are sections of the orientations and whose functions are evaluations has a
reading along every resting path of frames, in every order from the second and in every small
positive weight: the vectors vanish far out, and an order from the second bounds the values at
every point.  Readings move with translations in time, add up for borders put one after the other,
and pass to another resting path of frames by the change of frames, which is bounded in the time.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsFrameBound`: the size of a change of frames.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_frameChange`: the change of frames.
* `FarTopology.InstantonClosed.Cylinder.eventually_exists_isBorderReading`,
  `FarTopology.InstantonClosed.Cylinder.exists_isBorderReading`: readings exist.
* `FarTopology.InstantonClosed.Cylinder.IsBorderReading.exists_shift`: translations.
* `FarTopology.InstantonClosed.Cylinder.IsBorderReading.exists_append`: two borders as one.
* `FarTopology.InstantonClosed.Cylinder.IsBorderReading.reframe`: another path of frames.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} [T2Space M] {e : OrientedFrame o}

/-- `IsFrameBound e n C f`: in the order `n` the fields in the frame `f` and those in `e` differ
by factors of norm at most `C`. -/
def IsFrameBound (e : OrientedFrame o) (n : ℕ) (C : ℝ) (f : OrientedFrame o) : Prop :=
  ∀ (u : PairFields f), ∀ v : PairFields e, (∀ x, v x = u x) →
    ‖(solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (frameFields e f u)‖ ≤ C * ‖(solvableOperator_extendedHessianEnd (e := e)
          isConnection_trivial).embed n v‖ ∧
      ‖(solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n v‖ ≤
        C * ‖(solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (frameFields e f u)‖

variable [ConnectedSpace M] {F F₁ F₂ : ℝ → OrientedFrame o} {a a₁ a₂ : ℝ} {n : ℕ}

/-- **The size of the changes of frames** along a resting path is bounded. -/
theorem exists_isFrameBound (hF : IsRestingPath e F a) (hn : 2 ≤ n) :
    ∃ C, 0 ≤ C ∧ ∀ t, IsFrameBound e n C (F t) := by
  obtain ⟨hr, hr', B, B', hB, hB'⟩ :=
    exists_isZeroOrderPath_rootDensity hF.smooth hF.left hF.right
  obtain ⟨L, C₁, hC₁, hL⟩ := hB.exists_lift_bound hn
  obtain ⟨L', C₂, hC₂, hL'⟩ := hB'.exists_lift_bound hn
  refine ⟨max C₁ C₂, (norm_nonneg _).trans ((hC₁ 0).trans (le_max_left _ _)),
    fun t u v hv => ?_⟩
  have h1 : mulField _ (hr t) v = frameFields e (F t) u :=
    FrameFields.ext' (funext fun x => by simp [hv x])
  have h2 : mulField _ (hr' t) (frameFields e (F t) u) = v :=
    FrameFields.ext' (funext fun x => by
      simp [hv x, smul_inv_smul₀ (rootDensity_pos e (F t) x).ne'])
  constructor
  · rw [← h1, ← hL]
    exact ((L t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC₁ t).trans (le_max_left _ _)) (norm_nonneg _))
  · conv_lhs => rw [← h2, ← hL']
    exact ((L' t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC₂ t).trans (le_max_right _ _)) (norm_nonneg _))

/-- **The change of frames** between two resting paths is a bounded path of operators of the
order. -/
theorem exists_frameChange (h₁ : IsRestingPath e F₁ a₁) (h₂ : IsRestingPath e F₂ a₂)
    (hn : 2 ≤ n) :
    ∃ Θ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ (u : smoothPaths M) t,
        Θ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F₁ u t)) =
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F₂ u t)) ∧
      (∀ t, F₁ t = F₂ t → Θ t = ContinuousLinearMap.id ℝ _) ∧
      ∀ C, (∀ t, IsFrameBound e n C (F₁ t)) → (∀ t, IsFrameBound e n C (F₂ t)) →
        ∀ t, ‖Θ t‖ ≤ C * C := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hr₁ := isSmoothFamily_rootDensity (e := e) F₁ h₁.smooth
  have hr₂ := isSmoothFamily_rootDensity (e := e) F₂ h₂.smooth
  set Z : ℝ → M → imaginaryValues →L[ℝ] imaginaryValues := fun t x =>
    ((rootDensity e (F₁ t) x)⁻¹ * rootDensity e (F₂ t) x) •
      ContinuousLinearMap.id ℝ imaginaryValues
  have hZ : IsSmoothFamily Z := ((hr₁.inv₀ fun p => (rootDensity_pos e (F₁ p.1) p.2).ne').mul
    hr₂).smul contMDiff_const
  obtain ⟨L, hLc, hLe, -, hLb⟩ :=
    exists_continuous_pointwise_lifts (e := e) isConnection_trivial hZ hn
  set R := max |a₁| |a₂|
  have hrest : ∀ {G : ℝ → OrientedFrame o} {b : ℝ}, IsRestingPath e G b → |b| ≤ R →
      (∀ t, t ≤ -R → G t = G (-R)) ∧ ∀ t, R ≤ t → G t = G R := fun {G b} h hb =>
    have hbR : b ≤ R := (le_abs_self b).trans hb
    ⟨fun t ht => (h.left t (ht.trans (neg_le_neg hbR))).trans (h.left _ (neg_le_neg hbR)).symm,
      fun t ht => (h.right t (hbR.trans ht)).trans (h.right _ hbR).symm⟩
  obtain ⟨hl₁, hu₁⟩ := hrest h₁ (le_max_left _ _)
  obtain ⟨hl₂, hu₂⟩ := hrest h₂ (le_max_right _ _)
  obtain ⟨C₀, hC₀⟩ := hLb R (fun t ht => by simp only [Z, hl₁ t ht, hl₂ t ht])
    fun t ht => by simp only [Z, hu₁ t ht, hu₂ t ht]
  have hLf : ∀ t (u : PairFields (F₁ t)) (u' : PairFields (F₂ t)), (∀ x, u' x = u x) →
      L t (hT.embed n (frameFields e (F₁ t) u)) = hT.embed n (frameFields e (F₂ t) u') :=
    fun t u u' hu => by
      rw [hLe]
      exact congrArg _ (FrameFields.ext' (funext fun x => by
        simp [Z, hu x, smul_smul, ← mul_assoc,
          mul_inv_cancel₀ (rootDensity_pos e (F₁ t) x).ne']))
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup L hLc C₀ hC₀, fun u t => ?_,
    fun t ht => ?_, fun C hb₁ hb₂ t => ?_⟩
  · exact hLf t _ _ fun x => rfl
  · refine SolvableOperator.ext_embed (hT := hT) (m := n) fun v => ?_
    show L t _ = _
    rw [hLe]
    exact congrArg _ (FrameFields.ext' (funext fun x => by
      simp [Z, ht, inv_mul_cancel₀ (rootDensity_pos e (F₂ t) x).ne']))
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_self_nonneg C) fun y => ?_
    refine (hT.denseRange_embed n).induction_on y (isClosed_le (by fun_prop) (by fun_prop))
      fun w => ?_
    obtain ⟨u, rfl⟩ := (frameFields e (F₁ t)).surjective w
    show ‖L t (hT.embed n (frameFields e (F₁ t) u))‖ ≤ _
    set v : PairFields e := FrameFields.mk e.isFrame u u.contMDiff
    set u' : PairFields (F₂ t) := FrameFields.mk (F₂ t).isFrame u u.contMDiff
    rw [hLf t u u' fun x => by simp [u']]
    have h2 := (hb₂ t u' v fun x => by simp [u', v]).1
    have h1 := (hb₁ t u v fun x => by simp [v]).2
    rcases le_total 0 C with hC | hC
    · rw [mul_assoc]
      exact h2.trans (mul_le_mul_of_nonneg_left h1 hC)
    · exact (h2.trans (mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg _))).trans
        (mul_nonneg (mul_self_nonneg C) (norm_nonneg _))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The value of an evaluation is a functional of the value of the field. -/
theorem exists_evalForms_functional {q : PairPath M → ℝ} (hq : q ∈ evalForms M) :
    ∃ (t : ℝ) (x : M) (φ : imaginaryValues →L[ℝ] ℝ),
      ∀ (u : PairPath M) (v : PairFields e), toPair v = u t → q u = φ (v x) := by
  obtain ⟨⟨t, x⟩, w, rfl⟩ := hq
  let P : Fin 4 → imaginaryValues →L[ℝ] ℍ[ℝ] := fun k =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp imaginaryValues.subtypeL
  refine ⟨t, x, (innerSL ℝ w.1).comp (P 0) + ∑ k, (innerSL ℝ (w.2 k)).comp (P k.succ),
    fun u v hv => ?_⟩
  simp only [← hv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm w.1,
    fun k => real_inner_comm (w.2 k)]
  rfl

/-- **An order from the second bounds evaluations.**  A functional of the value at a point is one
of the order. -/
theorem exists_evalFunctional (hn : 2 ≤ n) (x : M) (φ : imaginaryValues →L[ℝ] ℝ) :
    ∃ ℓ : Completion (PairFields e) →L[ℝ] ℝ, ∀ v : PairFields e,
      ℓ ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n v) =
        φ (v x) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e)
    (isConnection_trivial (M := M))
  obtain ⟨c, -, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD hT n
  obtain ⟨C, hC, hsup⟩ := exists_norm_le_jetNorm (V := imaginaryValues) e.isFrame
    finrank_euclideanSpace_fin
  let f : PairFields e →ₗ[ℝ] ℝ :=
    { toFun := fun v => φ (v x)
      map_add' := fun u v => by simp
      map_smul' := fun r u => by simp }
  refine ⟨f.extendOfNorm (hT.embed n), fun v =>
    LinearMap.extendOfNorm_eq (hT.denseRange_embed n) ⟨‖φ‖ * (C * c), fun u => ?_⟩ v⟩
  rw [SolvableOperator.norm_embed, mul_assoc, mul_assoc]
  exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hsup _ u.contMDiff x).trans
    (mul_le_mul_of_nonneg_left ((jetNorm_mono hn _).trans (hle u)) hC)) (norm_nonneg φ))

/-- A smooth path bounded with the rates `η` early and `ρ` late is a bounded path in every weight
between, which vanishes far out. -/
theorem exists_vanishingPath (hF : IsRestingPath e F a) (u : smoothPaths M) {d η ρ : ℝ}
    (hη : η < d) (hρ : d < ρ)
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent η ρ t) • (u : PairPath M) t) :
    ∃ g : ℝ →ᵇ Completion (PairFields e), Tendsto g (cocompact ℝ) (𝓝 0) ∧
      ∀ t, g t = Real.exp (d * t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F u t) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have h := (isBddPairPath_iff_pathPairFields hF.smooth hF.left hF.right _ u).1 hu n 0
  obtain ⟨C, hC⟩ := h.exists_bound
  set μ := min (d - η) (ρ - d)
  have hμ : 0 < μ := lt_min (by linarith) (by linarith)
  have hexp : ∀ t, d * t - weightExponent η ρ t ≤ |η| + |ρ| + -μ * |t| := fun t => by
    rcases le_total t 0 with ht | ht
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonpos (a := η) (b := ρ) ht)
      rw [abs_of_nonpos ht]
      nlinarith [min_le_left (d - η) (ρ - d), abs_nonneg ρ]
    · have := abs_le.1 (abs_weightExponent_sub_le_of_nonneg (a := η) (b := ρ) ht)
      rw [abs_of_nonneg ht]
      nlinarith [min_le_right (d - η) (ρ - d), abs_nonneg η]
  have heq : ∀ t, Real.exp (d * t - weightExponent η ρ t) •
      hT.embed n (Real.exp (weightExponent η ρ t) • pathPairFields e F u t) =
      Real.exp (d * t) • hT.embed n (pathPairFields e F u t) := fun t => by
    rw [map_smul, smul_smul, ← Real.exp_add, sub_add_cancel]
  have hbd : ∀ t, ‖Real.exp (d * t) • hT.embed n (pathPairFields e F u t)‖ ≤
      Real.exp (|η| + |ρ| + -μ * |t|) * C := fun t => by
    rw [← heq, norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul (Real.exp_le_exp.2 (hexp t)) (hC t) (norm_nonneg _) (Real.exp_pos _).le
  have hcont : Continuous fun t => Real.exp (d * t) • hT.embed n (pathPairFields e F u t) := by
    simp only [← heq]
    exact ((continuous_const.mul continuous_id).sub
      (contDiff_weightExponent η ρ).continuous).rexp.smul h.continuous
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont
    (Real.exp (|η| + |ρ|) * |C|) fun t => (hbd t).trans ?_, ?_, fun t => rfl⟩
  · exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])) (le_abs_self C)
      ((norm_nonneg _).trans (hC t)) (Real.exp_pos _).le
  · refine squeeze_zero_norm hbd ?_
    have h0 : Tendsto (fun t : ℝ => |η| + |ρ| + -μ * |t|) (cocompact ℝ) atBot :=
      tendsto_atBot_add_const_left _ _
        ((tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos hμ))
    simpa using (Real.tendsto_exp_atBot.comp h0).mul_const C

/-- **Borders are read** in every small weight, the same along all resting paths of frames: the
rates of the vectors do not see the frames. -/
theorem eventually_exists_isBorderReading (hn : 2 ≤ n)
    (β : Border (PairPath M) (PairPath M)) (hψ : ∀ j, β.ψ j ∈ orientationSubmodule e)
    (hQ : ∀ i, (fun u => β.Q u i) ∈ evalForms M) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ (F : ℝ → OrientedFrame o) (a : ℝ), IsRestingPath e F a →
      ∃ Ψ Q, IsBorderReading e F n d β Ψ Q := by
  set hT := solvableOperator_extendedHessianEnd (e := e) (isConnection_trivial (M := M))
  have hrate : ∀ j, ∃ ρ > 0, ∀ η > 0, IsBddPairPath e fun t =>
      Real.exp (weightExponent η ρ t) • β.ψ j t := fun j => by
    have h := hψ j
    rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff] at h
    exact h
  choose ρ hρ hu using hrate
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun j =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hρ j))] with d hd hdρ
  intro F a hF
  have hd0 : (0 : ℝ) < d := hd
  let us : Fin β.m → smoothPaths M := fun j =>
    ⟨β.ψ j, orientationSubmodule_le_smoothPaths (hψ j)⟩
  choose g hg0 hg using fun j => exists_vanishingPath (n := n) hF (us j) (half_lt_self hd0)
    (hdρ j) (hu j _ (half_pos hd0))
  choose t₀ x₀ φ hφ using fun i => exists_evalForms_functional (e := e) (hQ i)
  choose ℓ hℓ using fun i => exists_evalFunctional (e := e) hn (x₀ i)
    ((Real.exp (-(d * t₀ i)) * (rootDensity e (F (t₀ i)) (x₀ i))⁻¹) • φ i)
  refine ⟨(Fintype.linearCombination ℝ g).toContinuousLinearMap,
    ContinuousLinearMap.pi fun i => (ℓ i).comp (BoundedContinuousFunction.evalCLM ℝ (t₀ i)),
    hψ, fun j => isBddPairPath_exp_smul_of_le le_rfl (hdρ j).le (hu j d hd0), hQ,
    fun p u hp t => ?_, fun p => ?_, fun i => ⟨t₀ i, ℓ i, fun v => rfl, fun u => ?_⟩⟩
  · have hsum : u = ∑ j, p j • us j := Subtype.ext (by simp [hp, us])
    rw [hsum]
    simp [Fintype.linearCombination_apply, hg, map_sum, map_smul, Finset.sum_apply,
      Finset.smul_sum, smul_comm (Real.exp (d * t))]
  · have h := tendsto_finsetSum Finset.univ fun j _ => (hg0 j).const_smul (p j)
    simp only [smul_zero, Finset.sum_const_zero] at h
    exact h.congr fun t => by simp [Fintype.linearCombination_apply]
  · rw [map_smul, hℓ, hφ i u (smoothField e u (t₀ i)) (toPair_smoothField u _)]
    simp [pathPairFields_apply, smul_eq_mul, Real.exp_neg]
    field_simp [(rootDensity_pos e (F (t₀ i)) (x₀ i)).ne']

/-- **Borders are read** along one resting path of frames. -/
theorem exists_isBorderReading (hF : IsRestingPath e F a) (hn : 2 ≤ n)
    (β : Border (PairPath M) (PairPath M)) (hψ : ∀ j, β.ψ j ∈ orientationSubmodule e)
    (hQ : ∀ i, (fun u => β.Q u i) ∈ evalForms M) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ Ψ Q, IsBorderReading e F n d β Ψ Q :=
  (eventually_exists_isBorderReading hn β hψ hQ).mono fun _ h => h F a hF

variable {d : ℝ} {β β' : Border (PairPath M) (PairPath M)}
  {Ψ : (Fin β.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
  {Q : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β.n → ℝ)}
  {Ψ' : (Fin β'.m → ℝ) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))}
  {Q' : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (Fin β'.n → ℝ)}

omit [ConnectedSpace M]

/-- **The functions see a bounded time.** -/
theorem IsBorderReading.exists_local (h : IsBorderReading e F n d β Ψ Q) :
    ∃ T, ∀ v w : ℝ →ᵇ Completion (PairFields e), (∀ t, |t| ≤ T → v t = w t) → Q v = Q w := by
  choose t ℓ hQ hu using h.eval
  refine ⟨∑ i, |t i|, fun v w hvw => funext fun i => ?_⟩
  rw [hQ, hQ, hvw _ (Finset.single_le_sum (fun k _ => abs_nonneg (t k)) (Finset.mem_univ i))]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- A translation keeps the paths bounded with one rate. -/
theorem shift_mem_weightedPaths (c : ℝ) {u : PairPath M} (hu : u ∈ weightedPaths e d d) :
    shift c u ∈ weightedPaths e d d := by
  obtain ⟨hs, hre, hb⟩ := (isBddPairPath_exp_smul_iff d d).1 hu
  have hsub : ∀ {G : ℝ → M → ℍ[ℝ]}, IsSmoothFamily G → IsSmoothFamily fun t => G (t - c) :=
    fun hG => hG.comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)
  refine (isBddPairPath_exp_smul_iff d d).2 ⟨⟨hsub hs.1, fun k => hsub (hs.2 k)⟩,
    fun t x => hre _ x, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := hb j w
  refine ⟨|C| * Real.exp (|d * c| + 2 * |d|), fun t _ x => ?_⟩
  have hlin : ∀ s, |weightExponent d d s - d * s| ≤ |d| := fun s =>
    (le_total s 0).elim abs_weightExponent_sub_le_of_nonpos abs_weightExponent_sub_le_of_nonneg
  have hle : C * Real.exp (-weightExponent d d (t + -c)) ≤
      |C| * Real.exp (|d * c| + 2 * |d|) * Real.exp (-weightExponent d d t) := by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    have h1 := abs_le.1 (hlin t)
    have h2 := abs_le.1 (hlin (t + -c))
    nlinarith [le_abs_self (d * c)]
  rw [show shift c u = fun t => u (t + -c) from funext fun t => by simp [shift, sub_eq_add_neg],
    iterate_timeDeriv_translate]
  exact ⟨(hC _ trivial x).1.trans hle, fun k => ((hC _ trivial x).2 k).trans hle⟩

omit [T2Space M] in
/-- The fields of a translated path. -/
theorem pathPairFields_shift (c : ℝ) {u u₀ : smoothPaths M}
    (h : ∀ t, (u : PairPath M) t = (u₀ : PairPath M) (t - c)) (t : ℝ) :
    pathPairFields e (fun t => F (t - c)) u t = pathPairFields e F u₀ (t - c) := by
  have hv : smoothField e u t = smoothField e u₀ (t - c) :=
    toPair_injective (by rw [toPair_smoothField, toPair_smoothField, h])
  exact FrameFields.ext' (funext fun x => by rw [pathPairFields_apply, pathPairFields_apply, hv])

/-- **A translation in time**: the reading of the translated border, its coordinates those of the
border times one exponential. -/
theorem IsBorderReading.exists_shift (h : IsBorderReading e F n d β Ψ Q) (c : ℝ) :
    ∃ (eP : (Fin (β.transport (shift c) (shift (-c))).m → ℝ) ≃L[ℝ] (Fin β.m → ℝ))
      (eY : (Fin β.n → ℝ) ≃L[ℝ] (Fin (β.transport (shift c) (shift (-c))).n → ℝ)),
      (∀ (h : β.m = (β.transport (shift c) (shift (-c))).m) x,
        eP x = Real.exp (d * c) • fun i => x (Fin.cast h i)) ∧
      (∀ (h : (β.transport (shift c) (shift (-c))).n = β.n) y,
        eY y = Real.exp (-(d * c)) • fun i => y (Fin.cast h i)) ∧
      IsBorderReading e (fun t => F (t - c)) n d (β.transport (shift c) (shift (-c)))
        (((shiftPath (-c)).comp Ψ).comp eP.toContinuousLinearMap)
        (eY.toContinuousLinearMap.comp (Q.comp (shiftPath c))) ∧
      eY.toContinuousLinearMap.comp
          (β.M.mulVecLin.toContinuousLinearMap.comp eP.toContinuousLinearMap) =
        (β.transport (shift c) (shift (-c))).M.mulVecLin.toContinuousLinearMap := by
  let r := Units.mk0 (Real.exp (d * c)) (Real.exp_ne_zero _)
  refine ⟨ContinuousLinearEquiv.smulLeft r, ContinuousLinearEquiv.smulLeft r⁻¹, fun _ x => rfl,
    fun _ y => funext fun i => congrArg (· * y i) (Real.exp_neg (d * c)).symm,
    ⟨fun j => shift_mem_orientationSubmodule c (h.vec_mem j),
      fun j => shift_mem_weightedPaths c (h.vec_weighted j), fun (i : Fin β.n) => ?_,
      fun (p : Fin β.m → ℝ) u (hp : (u : PairPath M) = ∑ j, p j • shift c (β.ψ j)) t => ?_,
      fun (p : Fin β.m → ℝ) => ?_, fun (i : Fin β.n) => ?_⟩, ?_⟩
  · obtain ⟨q, w, hq⟩ := h.forms i
    refine ⟨(q.1 + c, q.2), w, funext fun u => ?_⟩
    refine (congrFun hq (shift (-c) u)).trans ?_
    simp [shift]
  · have hu : shift (-c) (u : PairPath M) = ∑ j, p j • β.ψ j := by
      rw [hp, ← shiftEquiv_apply, map_sum]
      simp [shift_shift]
    let u₀ : smoothPaths M := ⟨∑ j, p j • β.ψ j, Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (orientationSubmodule_le_smoothPaths (h.vec_mem j))⟩
    rw [pathPairFields_shift c (u₀ := u₀) (fun s => by
      show (u : PairPath M) s = (∑ j, p j • β.ψ j) (s - c)
      rw [← hu]
      simp [shift]) t]
    show Ψ (Real.exp (d * c) • p) (t + -c) = _
    rw [map_smul, BoundedContinuousFunction.coe_smul]
    simp only [h.vec p u₀ rfl, smul_smul, ← Real.exp_add, ← sub_eq_add_neg]
    rw [show d * c + d * (t - c) = d * t by ring]
  · have hc : Tendsto (fun t : ℝ => t + -c) (cocompact ℝ) (cocompact ℝ) :=
      (Homeomorph.addRight (-c)).isClosedEmbedding.tendsto_cocompact
    exact (h.tail (Real.exp (d * c) • p)).comp hc
  · obtain ⟨t, ℓ, hQ, hu⟩ := h.eval i
    refine ⟨t + c, Real.exp (-(d * c)) • ℓ, fun v => ?_, fun u => ?_⟩
    · show ((r⁻¹ : ℝˣ) : ℝ) * Q (shiftPath c v) i = _
      simp [r, hQ, ← Real.exp_neg]
    · let u₀ : smoothPaths M := ⟨shift (-c) u, ⟨
        ⟨(u.2.1.1).comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd),
          fun l => (u.2.1.2 l).comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)⟩,
        fun s x => u.2.2 _ x⟩⟩
      rw [pathPairFields_shift c (u₀ := u₀) (fun s => by simp [u₀, shift]) (t + c),
        add_sub_cancel_right]
      refine (hu u₀).trans ?_
      simp only [map_smul, _root_.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← Real.exp_add, mul_add, add_neg_cancel_right]
  · refine ContinuousLinearMap.ext fun (p : Fin β.m → ℝ) => ?_
    show ((r⁻¹ : ℝˣ) : ℝ) • β.M.mulVec (((r : ℝˣ) : ℝ) • p) = β.M.mulVec p
    rw [Matrix.mulVec_smul, smul_smul, Units.inv_mul, one_smul]

/-- **Two borders one after the other**: the reading of both, in the coordinates of the first and
then of the second. -/
theorem IsBorderReading.exists_append (h : IsBorderReading e F n d β Ψ Q)
    (h' : IsBorderReading e F n d β' Ψ' Q') :
    ∃ (eP : (Fin (β.append β').m → ℝ) ≃L[ℝ] ((Fin β.m → ℝ) × (Fin β'.m → ℝ)))
      (eY : ((Fin β.n → ℝ) × (Fin β'.n → ℝ)) ≃L[ℝ] (Fin (β.append β').n → ℝ)),
      (∀ (h : β.m + β'.m = (β.append β').m) x, eP x = (fun i => x (Fin.cast h (Fin.castAdd β'.m i)),
        fun i => x (Fin.cast h (Fin.natAdd β.m i)))) ∧
      (∀ (h : (β.append β').n = β.n + β'.n) y i, eY y i = Fin.append y.1 y.2 (Fin.cast h i)) ∧
      IsBorderReading e F n d (β.append β') ((Ψ.coprod Ψ').comp eP.toContinuousLinearMap)
        (eY.toContinuousLinearMap.comp (Q.prod Q')) ∧
      eY.toContinuousLinearMap.comp ((β.M.mulVecLin.toContinuousLinearMap.prodMap
          β'.M.mulVecLin.toContinuousLinearMap).comp eP.toContinuousLinearMap) =
        (β.append β').M.mulVecLin.toContinuousLinearMap := by
  let E : ∀ p q : ℕ, ((Fin p → ℝ) × (Fin q → ℝ)) ≃L[ℝ] (Fin (p + q) → ℝ) := fun p q =>
    { Fin.appendEquiv p q with
      map_add' := fun x y => funext fun i => by
        refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;> simp [Fin.appendEquiv]
      map_smul' := fun r x => funext fun i => by
        refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;> simp [Fin.appendEquiv]
      : ((Fin p → ℝ) × (Fin q → ℝ)) ≃ₗ[ℝ] (Fin (p + q) → ℝ) }.toContinuousLinearEquiv
  have hE : ∀ p q x y, E p q (x, y) = Fin.append x y := fun _ _ _ _ => rfl
  have hmem : ∀ {S : Set (PairPath M)}, (∀ j, β.ψ j ∈ S) → (∀ j, β'.ψ j ∈ S) →
      ∀ j, Fin.append β.ψ β'.ψ j ∈ S := fun h₁ h₂ => Fin.addCases
    (fun j => by simpa using h₁ j) fun j => by simpa using h₂ j
  refine ⟨(E β.m β'.m).symm, E β.n β'.n, fun _ x => rfl, fun _ y i => rfl,
    ⟨fun (j : Fin (β.m + β'.m)) => hmem h.vec_mem h'.vec_mem j,
      fun (j : Fin (β.m + β'.m)) => hmem h.vec_weighted h'.vec_weighted j,
      fun (i : Fin (β.n + β'.n)) => ?_,
      fun (p : Fin (β.m + β'.m) → ℝ) u
        (hp : (u : PairPath M) = ∑ j, p j • Fin.append β.ψ β'.ψ j) t => ?_,
      fun (p : Fin (β.m + β'.m) → ℝ) => ?_,
      fun (i : Fin (β.n + β'.n)) => ?_⟩, ?_⟩
  · show (fun u => Fin.append (β.Q u) (β'.Q u) i) ∈ evalForms M
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using h.forms j
    · simpa using h'.forms j
  · obtain ⟨⟨x, y⟩, rfl⟩ := (E β.m β'.m).surjective p
    let v : smoothPaths M := ⟨∑ j, x j • β.ψ j, Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (orientationSubmodule_le_smoothPaths (h.vec_mem j))⟩
    let v' : smoothPaths M := ⟨∑ j, y j • β'.ψ j, Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (orientationSubmodule_le_smoothPaths (h'.vec_mem j))⟩
    have hu : u = v + v' := Subtype.ext (hp.trans (by simp [v, v', hE, Fin.sum_univ_add]))
    show (Ψ.coprod Ψ') ((E β.m β'.m).symm (E β.m β'.m (x, y))) t = _
    rw [ContinuousLinearEquiv.symm_apply_apply, hu]
    simp [h.vec x v rfl t, h'.vec y v' rfl t, smul_add]
  · have h0 := (h.tail ((E β.m β'.m).symm p).1).add (h'.tail ((E β.m β'.m).symm p).2)
    rw [add_zero] at h0
    exact h0
  · show ∃ (t : ℝ) (ℓ : Completion (PairFields e) →L[ℝ] ℝ),
      (∀ v, Fin.append (Q v) (Q' v) i = ℓ (v t)) ∧ ∀ u : smoothPaths M,
      Fin.append (β.Q u) (β'.Q u) i = ℓ (Real.exp (d * t) •
        (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          (pathPairFields e F u t))
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using h.eval j
    · simpa using h'.eval j
  · refine ContinuousLinearMap.ext fun (p : Fin (β.m + β'.m) → ℝ) => ?_
    obtain ⟨⟨x, y⟩, rfl⟩ := (E β.m β'.m).surjective p
    show E β.n β'.n (β.M.mulVec ((E β.m β'.m).symm (E β.m β'.m (x, y))).1,
        β'.M.mulVec ((E β.m β'.m).symm (E β.m β'.m (x, y))).2) =
      Matrix.mulVec (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (β.M i₁) 0 j)
        (fun i₂ => Fin.addCases 0 (β'.M i₂) j) i) (E β.m β'.m (x, y))
    rw [ContinuousLinearEquiv.symm_apply_apply, hE, hE]
    refine funext (Fin.addCases (fun i => ?_) fun i => ?_) <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- **Another path of frames**: where the functions see only times with the same frames, the
reading moves by the change of frames. -/
theorem IsBorderReading.reframe (h : IsBorderReading e F₁ n d β Ψ Q)
    {Θ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hΘ : ∀ (u : smoothPaths M) t,
      Θ t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F₁ u t)) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
        (pathPairFields e F₂ u t))
    (T : Set ℝ) (hT : ∀ t ∈ T, F₁ t = F₂ t)
    (hQ : ∀ v w : ℝ →ᵇ Completion (PairFields e), (∀ t ∈ T, v t = w t) → Q v = Q w) :
    IsBorderReading e F₂ n d β ((mulOp Θ).comp Ψ) Q := by
  have hid : ∀ t ∈ T, Θ t = ContinuousLinearMap.id ℝ _ := fun t ht => by
    refine SolvableOperator.ext_embed
      (hT := solvableOperator_extendedHessianEnd (e := e) isConnection_trivial) (m := n)
      fun v => ?_
    set w := FrameFields.mk e.isFrame (fun x => (rootDensity e (F₁ t) x)⁻¹ • v x)
      (((contMDiff_rootDensity e (F₁ t)).inv₀ fun x => (rootDensity_pos e _ x).ne').smul
        v.contMDiff) with hwdef
    have hw := isSmoothPair_toPair w
    let u : smoothPaths M := ⟨fun _ => toPair w, ⟨⟨hw.1.comp contMDiff_snd,
      fun l => (hw.2.2 l).1.comp contMDiff_snd⟩, fun _ x => ⟨hw.2.1 x, fun l => (hw.2.2 l).2 x⟩⟩⟩
    have hv : pathPairFields e F₁ u t = v := FrameFields.ext' (funext fun x => by
      rw [pathPairFields_apply, show smoothField e u t = w from
        toPair_injective (toPair_smoothField u t)]
      simp [hwdef, smul_inv_smul₀ (rootDensity_pos e (F₁ t) x).ne'])
    have hv₂ : pathPairFields e F₂ u t = v := by
      rw [← hv]
      exact FrameFields.ext' (funext fun x => by
        rw [pathPairFields_apply, pathPairFields_apply, hT t ht])
    simpa [hv, hv₂] using hΘ u t
  refine ⟨h.vec_mem, h.vec_weighted, h.forms, fun p u hp t => ?_, fun p => ?_, fun i => ?_⟩
  · simp [h.vec p u hp t, hΘ u t]
  · refine squeeze_zero_norm (fun t => ?_) (by simpa using (h.tail p).norm.const_mul ‖Θ‖)
    exact ((Θ t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Θ.norm_coe_le_norm t) (norm_nonneg _))
  obtain ⟨t, ℓ, hQi, hu⟩ := h.eval i
  refine ⟨t, ℓ, hQi, fun u => ?_⟩
  by_cases ht : t ∈ closure T
  · have hcl : IsClosed {s | Θ s = ContinuousLinearMap.id ℝ _} :=
      isClosed_eq Θ.continuous continuous_const
    rw [hu u, ← hΘ u t, show Θ t = ContinuousLinearMap.id ℝ _ from hcl.closure_subset_iff.2 hid ht,
      ContinuousLinearMap.id_apply]
  · obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_closure (s := T)) isClosed_singleton (disjoint_singleton_right.2 ht)
    have hℓ : ∀ y, ℓ y = 0 := fun y => by
      let v : ℝ →ᵇ Completion (PairFields e) := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun s => χ s • y) (χ.continuous.smul continuous_const) ‖y‖ fun s => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ s).1]
          exact mul_le_of_le_one_left (norm_nonneg y) (hχ s).2
      have h0 := congrFun (hQ v 0 fun s hs => by simp [v, hχ0 (subset_closure hs)]) i
      simpa [hQi, v, hχ1 rfl] using h0
    rw [hu u, hℓ, hℓ]

end FarTopology.InstantonClosed.Cylinder

end
