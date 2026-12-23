/-
The linearised problem of a family of monopole equations in the direction of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.QuadraticFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.TemporalGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SpinorIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.GaugeTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceEquation

/-!
# The linearised problem in gauge directions

Near a solution of a family of Seiberg-Witten equations the gauge transformations `exp (i ξ)` change
neither the equations nor the conditions.  So in the direction of such a transformation only the
gauge fixing is left of the linearised problem: the operator `d*d + |φ|²`.

## Main results

* `FurtherProofs.MonopoleKnot.snd_linearization_gaugeDirection`: the conditions.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.coeFn_linearization_gaugeDirection`: the
  equations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {ξ : M → ℝ} {u : M → PairSpace}

/-- The path from the pair `u` along its gauge orbit in the direction of `ξ`, less `u`. -/
private def orbit (T : MetricFrame I M 4) (ξ : M → ℝ) (u : M → PairSpace) (s : ℝ) (x : M) :
    PairSpace :=
  -s • toLp 2 ((MetricBundle.trivial T ℝ).gradient ξ x, 0) +
    ((Real.cos (s * ξ x) - 1) • toLp 2 (0, (u x).snd) +
      Real.sin (s * ξ x) • toLp 2 (0, phase Complex.I (u x).snd))

omit [FiniteDimensional ℝ E] in
/-- The path consists of gauge transforms. -/
private theorem isGaugeEquivalent_orbit (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) (s : ℝ) :
    IsGaugeEquivalent T u (u + orbit T ξ u s) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Complex.exp ((s * t : ℝ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
  refine ⟨fun y => Complex.exp ((s * ξ y : ℝ) * Complex.I), h1.comp_contMDiff hξ,
    fun y => Complex.norm_exp_ofReal_mul_I _, funext fun x => ofLp_injective 2 (Prod.ext
      (PiLp.ext fun i => ?_) ?_)⟩
  · have h2 := gaugeForm_exp (T := T) (ξ := fun y => s * ξ y)
      ((contMDiff_const.mul hξ).mdifferentiableAt (x := x) (by simp)) i
    have h3 : frameDeriv T.frame i (fun y => s * ξ y) x = s * frameDeriv T.frame i ξ x :=
      frameDeriv_clm_apply T.frame i (s • ContinuousLinearMap.id ℝ ℝ)
        (hξ.mdifferentiableAt (by simp))
    show (u x).fst i - gaugeForm T (fun y => Complex.exp ((s * ξ y : ℝ) * Complex.I)) x i = _
    rw [h2, h3]
    simp [orbit, MetricBundle.gradient_apply, MetricBundle.deriv_trivial, sub_eq_add_neg]
  · show phase (Complex.exp ((s * ξ x : ℝ) * Complex.I)) (u x).snd = _
    rw [phase_eq, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp [orbit]
    module

/-- The path is smooth. -/
private theorem isSmoothFamily_orbit (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) (hu : S.pairs.IsSmooth u) :
    S.pairs.IsSmoothFamily univ (orbit T ξ u) := by
  have hφ := (MetricBundle.isSmooth_prod.1 hu).2
  have h0 {c : ℝ → ℝ → ℝ} (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2) {v : M → PairSpace}
      (hv : S.pairs.IsSmooth v) : S.pairs.IsSmoothFamily univ fun s x => c s (ξ x) • v x :=
    S.pairs.isParallelPairing_smul.isSmoothFamily (MetricBundle.isSmoothFamily_trivial.2
      (hc.contMDiff.comp (contMDiff_fst.prodMk_space (hξ.comp contMDiff_snd))).contMDiffOn)
        hv.isSmoothFamily
  have h1 := h0 (c := fun s _ => -s) (v := fun x =>
    toLp 2 ((MetricBundle.trivial T ℝ).gradient ξ x, 0)) contDiff_fst.neg
      (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_gradient
        (MetricBundle.isSmooth_trivial.2 hξ), MetricBundle.isSmooth_zero⟩)
  have h2 := h0 (c := fun s t => Real.cos (s * t) - 1) (v := fun x => toLp 2 (0, (u x).snd))
    ((contDiff_fst.mul contDiff_snd).cos.sub contDiff_const)
      (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, hφ⟩)
  have h3 := h0 (c := fun s t => Real.sin (s * t))
    (v := fun x => toLp 2 (0, phase Complex.I (u x).snd)) (contDiff_fst.mul contDiff_snd).sin
      (MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, S.isParallel_plus.isSmooth hφ⟩)
  exact h1.add (h2.add h3)

omit [FiniteDimensional ℝ E] in
/-- The velocity of the path. -/
private theorem hasDerivAt_orbit (x : M) :
    HasDerivAt (fun s => orbit T ξ u s x) (gaugeDirection T ξ u x) 0 := by
  have h0 : HasDerivAt (fun s : ℝ => s * ξ x) (ξ x) 0 := hasDerivAt_mul_const (ξ x)
  refine (((hasDerivAt_id (0 : ℝ)).neg.smul_const _).add (((h0.cos.sub_const 1).smul_const _).add
    (h0.sin.smul_const _))).congr_deriv ?_
  refine ofLp_injective 2 (Prod.ext ?_ ?_)
  · simp [gaugeDirection]
  · simp [gaugeDirection]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **Gauge orbits** are smooth paths of pairs of class `L²_1`. -/
private theorem exists_contDiff_orbit (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) (hξc : HasCompactSupport ξ)
    (hu : S.pairs.IsSmooth u) {K : S.pairs.jets} (hK : S.pairs.IsJet K.1 (gaugeDirection T ξ u)) :
    ∃ J : ℝ → S.pairs.jets, (∀ s, S.pairs.IsJet (J s).1 (orbit T ξ u s)) ∧ J 0 = 0 ∧
      HasDerivAt J K 0 := by
  have h0 (s : ℝ) (x : M) (hx : x ∉ tsupport ξ) : orbit T ξ u s x = 0 := by
    have h1 : ξ x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [orbit, MetricBundle.gradient_eq_zero_of_notMem_tsupport hx, h1]
    simp
  have hs := isSmoothFamily_orbit (T := T) hξ hu
  obtain ⟨J, hJ, hJv⟩ := MetricBundle.exists_contDiff_isJet hs hξc h0
  have hz : orbit T ξ u 0 = 0 := funext fun x => by simp [orbit]
  have h1 := MetricBundle.isJet_fderiv isOpen_univ (mem_univ (0 : ℝ))
    (hJ.differentiable (by simp) 0) (fun s _ => hJv s) hs 1
  have h2 : (fun x => fderiv ℝ (fun s => orbit T ξ u s x) 0 1) = gaugeDirection T ξ u :=
    funext fun x => (hasDerivAt_orbit (T := T) (ξ := ξ) (u := u) x).deriv
  have h3 : fderiv ℝ J 0 1 = K := Subtype.ext ((h2 ▸ h1).eq hK)
  exact ⟨J, hJv, Subtype.ext ((hz ▸ hJv 0).eq .zero),
    h3 ▸ (hJ.differentiable (by simp) 0).hasFDerivAt.hasDerivAt⟩

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] {P : Problem S.theory Λ Φ} {l : Λ}
  {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ} {K : S.pairs.jets}

/-- **Conditions** do not change in gauge directions. -/
theorem snd_linearization_gaugeDirection (hP : S.theory.IsCondition P.condition)
    (hu : S.theory.IsField u) (hL : P.IsLinearization (l, u) L) (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ)
    (hξc : HasCompactSupport ξ) (hK : S.pairs.IsJet K.1 (gaugeDirection T ξ u)) :
    (L (0, K)).2 = 0 := by
  obtain ⟨c, hc, hcu⟩ : ∃ c : Λ × S.pairs.jets → Φ, ContDiff ℝ 2 c ∧ ∀ l (J : S.pairs.jets) w,
    S.pairs.IsJet J.1 w → P.condition l (u + w) = c (l, J) := hP.exists_contDiff hu
  obtain ⟨J, hJ, hJ0, hJ'⟩ := exists_contDiff_orbit hξ hξc hu.1 hK
  have hd := (hc.differentiable (by simp) (l, 0)).hasFDerivAt
  have h1 : HasDerivAt (fun s => c (l, J s)) (fderiv ℝ c (l, 0) (0, K)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hJ0.symm ▸ hd) ((hasDerivAt_const _ l).prodMk hJ')
  have h2 (s : ℝ) : c (l, J s) = P.condition l u :=
    (hcu l (J s) _ (hJ s)).symm.trans
      (hP.eq_of_isGaugeEquivalent l hu (isGaugeEquivalent_orbit hξ s)).symm
  have h3 : HasDerivAt (fun s : ℝ => c ((l, 0) + s • (0, K))) (fderiv ℝ c (l, 0) (0, K)) 0 :=
    hd.hasLineDerivAt (0, K)
  have h4 (s : ℝ) : c ((l, 0) + s • (0, K)) =
      P.condition ((l, u) + s • ((0 : Λ), gaugeDirection T ξ u)).1
        ((l, u) + s • ((0 : Λ), gaugeDirection T ξ u)).2 := by
    have h5 : (l, 0) + s • (0, K) = (l + s • 0, s • K) := Prod.ext rfl (zero_add _)
    rw [h5]
    exact (hcu (l + s • 0) (s • K) _ (hK.smul s)).symm
  simp only [h2] at h1
  simp only [h4] at h3
  exact ((hL 0 K _ hK).2.unique h3).trans (h1.unique (hasDerivAt_const _ _))

namespace SpincBundle

variable {G : T.Stretch} {F : S.Family Λ} {c : Λ → (M → PairSpace) → Φ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The gauge directions for another metric. -/
theorem stretchPair_gaugeDirection (ξ : M → ℝ) (u : M → PairSpace) :
    stretchPair G (gaugeDirection T ξ u) = gaugeDirection (T.stretch G) ξ (stretchPair G u) := by
  funext x
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  have h1 (T : MetricFrame I M 4) (i : Fin 4) :
    (MetricBundle.trivial T ℝ).gradient ξ x i = frameDeriv T.frame i ξ x :=
      MetricBundle.deriv_trivial i ξ x
  show ∑ j, G.toFun x i j • (-(MetricBundle.trivial T ℝ).gradient ξ x j) =
    -(MetricBundle.trivial (T.stretch G) ℝ).gradient ξ x i
  simp only [h1, frameDeriv_stretch, smul_neg, Finset.sum_neg_distrib]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
/-- The derivative of the perturbations in the gauge directions. -/
theorem Family.hasDerivAt_term_gaugeDirection (P : S.Family Λ) (l : Λ) {ξ : M → ℝ}
    (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) (hu : S.pairs.IsSmooth u) (x : M) :
    HasDerivAt (fun s : ℝ => P.term l (u + s • gaugeDirection T ξ u) x)
      (toLp 2 (0, ξ x • phase Complex.I (P.term l u x).snd)) 0 := by
  refine ((HasDerivAt.fun_sum fun m _ => ((P.neckTerm m).hasDerivAt_term_gaugeDirection
    (P.neckTerm m).weight hξ hu x).const_smul (P.coefficient m l)).const_add
      (P.form l x)).congr_deriv ?_
  have h1 (p : PairSpace) : toLp 2 ((0 : PiLp 2 fun _ : Fin 4 => ℝ), ξ x • phase Complex.I p.snd) =
      ((WithLp.linearEquiv 2 ℝ ((PiLp 2 fun _ : Fin 4 => ℝ) × ℍ[ℝ])).symm.toLinearMap ∘ₗ
        LinearMap.inr ℝ _ ℍ[ℝ] ∘ₗ (ξ x • (phase Complex.I : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) ∘ₗ
          (sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).toLinearMap) p := rfl
  have h2 := h1 (P.form l x)
  rw [(P.isForm l x).2, map_zero, smul_zero, ← Prod.zero_eq_mk, toLp_zero] at h2
  simp only [h1, Family.term, map_add, map_sum, map_smul, ← h2, zero_add]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- The linearised equations over the metric of the parameter in gauge directions. -/
theorem Family.linearisation_gaugeDirection_add (hu : S.pairs.IsSmooth u)
    (h0 : (F.problem c).equation (l, u) = 0) (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) (x : M) :
    (S.stretch (F.metric l)).linearisation (stretchPair (F.metric l) u)
        (stretchPair (F.metric l) (gaugeDirection T ξ u)) x +
      toLp 2 (0, ξ x • phase Complex.I (F.term l u x).snd) =
        toLp 2 (toLp 2 (Fin.cons (‖(u x).snd‖ ^ 2 * ξ x -
          (MetricBundle.trivial (T.stretch (F.metric l)) ℝ).divergence
            ((MetricBundle.trivial (T.stretch (F.metric l)) ℝ).gradient ξ) x) 0), 0) := by
  rw [stretchPair_gaugeDirection, linearisation_gaugeDirection hξ.contMDiffAt
    ((S.isSmooth_stretchPair (F.metric l) hu).isSmoothAt x)]
  refine ofLp_injective 2 (Prod.ext (add_zero _) ?_)
  have h4 : ((S.stretch (F.metric l)).equation (stretchPair (F.metric l) u) x).snd +
      (F.term l u x).snd = 0 := congrArg WithLp.snd (congrFun h0 x)
  refine (smul_add (ξ x) _ _).symm.trans ?_
  rw [← map_add, h4, map_zero, smul_zero]

omit [SigmaCompactSpace M] [T2Space M] in
/-- **The linearised equations in gauge directions** at a solution. -/
theorem Family.coeFn_linearization_gaugeDirection (hu : S.pairs.IsSmooth u)
    (h0 : (F.problem c).equation (l, u) = 0) (hL : (F.problem c).IsLinearization (l, u) L)
    (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ) (hK : S.pairs.IsJet K.1 (gaugeDirection T ξ u)) :
    (L (0, K)).1 =ᵐ[T.volume] fun x => toLp 2 (toLp 2 (Fin.cons (‖(u x).snd‖ ^ 2 * ξ x -
      (MetricBundle.trivial (T.stretch (F.metric l)) ℝ).divergence
        ((MetricBundle.trivial (T.stretch (F.metric l)) ℝ).gradient ξ) x) 0), 0) := by
  filter_upwards [(hL 0 K _ hK).1] with x hx
  rw [← F.linearisation_gaugeDirection_add hu h0 hξ x]
  exact hx.unique (hasDerivAt_sliceEquation_zero (P := F.problem c) (z := (l, u)) hu hK.isSmooth
    (F.hasDerivAt_term_gaugeDirection l hξ hu x))

end SpincBundle

end FurtherProofs.MonopoleKnot
