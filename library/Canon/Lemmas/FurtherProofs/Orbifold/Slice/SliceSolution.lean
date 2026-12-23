/-
Solutions of the perturbed equation of anti-self-duality in a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.AdjointPair
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Coulomb
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Intertwining
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LimitSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalJetMap

/-!
# Solutions in a slice

Let `A` be a connection which nearly solves the perturbed equation of anti-self-duality, and let a
limit of approximate solutions have a weak transform close to `A`.  Then it has a weak transform
`A + w` with a smooth form `w` in the slice through `A`, and `A + w` is a solution.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_jet_of_isWeakSolution`: weak solutions of the
  deformation equations are of class `L²_1`.
* `FurtherProofs.Orbifold.Perturbation.IsTerm.isTerm_transform`: the term at a transform.
* `FurtherProofs.Orbifold.Perturbation.IsLimitSolution.exists_isSolution_add`: the solution in the
  slice.
-/

open scoped Quaternion ENNReal NNReal RealInnerProductSpace
open Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace formBracket formBracket_mem_imaginaryForms
  norm_formBracket_le selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm ae_mem_of_convergesInMean imaginary imaginaryPart imaginarySymbol
  isDiracSymbol_imaginarySymbol norm_imaginaryPart_le re_toForm toForm toForm_imaginaryPart
  toForm_imaginarySymbol valueSymbol valuesIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {A₀ A b g κ : M → FormSpace} {u : M → ℍ[ℝ]}

namespace QuaternionBundle

/-- Forms which are almost everywhere equal. -/
theorem IsWeakTransform.congr (h : F.IsWeakTransform A₀ A b u) (hb : b =ᵐ[T.volume] g)
    (hg : ∀ x i, (g x i).re = 0) : F.IsWeakTransform A₀ A g u := by
  refine ⟨h.memLp.ae_eq hb, hg, h.isWeakGauge.norm_eq_one, h.isWeakGauge.isLocalJet.congr .rfl ?_⟩
  filter_upwards [hb] with x hx
  rw [hx]

/-- Forms which are almost everywhere equal. -/
theorem IsCoclosed.congr (h : F.IsCoclosed A b) (hb : b =ᵐ[T.volume] g) : F.IsCoclosed A g :=
  fun φ hφ => by
    refine (integral_congr_ae ?_).trans (h φ hφ)
    filter_upwards [hb] with x hx
    rw [hx]

/-- Weak solutions with imaginary values. -/
private theorem isWeakSolution_imaginaryPart (hb : ∀ x i, (b x i).re = 0)
    (hw : F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) b g) :
    F.imaginaryValues.IsWeakSolution imaginarySymbol (fun x => imaginaryPart (b x))
      fun x => imaginaryPart (g x) := fun ψ hψ hc => by
  have hadj (p : FormSpace) (q : ImaginaryForm 4) : ⟪imaginaryPart p, q⟫ = ⟪p, toForm q⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right q p
  have h1 := hw (fun x => toForm (ψ x)) (isParallel_toForm_values.isSmooth hψ)
    (hc.comp_left (map_zero toForm))
  simp only [hadj]
  refine h1.trans (congrArg (fun f : M → ℝ => -∫ x, f x ∂T.volume) (funext fun x =>
    Finset.sum_congr rfl fun i _ => ?_))
  rw [← toForm.inner_map_map, toForm_imaginarySymbol, toForm_imaginaryPart (hb x)]
  exact congrArg _ (isParallel_toForm_values.deriv (hψ.isDiffAt x) i)

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- **The elliptic estimate** for weak solutions of the deformation equations. -/
theorem exists_jet_of_isWeakSolution {τ : M → ℝ} (hτ : T.IsExhaustion τ) {N R : ℝ≥0}
    (hN : F.imaginaryForms.IsCurvatureBound N) (hA : F.IsConnection A) (hR : ∀ x, ‖A x‖ ≤ R)
    (hb : MemLp b 2 T.volume) (hb0 : ∀ x i, (b x i).re = 0) (hg : MemLp g 2 T.volume)
    (hbg : F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) b fun x => g x - formBracket (A x) (b x)) :
    ∃ J : F.imaginaryForms.jets,
      (fun x => toForm (F.imaginaryForms.jetValue J x)) =ᵐ[T.volume] b ∧
      (∀ᵐ x ∂T.volume, ∑ i, valueSymbol ℍ[ℝ] i (toForm (F.imaginaryForms.jetGradient J x i)) =
        toForm (imaginaryPart (g x - formBracket (A x) (b x)))) ∧
      ‖J‖ₑ ≤ eLpNorm g 2 T.volume + (1 + 16 * N + 32 * R : ℝ≥0) * eLpNorm b 2 T.volume := by
  have hAb : eLpNorm (fun x => formBracket (A x) (b x)) 2 T.volume ≤
      (32 * R : ℝ≥0) * eLpNorm b 2 T.volume := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x =>
      NNReal.coe_le_coe.1 ((norm_formBracket_le _ _).trans ?_)) 2
    push_cast
    rw [mul_assoc]
    gcongr
    exact hR x
  have hAb2 : MemLp (fun x => formBracket (A x) (b x)) 2 T.volume :=
    ⟨formBracket.aestronglyMeasurable_comp₂ hA.1.stronglyMeasurable.aestronglyMeasurable hb.1,
      hAb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hb.2)⟩
  obtain ⟨J, hJ, hD⟩ := (isWeakSolution_imaginaryPart hb0 hbg).exists_jet
    isParallelSymbol_imaginarySymbol isDiracSymbol_imaginarySymbol hτ hN
      (imaginaryPart.comp_memLp' hb) (imaginaryPart.comp_memLp' (hg.sub hAb2))
  have hJ' := hJ ▸ (imaginaryPart.comp_memLp' hb).coeFn_toLp
  have hD' := hD ▸ (imaginaryPart.comp_memLp' (hg.sub hAb2)).coeFn_toLp
  refine ⟨J, ?_, ?_, ?_⟩
  · filter_upwards [hJ'] with x hx
    rw [hx]
    exact toForm_imaginaryPart (hb0 x)
  · filter_upwards [MetricBundle.coeFn_diracOperator_zero (γ := imaginarySymbol) J, hD']
      with x h1 h2
    refine Eq.trans ?_ (congrArg toForm (h1.symm.trans h2))
    simp only [map_sum, toForm_imaginarySymbol]
  · have h1 := isParallelSymbol_imaginarySymbol.norm_le_diracOperator
      isDiracSymbol_imaginarySymbol hN 0 J
    have h2 : ‖J‖ₑ ≤ ‖F.imaginaryForms.diracOperator imaginarySymbol 0 J‖ₑ +
        (1 + 16 * N : ℝ≥0) * ‖F.imaginaryForms.jetValue J‖ₑ := by
      rw [ContinuousLinearMap.opNorm_zero, add_zero] at h1
      simp only [← coe_nnnorm] at h1
      simp only [enorm_eq_nnnorm]
      norm_num at h1
      exact_mod_cast h1
    have h3 {f : M → FormSpace} (hf : MemLp f 2 T.volume) :
        ‖(imaginaryPart.comp_memLp' hf).toLp‖ₑ ≤ eLpNorm f 2 T.volume := by
      rw [Lp.enorm_toLp]
      exact eLpNorm_mono fun x => norm_imaginaryPart_le _
    rw [hJ, hD] at h2
    refine h2.trans ((add_le_add ((h3 (hg.sub hAb2)).trans ((eLpNorm_sub_le hg.1 hAb2.1
      one_le_two).trans (add_le_add le_rfl hAb))) (mul_le_mul' le_rfl (h3 hb))).trans_eq ?_)
    rw [add_assoc, ← add_mul, ← ENNReal.coe_add]
    congr 3
    ring

end QuaternionBundle

namespace Perturbation

variable [SigmaCompactSpace M]

/-- The term has imaginary values. -/
private theorem IsTerm.ae_re_eq_zero (hκ : P.IsTerm A κ) : ∀ᵐ x ∂T.volume, ∀ i, (κ x i).re = 0 := by
  obtain ⟨B, hB, -, h⟩ := hκ
  have h1 := (ae_restrict_iUnion_iff (compactCovering M) fun x => κ x ∈ valuesIn 4 imaginary).2
    fun n => ae_mem_of_convergesInMean two_ne_zero (h _ (isCompact_compactCovering M n))
      (Submodule.closed_of_finiteDimensional _) fun k x i => P.re_eq_zero x i (hB k)
  rwa [iUnion_compactCovering, Measure.restrict_univ] at h1

/-- The transform of the term is measurable. -/
private theorem IsTerm.aestronglyMeasurable (hκ : P.IsTerm A₀ κ) (hu : F.IsWeakTransform A₀ A b u) :
    AEStronglyMeasurable (fun x => (WithLp.toLp 2 fun i => star (u x) * κ x i * u x : FormSpace))
      T.volume := by
  obtain ⟨B, -, -, h⟩ := hκ
  have hum := hu.isWeakGauge.aestronglyMeasurable
  exact PropertyP.aestronglyMeasurable_form fun i =>
    ((PropertyP.conjugation.continuous.comp_aestronglyMeasurable hum).mul
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        (PropertyP.aestronglyMeasurable_of_restrict fun K hK => (h K hK).2.1.1))).mul hum

variable [I.Boundaryless] [T2Space M]

/-- **The term at a transform** is the transform of the term. -/
theorem IsTerm.isTerm_transform (hκ : P.IsTerm A₀ κ) {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ)
    (hA : F.IsConnection A) (hu : F.IsWeakTransform A₀ A b u) {J : F.imaginaryForms.jets}
    (hJ : (fun x => toForm (F.imaginaryForms.jetValue J x)) =ᵐ[T.volume] b) :
    P.IsTerm (A + b) fun x => WithLp.toLp 2 fun i => star (u x) * κ x i * u x := by
  obtain ⟨w, hw, -, hlim, -⟩ := F.imaginaryForms.exists_seq_convergesInMean J
  set c : ℕ → M → FormSpace := fun m x => toForm (w m x)
  have hcb : ConvergesInMean 2 T.volume c b :=
    (hlim.clm toForm.toContinuousLinearMap).congr (fun _ => .rfl) hJ
  have hc (m : ℕ) : F.IsConnection (A + c m) :=
    hA.add (QuaternionBundle.isConnection_toForm (hw m))
  have h1 (m : ℕ) : F.IsWeakTransform A₀ (A + c m) (b - c m) u := by
    refine ⟨hu.memLp.sub (hcb.1 m), fun x i => ?_, ?_⟩
    · rw [Pi.sub_apply, PiLp.sub_apply, Quaternion.re_sub, hu.re_eq_zero, zero_sub, neg_eq_zero]
      exact re_toForm _ i
    · simpa only [Pi.add_apply, Pi.sub_apply, add_add_sub_cancel] using hu.isWeakGauge
  have h2 (m : ℕ) := hκ.eLpNorm_sub_le P.intertwinesUpTo hχ (hc m) (h1 m)
  have h3 (K : Set M) (hK : IsCompact K) : MemLp
      (fun x => (WithLp.toLp 2 fun i => star (u x) * κ x i * u x : FormSpace)) 2
        (T.volume.restrict K) := by
    have hm := (hκ.aestronglyMeasurable hu).restrict (s := K)
    obtain ⟨B, -, -, h⟩ := hκ
    refine (h K hK).2.1.of_le hm (ae_of_all _ fun x => ?_)
    simp [PiLp.norm_eq_of_L2, hu.isWeakGauge.norm_eq_one]
  refine ⟨fun m => A + c m, hc, fun K hK => (ConvergesInMean.const (hA.1.isLocalJet.memLp hK)).add
    (hcb.convergesLocally K hK), fun K hK => ⟨fun m => (P.isSmooth (hc m)).isLocalJet.memLp hK,
      h3 K hK, ?_⟩⟩
  have h4 := ENNReal.Tendsto.const_mul hcb.2.2
    (Or.inr (by finiteness : (P.majorant.bound : ℝ≥0∞) ≠ ⊤))
  rw [mul_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le)
    fun m => ?_
  rw [eLpNorm_sub_comm, eLpNorm_sub_comm (c m)]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h2 m)

/-- **The solution near an approximate solution**: a limit of approximate solutions which is close
to `A` has a transform `A + w`, with a smooth form `w` in the slice, and `A + w` is a solution.  The
term of the perturbation is nearly equivariant with the constant `C₁`. -/
theorem IsLimitSolution.exists_isSolution_add_of_intertwinesUpTo (h : P.IsLimitSolution A₀)
    (hE : finrank ℝ E = 4) {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ}
    (hτ : T.IsExhaustion τ) {N₀ R C C₁ : ℝ≥0} (hN₀ : F.imaginaryForms.IsCurvatureBound N₀)
    (hA : F.IsConnection A) (hR : ∀ x, ‖A x‖ ≤ R) (hC : F.HasPrimitives A C) {L : ℝ}
    (hL : ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L) (hP : P.IntertwinesUpTo C₁) {K N ν θ δ ε : ℝ≥0}
    (hK : ∀ b g, MemLp b 2 T.volume → (∀ x i, (b x i).re = 0) → MemLp g 2 T.volume →
      F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) b (fun x => g x - formBracket (A x) (b x)) →
        eLpNorm b 4 T.volume ≤ K * (eLpNorm g 2 T.volume + eLpNorm b 2 T.volume))
    (hN : ∀ η ζ, F.IsCovariantJet A η ζ → eLpNorm η 2 T.volume ≤ C * eLpNorm ζ 2 T.volume →
      eLpNorm (F.curvatureBracket A η) 2 T.volume ≤
        N * eLpNorm ζ 2 T.volume + ν * eLpNorm ζ 4 T.volume)
    (hPA : eLpNorm (P.equation A) 2 T.volume ≤ θ)
    (hsmall : K * (θ + (C₁ + N + 1) * ε + 2 * δ ^ 2 + 2 * ν * δ) < δ)
    {b₀ : M → FormSpace} {u₀ : M → ℍ[ℝ]} (h₀ : F.IsWeakTransform A₀ A b₀ u₀)
    (h2 : eLpNorm b₀ 2 T.volume ≤ ε) (h4 : eLpNorm b₀ 4 T.volume ≤ δ) :
    ∃ (w : M → FormSpace) (u : M → ℍ[ℝ]), F.IsConnection w ∧ F.IsWeakTransform A₀ A w u ∧
      F.IsCoclosed A w ∧ F.IsSolution P.toFun (A + w) ∧
        eLpNorm w 2 T.volume ≤ eLpNorm b₀ 2 T.volume ∧ eLpNorm w 4 T.volume ≤ δ := by
  obtain ⟨κ, hκ, hΦ⟩ := h
  have hcurv (b : M → FormSpace) (u : M → ℍ[ℝ]) (hbu : F.IsWeakTransform A₀ A b u) :
      eLpNorm (F.curvatureDifference (-κ) A u) 2 T.volume ≤
        θ + C₁ * eLpNorm b 2 T.volume := by
    have h5 : F.curvatureDifference (-κ) A u = -((fun x => (WithLp.toLp 2 fun i =>
        star (u x) * κ x i * u x : FormSpace) - P.toFun A x) + P.equation A) := by
      funext x
      ext i : 1
      simp [QuaternionBundle.curvatureDifference, equation]
      abel
    have hPm := (P.isSmooth hA).stronglyMeasurable.aestronglyMeasurable (μ := T.volume)
    rw [h5, eLpNorm_neg, add_comm (θ : ℝ≥0∞)]
    exact (eLpNorm_add_le ((hκ.aestronglyMeasurable hbu).sub hPm)
      ((F.isSmooth_selfDualCurvature hA.1).stronglyMeasurable.aestronglyMeasurable.add hPm)
        one_le_two).trans (add_le_add (hκ.eLpNorm_sub_le hP hχ hA hbu) hPA)
  obtain ⟨b, u, hbu, hbc, hb2, hb4, hg, hw⟩ :=
    QuaternionBundle.exists_isWeakTransform_isCoclosed hA hC hL hΦ hK hN
      (fun b u hbu _ _ => hcurv b u hbu) hsmall h₀ h2 h4
  obtain ⟨J, hJ, hD, -⟩ :=
    QuaternionBundle.exists_jet_of_isWeakSolution hτ hN₀ hA hR hbu.memLp hbu.re_eq_zero hg hw
  have hterm := hκ.isTerm_transform hχ hA hbu hJ
  have hloc := (IsParallel.isLocalJet (L := (toForm (n := 4)).toContinuousLinearMap)
    QuaternionBundle.isParallel_toForm (MetricBundle.isLocalJet_jet J)).congr hJ .rfl
  obtain ⟨w, hw, hbw, hsol⟩ := QuaternionBundle.exists_isConnection_of_isTerm hE hA hloc hterm
    (h := -selfDualForm (F.selfDualCurvature A)) (F.isSmooth_selfDualCurvature hA.1).neg (by
      filter_upwards [hD, hterm.ae_re_eq_zero] with x hx hκx
      have h5 : F.curvatureDifference (-κ) A u x =
          -(WithLp.toLp 2 fun i => star (u x) * κ x i * u x) -
            selfDualForm (F.selfDualCurvature A) x := by
        ext i : 1
        simp [QuaternionBundle.curvatureDifference]
      have h6 (i : Fin 4) : (selfDualForm (F.selfDualCurvature A) x i).re = 0 := by
        refine Fin.cases rfl (fun i => ?_) i
        simp [selfDualForm, QuaternionBundle.selfDualCurvature, PropertyP.selfDual,
          QuaternionBundle.re_curvature hA.2 (hA.1.isDiffAt x)]
      rw [h5, toForm_imaginaryPart fun i => ?_] at hx
      · refine (congrArg (· + _ + _ + _) hx).trans ?_
        rw [Pi.neg_apply]
        abel
      · have h7 := formBracket_mem_imaginaryForms
        simp only [PropertyP.mem_imaginaryForms] at h7
        simp [h6, h7, hκx i])
  refine ⟨w, u, hw, hbu.congr hbw hw.2, hbc.congr hbw, ⟨hA.add hw, fun i x => ?_⟩,
    (eLpNorm_congr_ae hbw).symm.trans_le hb2, (eLpNorm_congr_ae hbw).symm.trans_le hb4.le⟩
  have h5 := congrArg (fun v : FormSpace => v i.succ) (hsol x)
  refine (congrArg (· + _) (QuaternionBundle.selfDualCurvature_add (hA.1.isDiffAt x)
    (hw.1.isDiffAt x) i)).trans ?_
  refine Eq.trans ?_ ((congrArg (F.selfDualCurvature A i x + ·) h5).trans (add_neg_cancel _))
  simp only [PiLp.add_apply, PiLp.smul_apply, add_assoc]

/-- **The solution near an approximate solution**: a limit of approximate solutions which is close
to `A` has a transform `A + w`, with a smooth form `w` in the slice, and `A + w` is a solution. -/
theorem IsLimitSolution.exists_isSolution_add (h : P.IsLimitSolution A₀) (hE : finrank ℝ E = 4)
    {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ} (hτ : T.IsExhaustion τ) {N₀ R : ℝ≥0}
    (hN₀ : F.imaginaryForms.IsCurvatureBound N₀) (hA : F.IsConnection A) (hR : ∀ x, ‖A x‖ ≤ R)
    {C : ℝ≥0} (hgap : F.HasGap A C) {L : ℝ} (hL : ∀ i x, ‖F.selfDualCurvature A i x‖ ≤ L)
    {K N ν θ δ ε : ℝ≥0}
    (hK : ∀ b g, MemLp b 2 T.volume → (∀ x i, (b x i).re = 0) → MemLp g 2 T.volume →
      F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) b (fun x => g x - formBracket (A x) (b x)) →
        eLpNorm b 4 T.volume ≤ K * (eLpNorm g 2 T.volume + eLpNorm b 2 T.volume))
    (hN : ∀ η ζ, F.IsCovariantJet A η ζ → eLpNorm η 2 T.volume ≤ C * eLpNorm ζ 2 T.volume →
      eLpNorm (F.curvatureBracket A η) 2 T.volume ≤
        N * eLpNorm ζ 2 T.volume + ν * eLpNorm ζ 4 T.volume)
    (hPA : eLpNorm (P.equation A) 2 T.volume ≤ θ)
    (hsmall : K * (θ + (P.majorant.bound + N + 1) * ε + 2 * δ ^ 2 + 2 * ν * δ) < δ)
    {b₀ : M → FormSpace} {u₀ : M → ℍ[ℝ]} (h₀ : F.IsWeakTransform A₀ A b₀ u₀)
    (h2 : eLpNorm b₀ 2 T.volume ≤ ε) (h4 : eLpNorm b₀ 4 T.volume ≤ δ) :
    ∃ (w : M → FormSpace) (u : M → ℍ[ℝ]), F.IsConnection w ∧ F.IsWeakTransform A₀ A w u ∧
      F.IsCoclosed A w ∧ F.IsSolution P.toFun (A + w) ∧
        eLpNorm w 2 T.volume ≤ eLpNorm b₀ 2 T.volume ∧ eLpNorm w 4 T.volume ≤ δ :=
  h.exists_isSolution_add_of_intertwinesUpTo hE hχ hτ hN₀ hA hR hgap.hasPrimitives hL
    P.intertwinesUpTo hK hN hPA hsmall h₀ h2 h4

end Perturbation

end FurtherProofs.Orbifold
