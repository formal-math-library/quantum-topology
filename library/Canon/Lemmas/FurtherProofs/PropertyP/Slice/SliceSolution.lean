/-
Solutions of the perturbed equation of anti-self-duality in a slice for the gauge group.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coulomb
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LimitSolution

/-!
# Solutions in a slice

Let the smooth connection `A` solve the perturbed equation of anti-self-duality up to a small error,
and let `A₀` be a limit in `L²` of approximate solutions, close to `A` in `L²` and in `L⁴`.  Then a
weak gauge transformation carries `A₀` to the sum of `A` and a form of class `L²_1` with
`d_A^* b = 0` which solves the equation.  The bounds depend on the constants of three estimates at
`A` only.

## Main results

* `FurtherProofs.PropertyP.HasPerturbation.perturbationMap_eq`: the perturbation at weak
  transforms.
* `FurtherProofs.PropertyP.exists_deformationOperator_eq`: weak solutions of the deformation
  equation.
* `FurtherProofs.PropertyP.exists_sliceMap_eq`: solutions in the slice.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {A₀ A : Fin 4 → M → ℍ[ℝ]} {Q : Fin 3 → M → ℍ[ℝ]} {C : ℝ≥0}

/-- The transform of the value of the perturbation is square integrable up to that at `A`. -/
theorem HasPerturbation.memLp (hQ : HasPerturbation P A₀ Q) (ht : IsTwist e q) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) (hA : IsConnection I q A) {b : M → FormSpace} {u : M → ℍ[ℝ]}
    (hbu : IsWeakTransform he q A₀ A b u) :
    MemLp (selfDualForm fun i x => star (u x) * Q i x * u x - P.toFun A i x) 2 (frameVolume e) := by
  refine ⟨?_, (hQ.eLpNorm_sub_le ht hχ hA hbu).trans_lt
    (ENNReal.mul_lt_top (by finiteness) hbu.memLp.2)⟩
  obtain ⟨a, ha, -, haQ⟩ := hQ
  have hu := hbu.isWeakGauge.aestronglyMeasurable
  refine aestronglyMeasurable_form fun i => Fin.cases aestronglyMeasurable_const (fun i => ?_) i
  have h1 : AEStronglyMeasurable (Q i) (frameVolume e) := by
    have h2 := (P.contMDiff i (ha 0)).continuous.aestronglyMeasurable (μ := frameVolume e) |>.sub
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ).comp_memLp' (haQ.1 0)).1
    exact h2.congr (ae_of_all _ fun x => sub_sub_cancel _ _)
  exact (((conjugation.continuous.comp_aestronglyMeasurable hu).mul h1).mul hu).sub
    (P.contMDiff i hA).continuous.aestronglyMeasurable

/-- **The perturbation at a weak transform.** -/
theorem HasPerturbation.perturbationMap_eq (hQ : HasPerturbation P A₀ Q) (ht : IsTwist e q)
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hA : IsConnection I q A) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {b : M → FormSpace} {u : M → ℍ[ℝ]}
    (hbu : IsWeakTransform he q A₀ A b u) {J : TwistedJets (twistForm q) imaginaryForms he}
    (hJ : (fun x => (J.1.1 x).1) =ᵐ[frameVolume e] b) :
    (perturbationMap P hA hC ht hd J).1 =ᵐ[frameVolume e]
      selfDualForm fun i x => star (u x) * Q i x * u x - P.toFun A i x := by
  set μ := frameVolume e
  set T : M → FormSpace := selfDualForm fun i x => star (u x) * Q i x * u x - P.toFun A i x
  have hT : MemLp T 2 μ := hQ.memLp ht hχ hA hbu
  have key : ∀ K : TwistedJets (twistForm q) imaginaryForms he,
      ‖hT.toLp T - (perturbationMap P hA hC ht hd K).1‖ₑ ≤ 4 * P.majorant.bound *
        ‖jetValue he FormSpace J.1 - jetValue he FormSpace K.1‖ₑ := fun K => by
    refine hd.induction_on (p := fun K : TwistedJets (twistForm q) imaginaryForms he =>
      ‖hT.toLp T - (perturbationMap P hA hC ht hd K).1‖ₑ ≤
        4 * P.majorant.bound * ‖jetValue he FormSpace J.1 - jetValue he FormSpace K.1‖ₑ) K
      (isClosed_le ?_ ?_) fun w => ?_
    · have h1 : Continuous (perturbationMap P hA hC ht hd) := continuous_iff_continuousAt.2 fun K =>
        (hasFDerivAt_perturbationMap hA hC ht hd K).continuousAt
      exact (continuous_const.sub (continuous_subtype_val.comp h1)).enorm
    · exact (ENNReal.continuous_const_mul (by finiteness)).comp (continuous_const.sub
        ((jetValue he FormSpace).continuous.comp continuous_subtype_val)).enorm
    have hw := isSmoothJet_smoothJet w
    set K := smoothJet (twistForm q) imaginaryForms he w
    have hwK : jetValue he FormSpace K.1 =ᵐ[μ] w.1 := by
      filter_upwards [coeFn_jetValue he K.1, hw.ae_eq] with x h1 h2
      rw [h1, h2]
    have h1 : IsWeakTransform he q A₀ (A + components w.1) (fun x => b x - w.1 x) u :=
      ⟨hbu.memLp.sub ((Lp.memLp (jetValue he FormSpace K.1)).ae_eq hwK),
        ⟨fun x => Submodule.sub_mem _ (hbu.isCarried.mem x) (hw.isCarried.mem x), fun g x => by
          rw [hbu.isCarried.smul, hw.isCarried.smul, map_sub]⟩, by
        have h2 : (fun i x => (A + components w.1) i x + (b x - w.1 x) i) =
            fun i x => A i x + b x i := by
          funext i x
          show A i x + w.1 x i + (b x i - w.1 x i) = _
          abel
        rw [h2]
        exact hbu.isWeakGauge⟩
    have h2 := hQ.eLpNorm_sub_le ht hχ (hA.add hw.isConnection) h1
    rw [Lp.enorm_def, Lp.enorm_def]
    refine le_of_eq_of_le (eLpNorm_congr_ae ?_) (h2.trans_eq (congrArg _ (eLpNorm_congr_ae ?_)))
    · filter_upwards [Lp.coeFn_sub (hT.toLp T) (perturbationMap P hA hC ht hd K).1, hT.coeFn_toLp,
        coeFn_perturbationMap hA hC ht hd hw] with x h3 h4 h5
      rw [h3, Pi.sub_apply, h4, h5, variation, ← selfDualForm_sub]
      refine congrArg (WithLp.toLp 2) (congrArg _ (funext fun i => ?_))
      exact sub_sub_sub_cancel_right _ _ _
    · filter_upwards [Lp.coeFn_sub (jetValue he FormSpace J.1) (jetValue he FormSpace K.1), hwK, hJ,
        coeFn_jetValue he J.1] with x h3 h4 h5 h6
      rw [h3, Pi.sub_apply, h4, h6, h5]
  have h1 := key J
  rw [sub_self, enorm_zero, mul_zero, nonpos_iff_eq_zero, enorm_eq_zero, sub_eq_zero] at h1
  rw [← h1]
  exact hT.coeFn_toLp

/-- **Weak solutions of the deformation equation** are of class `L²_1`. -/
theorem exists_deformationOperator_eq (ht : IsTwist e q) {τ : M → ℝ} (hτ : IsExhaustion e τ) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {b g : M → FormSpace}
    (hb : MemLp b 2 (frameVolume e)) (hbc : IsCarried (twistForm q) imaginaryForms b)
    (hg : MemLp g 2 (frameVolume e)) (h : IsWeakSolution he deformationSymbol b fun x =>
      g x - deformationPotential he A x (b x)) :
    ∃ J : TwistedJets (twistForm q) imaginaryForms he, (fun x => (J.1.1 x).1) =ᵐ[frameVolume e] b ∧
      (deformationOperator ht hA hm J).1 =ᵐ[frameVolume e] g := by
  have hpb : MemLp (fun x => deformationPotential he A x (b x)) 2 (frameVolume e) := by
    refine (Lp.memLp (fieldMulL (frameVolume e) _ hm (hb.toLp b))).ae_eq ?_
    filter_upwards [coeFn_fieldMulL hm (hb.toLp b), hb.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  obtain ⟨J, hJ, hDJ⟩ := h.exists_jet hτ isDiracSymbol_deformationSymbol hN hb (hg.sub hpb)
  have hJ' : J ∈ twistedJets (twistForm q) imaginaryForms he :=
    (mem_twistedJets_iff ht ht.isIsometricAction_twistForm J).2 ⟨b, hJ, hbc⟩
  have hJb : (fun x => (J.1 x).1) =ᵐ[frameVolume e] b := by
    filter_upwards [coeFn_jetValue he J, hJ] with x h1 h2
    rw [← h1, h2]
  refine ⟨⟨J, hJ'⟩, hJb, ?_⟩
  filter_upwards [coeFn_deformationOperator ht hA hm ⟨J, hJ'⟩,
    coeFn_diracOperator_zero (γ := deformationSymbol) J, hDJ, hJb] with x h1 h2 h3 h4
  rw [h1, ← h2, h3, h4, sub_add_cancel]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
variable (P) in
/-- The difference of the curvatures in terms of the values of the perturbation. -/
theorem curvatureDifference_neg (Q : Fin 3 → M → ℍ[ℝ]) (A : Fin 4 → M → ℍ[ℝ]) (u : M → ℍ[ℝ]) :
    curvatureDifference he (-Q) A u =
      -(selfDualForm (fun i x => star (u x) * Q i x * u x - P.toFun A i x) +
        selfDualForm (selfDualCurvature he A + P.toFun A)) := by
  funext x
  ext i : 1
  refine Fin.cases (by simp [curvatureDifference, selfDualForm]) (fun i => ?_) i
  show star (u x) * -Q i x * u x - selfDualCurvature he A i x =
    -(star (u x) * Q i x * u x - P.toFun A i x + (selfDualCurvature he A i x + P.toFun A i x))
  noncomm_ring

theorem HasPerturbation.eLpNorm_curvatureDifference_le (hQ : HasPerturbation P A₀ Q)
    (ht : IsTwist e q) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hA : IsConnection I q A)
    {b : M → FormSpace} {u : M → ℍ[ℝ]} (hbu : IsWeakTransform he q A₀ A b u) {κ : ℝ≥0}
    (hκ : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤ κ) :
    eLpNorm (curvatureDifference he (-Q) A u) 2 (frameVolume e) ≤
      κ + (4 * P.majorant.bound : ℝ≥0) * eLpNorm b 2 (frameVolume e) := by
  have hF : ∀ i j, Continuous (curvature he A i j) := fun i j =>
    (contMDiff_curvature he (fun i => (hA i).1) i j).continuous
  have hS : Continuous (selfDualForm (selfDualCurvature he A + P.toFun A)) :=
    continuous_selfDualForm fun i => ((hF _ _).add (hF _ _)).add (P.contMDiff i hA).continuous
  rw [curvatureDifference_neg P, eLpNorm_neg, ENNReal.coe_mul, ENNReal.coe_ofNat,
    add_comm (κ : ℝ≥0∞)]
  exact (eLpNorm_add_le (hQ.memLp ht hχ hA hbu).1 hS.aestronglyMeasurable one_le_two).trans
    (add_le_add (hQ.eLpNorm_sub_le ht hχ hA hbu) hκ)

/-- **Solutions in the slice**: near `A` the transforms of a limit of approximate solutions contain
one in the slice through `A`, and it solves the equation. -/
theorem exists_sliceMap_eq (ht : IsTwist e q) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {τ : M → ℝ}
    (hτ : IsExhaustion e τ) {N₀ : ℝ} (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀)
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {C₀ : ℝ≥0} (hgap : HasGap (I := I) e q A C₀) {L : ℝ}
    (hL : ∀ i x, ‖selfDualCurvature he A i x‖ ≤ L) {K N ν κ δ ε : ℝ≥0}
    (hK : ∀ J : TwistedJets (twistForm q) imaginaryForms he,
      eLpNorm (fun x => (J.1.1 x).1) 4 (frameVolume e) ≤
        K * (‖deformationOperator ht hA hm J‖ₑ + ‖jetValue he FormSpace J.1‖ₑ))
    (hN : ∀ η ζ, IsCovariantJet he q A η ζ →
      eLpNorm η 2 (frameVolume e) ≤ C₀ * eLpNorm ζ 2 (frameVolume e) →
        eLpNorm (curvatureBracket he A η) 2 (frameVolume e) ≤
          N * eLpNorm ζ 2 (frameVolume e) + ν * eLpNorm ζ 4 (frameVolume e))
    (hκ : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤ κ)
    (hsmall : K * (κ + (4 * P.majorant.bound + N + 1) * ε + 2 * δ ^ 2 + 2 * ν * δ) < δ)
    (h : IsLimitSolution he P A₀) {b₀ : M → FormSpace} {u₀ : M → ℍ[ℝ]}
    (h₀ : IsWeakTransform he q A₀ A b₀ u₀) (h2 : eLpNorm b₀ 2 (frameVolume e) ≤ ε)
    (h4 : eLpNorm b₀ 4 (frameVolume e) ≤ δ) :
    ∃ (J : TwistedJets (twistForm q) imaginaryForms he) (b : M → FormSpace) (u : M → ℍ[ℝ]),
      (fun x => (J.1.1 x).1) =ᵐ[frameVolume e] b ∧ IsWeakTransform he q A₀ A b u ∧
      IsCoclosed e q A b ∧ eLpNorm b 2 (frameVolume e) ≤ eLpNorm b₀ 2 (frameVolume e) ∧
      eLpNorm b 4 (frameVolume e) < δ ∧
      ‖deformationOperator ht hA hm J‖ₑ ≤ κ + 4 * P.majorant.bound * ε + 2 * δ ^ 2 ∧
      (sliceMap P ht hA hm hC hd J).1 =ᵐ[frameVolume e]
        fun x => -selfDualForm (selfDualCurvature he A + P.toFun A) x := by
  set μ := frameVolume e
  obtain ⟨Q, hQ, hF⟩ := h.exists_hasPerturbation ht
  obtain ⟨b, u, hbu, hbc, hb2, hb4, hg, hw⟩ := exists_isWeakTransform_isCoclosed ht hA hgap hL hF
    (K := K) (N := N) (ν := ν) (κ := κ) (C₁ := 4 * P.majorant.bound) (δ := δ) (ε := ε)
    (fun b g hb hbc hg h => by
      obtain ⟨J, hJ, hDJ⟩ := exists_deformationOperator_eq ht hτ hN₀ hA hm hb hbc hg h
      have h5 : ‖deformationOperator ht hA hm J‖ₑ = eLpNorm g 2 μ :=
        (Lp.enorm_def (deformationOperator ht hA hm J).1).trans (eLpNorm_congr_ae hDJ)
      have h6 : ‖jetValue he FormSpace J.1‖ₑ = eLpNorm b 2 μ :=
        (Lp.enorm_def _).trans (eLpNorm_congr_ae ((coeFn_jetValue he J.1).trans hJ))
      rw [← eLpNorm_congr_ae hJ, ← h5, ← h6]
      exact hK J) hN
    (fun b u hbu _ _ => hQ.eLpNorm_curvatureDifference_le ht hχ hA hbu hκ) hsmall h₀ h2 h4
  obtain ⟨J, hJ, hDJ⟩ := exists_deformationOperator_eq ht hτ hN₀ hA hm hbu.memLp hbu.isCarried hg hw
  refine ⟨J, b, u, hJ, hbu, hbc, hb2, hb4, ?_, ?_⟩
  · have h5 := hQ.eLpNorm_curvatureDifference_le ht hχ hA hbu hκ
    obtain ⟨h6, h7⟩ := memLp_half_formBracket_self ⟨hbu.memLp.1, hb4.trans ENNReal.coe_lt_top⟩
    have h8 : MemLp (curvatureDifference he (-Q) A u) 2 μ := hbu.memLp_curvatureDifference hA hF
      (h5.trans_lt (by finiteness [hbu.memLp.2]))
    refine (Lp.enorm_def (deformationOperator ht hA hm J).1).trans_le
      ((eLpNorm_congr_ae hDJ).trans_le ((eLpNorm_sub_le h8.1 h6.1 one_le_two).trans ?_))
    refine add_le_add (h5.trans (add_le_add le_rfl ?_)) (h7.trans ?_)
    · exact mul_le_mul' (by simp) (hb2.trans h2)
    · exact mul_le_mul' le_rfl (pow_le_pow_left' hb4.le 2)
  set D := deformationOperator ht hA hm J
  set B := bracketMap hC ht J J
  set R := perturbationMap P hA hC ht hd J
  filter_upwards [Lp.coeFn_add (D.1 + (1 / 2 : ℝ) • B.1) R.1, Lp.coeFn_add D.1 ((1 / 2 : ℝ) • B.1),
    Lp.coeFn_smul (1 / 2 : ℝ) B.1, hDJ, coeFn_bracketMap hC ht J J,
    hQ.perturbationMap_eq ht hχ hA hC hd hbu hJ, hJ] with x h1 h2 h3 h4 h5 h6 h7
  refine h1.trans ?_
  rw [Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, h7, curvatureDifference_neg P,
    sub_add_cancel, Pi.neg_apply, Pi.add_apply, neg_add_rev, neg_add_cancel_right]

end FurtherProofs.PropertyP
