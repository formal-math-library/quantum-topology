/-
Solutions near an approximate solution.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Newton
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Nearby

/-!
# Solutions near an approximate solution

Let the smooth connection `A` solve the perturbed equation of anti-self-duality up to a small error,
and let the linearised equation at `A` be an isomorphism.  Then there is exactly one solution
`A + w` with a small form `w` of class `L²_1` in the slice through `A`.  It is regular, and its sign
is that of the linearised equation at `A`.  The bounds depend on `A` only through the norm of the
inverse.

## Main definition

* `FurtherProofs.PropertyP.errorForm ht hA hF`: the error of the equation at `A`.

## Main results

* `FurtherProofs.PropertyP.exists_sliceMap_eq_neg_errorForm`: the small form.
* `FurtherProofs.PropertyP.IsSmoothJet.isSolution_add`: it gives a solution.
* `FurtherProofs.PropertyP.solutionSign_add`: its sign.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} (ht : IsTwist e q)
  (hA : IsConnection I q A)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
include hA in
/-- The curvature has imaginary values. -/
theorem IsConnection.re_curvature (i j : Fin 4) (x : M) : (curvature he A i j x).re = 0 := by
  have h1 : ∀ k l, (frameDeriv e k (A l) x).re = 0 := fun k l => by
    have h := frameDeriv_clm_apply e k realPart ((hA l).1.mdifferentiableAt (x := x) (by simp))
    simp only [realPart_apply, (hA l).2.1, frameDeriv_fun_const] at h
    exact h.symm
  have h2 : realPart (∑ k, structureFunction he i j k x • A k x) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, realPart_apply, (hA k).2.1, smul_zero]
  rw [realPart_apply] at h2
  simp only [curvature, extDeriv, Quaternion.re_add, Quaternion.re_sub, h1, h2, Ring.lie_def,
    re_mul_comm (A i x), sub_self, add_zero]

include hA in
/-- Small errors are square integrable. -/
theorem IsConnection.memLp_selfDualForm {κ : ℝ≥0}
    (hκ : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤ κ) :
    MemLp (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) := by
  have hF : ∀ i j, Continuous (curvature he A i j) := fun i j =>
    (contMDiff_curvature he (fun i => (hA i).1) i j).continuous
  exact ⟨(continuous_selfDualForm fun i => ((hF _ _).add (hF _ _)).add
    (P.contMDiff i hA).continuous).aestronglyMeasurable, hκ.trans_lt ENNReal.coe_lt_top⟩

/-- The error of the equation at the connection `A`. -/
def errorForm (hF : MemLp (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e)) :
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  ⟨hF.toLp, _, hF.coeFn_toLp, fun x i => Fin.cases rfl (fun i => by
    show (curvature he A _ _ x + curvature he A _ _ x + P.toFun A i x).re = 0
    rw [Quaternion.re_add, Quaternion.re_add, hA.re_curvature, hA.re_curvature,
      P.re_eq_zero i x hA, add_zero, add_zero]) i, fun g x => by
      ext i : 1
      refine Fin.cases (by simp [selfDualForm]) (fun i => ?_) i
      exact (((hA.isTwisted_curvature ht _ _).add (hA.isTwisted_curvature ht _ _)).add
        (P.isTwisted i hA)) g x⟩

theorem norm_errorForm_le
    (hF : MemLp (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e)) {κ : ℝ≥0}
    (hκ : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤ κ) :
    ‖errorForm ht hA hF‖ ≤ κ := by
  refine (Lp.norm_toLp _ hF).trans_le ?_
  exact ENNReal.toReal_le_coe_of_le_coe hκ

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) {C : ℝ≥0} (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) {c r : ℝ}
  {L : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

/-- **The small form in the slice**: near an approximate solution with an invertible linearised
equation there is exactly one. -/
theorem exists_sliceMap_eq_neg_errorForm (hL : sliceDeriv P ht hA hm hC hd 0 = L) (hc : 0 ≤ c)
    (hLc : ∀ w, ‖L.symm w‖ ≤ c * ‖w‖) (hsmall : 4 * (c * sliceBound P C * r) ≤ 1)
    (hF : MemLp (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e))
    (hFr : 2 * (c * ‖errorForm ht hA hF‖) ≤ r) :
    InjOn (sliceMap P ht hA hm hC hd) {J | ‖J‖ ≤ r} ∧
      ∃ J, ‖J‖ ≤ 2 * (c * ‖errorForm ht hA hF‖) ∧
        sliceMap P ht hA hm hC hd J = -errorForm ht hA hF := by
  set S := sliceMap P ht hA hm hC hd with hS
  set a := errorForm ht hA hF
  set b : ℝ := (sliceBound P C : ℝ)
  have hb : 0 ≤ b := NNReal.coe_nonneg _
  have hQ : ∀ J J', ‖S J - L J - (S J' - L J')‖ ≤ b * (‖J‖ + ‖J'‖) * ‖J - J'‖ := fun J J' => by
    have h := norm_remainder_sub_le hb (hasFDerivAt_sliceMap (P := P) ht hA hm hC hd)
      (norm_sliceDeriv_sub_le ht hA hm hC hd) J J'
    rwa [hL] at h
  have hS0 : S 0 = 0 := by
    simp [hS, sliceMap, perturbationMap_zero]
  refine ⟨fun J hJ J' hJ' h => ?_, ?_⟩
  · have h1 : J - J' = -L.symm (S J - L J - (S J' - L J')) := by
      rw [h, sub_sub_sub_cancel_left, ← map_sub, L.symm_apply_apply, neg_sub]
    have h2 : ‖J - J'‖ ≤ 1 / 2 * ‖J - J'‖ := by
      calc ‖J - J'‖ ≤ c * (b * (‖J‖ + ‖J'‖) * ‖J - J'‖) := by
            conv_lhs => rw [h1, norm_neg]
            exact (hLc _).trans (mul_le_mul_of_nonneg_left (hQ J J') hc)
        _ ≤ c * (b * (r + r) * ‖J - J'‖) := by
            gcongr
            · exact hJ
            · exact hJ'
        _ = 4 * (c * b * r) * (1 / 2 * ‖J - J'‖) := by ring
        _ ≤ 1 / 2 * ‖J - J'‖ := mul_le_of_le_one_left (by positivity) hsmall
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (J - J')]))
  · obtain ⟨J, hJ, h, -⟩ := exists_zero_of_remainder a L (Q := fun J => S J - L J) hc hLc hb
      (by simp [hS0]) (fun J J' _ _ => hQ J J') hsmall hFr
    refine ⟨J, hJ, ?_⟩
    rwa [add_assoc, add_sub_cancel, add_comm, ← eq_neg_iff_add_eq_zero] at h

variable {J : TwistedJets (twistForm q) imaginaryForms he} {w : M → FormSpace}
  (hw : IsSmoothJet J w)

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
include hw in
theorem IsSmoothJet.eLpNorm_two_le : eLpNorm w 2 (frameVolume e) ≤ ‖J‖ₑ := by
  refine le_of_le_of_eq (eLpNorm_mono_ae ?_) (Lp.enorm_def J.1.1).symm
  filter_upwards [hw.ae_eq] with x hx
  rw [hx]
  exact norm_fst_le (w x, fun i => frameDeriv e i w x)

include hw in
/-- Small forms which solve the equation in `L²` solve it. -/
theorem IsSmoothJet.sliceEquation_eq_zero
    (hF : MemLp (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e))
    (h : sliceMap P ht hA hm hC hd J = -errorForm ht hA hF) : sliceEquation he P A w = 0 := by
  have := isOpenPosMeasure_frameVolume he
  refine ((continuous_sliceEquation P hA hw.isConnection).ae_eq_iff_eq (frameVolume e)
    continuous_zero).1 ?_
  have h1 : (sliceMap P ht hA hm hC hd J).1 = -hF.toLp := congrArg Subtype.val h
  filter_upwards [coeFn_sliceMap (P := P) ht hA hm hC hd hw, hF.coeFn_toLp,
    Lp.coeFn_neg hF.toLp] with x h2 h3 h4
  rw [h1, h4, Pi.neg_apply, h3, sliceEquation_zero] at h2
  exact (sub_eq_iff_eq_add.1 h2.symm).trans (neg_add_cancel _)

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
include hA hw in
/-- **Solutions near an approximate solution.** -/
theorem IsSmoothJet.isSolution_add (hC : IsEmbedded he q C)
    (hE : Integrable (energyDensity he A) (frameVolume e))
    {N K : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hK : ∀ i x, ‖A i x‖ ≤ K)
    (h : sliceEquation he P A w = 0) : IsSolution he P (A + components w) :=
  ⟨hA.add hw.isConnection, fun i x => congrArg (fun a : FormSpace => a i.succ) (congrFun h x),
    hw.integrable_energyDensity_add hA hE hN hK hC⟩

/-- The linearised equation at nearby connections. -/
theorem norm_sliceDeriv_add_sub_le
    (hm' : MemLp (deformationPotential he (A + components w)) ∞ (frameVolume e)) :
    ‖sliceDeriv P ht (hA.add hw.isConnection) hm' hC hd 0 - sliceDeriv P ht hA hm hC hd 0‖ ≤
      sliceBound P C * ‖J‖ := by
  have h0 : (bracketMap hC ht : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] _).flip 0 = 0 :=
    map_zero _
  have h1 : ‖bracketMap hC ht J‖ ≤ 32 * C ^ 2 * ‖J‖ :=
    ((bracketMap hC ht).le_opNorm _).trans (by gcongr; exact norm_bracketMap_le hC ht)
  have h2 := norm_perturbationDeriv_sub_le (P := P) hA hC ht hd J 0
  rw [sub_zero] at h2
  rw [sliceDeriv, sliceDeriv, deformationOperator_add ht hA hC hw hm hm',
    perturbationDeriv_add ht hA hC hd hw, map_zero, h0, add_zero, smul_zero, add_zero,
    add_zero, add_assoc, add_sub_add_left_eq_sub, add_sub_assoc]
  refine (norm_add_le_of_le h1 h2).trans_eq ?_
  simp only [sliceBound, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]
  ring

include hd hC hw in
/-- **The sign of a nearby solution** is that of the linearised equation at `A`. -/
theorem solutionSign_add {τ : M → ℝ} (hτ : IsExhaustion e τ) {s : M → ℍ[ℝ]}
    (hs : IsComplexField he G s) (hP : P.HasCompactDomain)
    (hm' : MemLp (deformationPotential he (A + components w)) ∞ (frameVolume e))
    (hL : sliceDeriv P ht hA hm hC hd 0 = L) (hc : 0 < c) (hLc : ∀ w, ‖L.symm w‖ ≤ c * ‖w‖)
    (hJ : c * (sliceBound P C * ‖J‖) < 1) :
    IsRegularSolution he P (A + components w) ∧ solutionSign P (A + components w) ht hs =
      complexSign (leftJets ht hs) (leftLp q hs) (sliceDeriv P ht hA hm hC hd 0) := by
  have h1 : ∀ K, c⁻¹ * ‖K‖ ≤ ‖sliceDeriv P ht hA hm hC hd 0 K‖ := fun K => by
    rw [inv_mul_le_iff₀ hc, hL]
    simpa using hLc (L K)
  have h2 : ‖sliceDeriv P ht (hA.add hw.isConnection) hm' hC hd 0 -
      sliceDeriv P ht hA hm hC hd 0‖ < c⁻¹ := by
    rw [← one_div]
    exact (norm_sliceDeriv_add_sub_le ht hA hm hC hd hw hm').trans_lt ((lt_div_iff₀' hc).2 hJ)
  have h3 : (sliceDeriv P ht hA hm hC hd 0).IsInvertible := ⟨L, hL.symm⟩
  have h4 : IsRegularSolution he P (A + components w) :=
    (isRegularSolution_iff ht (hA.add hw.isConnection) hm' hC hd).2
      (isInvertible_of_norm_sub_lt h3 h1 h2)
  refine ⟨h4, (solutionSign_eq ht hs (hA.add hw.isConnection) hm' hC hd h4).trans ?_⟩
  exact complexSign_eq_of_norm_lt (leftJets_comp_self ht hs) (leftLp_comp_self q hs) h3
    (isAlmostComplex_sliceDeriv hA ht hC hd hP hτ hs hm 0)
    (isAlmostComplex_sliceDeriv (hA.add hw.isConnection) ht hC hd hP hτ hs hm' 0) h1 h2

end FurtherProofs.PropertyP
