/-
The operators along paths of constant data on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.PathTerms
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Kernel
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup

/-!
# The operators along reducible paths

Along a path of constant data on the boundary of the blow-up, the extended Hessians differ from the
free operator by a linear map of the value and one of the mean.  So they converge with the path, and
so do the complex linear operators from which a trajectory gets its sign.

## Main definitions

* `TorusCube.valueCoeff`, `TorusCube.meanCoeff`: the two linear maps.

## Main results

* `TorusCube.freeOperator_torus`: the free operator.
* `TorusCube.extendedHessian_cube`: the extended Hessian.
* `TorusCube.exists_haveOperators_cube`: the operators along a path.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields systemApply)

noncomputable section

namespace FurtherTheory.TorusCube

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
  (direction isLocalFrameOn_torus (torusFrame 0))}

/-- **The free operator** is the Dirac operator on the quaternions and minus it on the spinors. -/
theorem freeOperator_torus (v : FrameFields isLocalFrameOn_torus SpinorPair) (y : FlatTorus 3) :
    freeOperator hn v y = WithLp.toLp 2 (flatDirac (fun y => (v y).fst) y,
      -flatDirac (fun y => (v y).snd) y) := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field (FlatTorus 3)) :=
    ⟨contMDiff_const, contMDiff_const⟩
  have h1 := congrFun (coe_sliceOperator_zero hn h0 v) y
  have h2 : sliceTerm (torusFrame 0) 0 isLocalFrameOn_torus y (v y) = 0 := by
    have h3 (p : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : linearizationSymbol isLocalFrameOn_torus (torusFrame 0) y
        ((2 : ℝ) • 0) 0 (p, 0) = 0 := by
      refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) ?_)
      · simp [linearizationSymbol, linearizationSpinor, dirac, spinorDeriv, spinCoeff_torus,
          SeibergWitten.clifford, spinorSMul, direction_torus_eq, frameDeriv_fun_const]
      · simp [linearizationSymbol, linearizationForm, structureFunction_torusFrame, quadraticPolar,
          quadratic, spinorInner, SeibergWitten.clifford, spinorSMul_I_torus]
      · simp [linearizationSymbol, linearizationFunction, frameDivergence_torusFrame, spinorInner,
          spinorSMul_I_torus]
    exact (congrArg tripleValue (h3 _)).trans (map_zero _)
  have h3 : freeOperator hn v y = -∑ k, sliceSymbol k (frameDeriv torusFrame k (⇑v) y) := by
    refine congrArg Neg.neg (h1.trans ?_)
    rw [systemApply, h2, add_zero]
  have h4 (k : Fin 3) : sliceSymbol k (frameDeriv torusFrame k (⇑v) y) = WithLp.toLp 2
      (imQ (Pi.single k 1) * frameDeriv torusFrame k (fun y => (v y).fst) y,
        -(imQ (Pi.single k 1) * frameDeriv torusFrame k (fun y => (v y).snd) y)) := by
    have hv := v.contMDiff.mdifferentiableAt (x := y) (by simp)
    have h5 := frameDeriv_clm_apply torusFrame k (WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]) hv
    have h6 := frameDeriv_clm_apply torusFrame k (WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]) hv
    exact congrArg₂ (fun a b => WithLp.toLp 2 (imQ (Pi.single k 1) * a,
      -(imQ (Pi.single k 1) * b))) h5.symm h6.symm
  rw [h3]
  simp only [h4, Fin.sum_univ_three, flatDirac, ← WithLp.toLp_add, ← WithLp.toLp_neg,
    Prod.mk_add_mk, Prod.neg_mk, neg_neg, neg_add]

variable {ν m : Fin 3 → ℝ} {β : ℝ} {p : ℍ[ℝ]} {w : Extended (FlatTorus 3)}

/-- **The extended Hessian** at constant data on the boundary of the blow-up. -/
theorem extendedHessian_cube (hp : ‖p‖ = 1) (hw : IsSmoothExtended w) :
    extendedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (cubePoint m 0 p) w =
      (fun y => 1 / 2 * ∑ i, frameDeriv torusFrame i (fun z => w.2.1 z i) y -
          ⟪p * unitI, ∫ z, w.2.2 z ∂haar 3⟫,
        fun y => formDriftDeriv (fun _ => m) w.2.1 y + fun k => -2 * frameDeriv torusFrame k w.1 y,
        fun y => turnedDirac w.2.2 y - ⟪p, unitI * p * unitI⟫ • w.2.2 y +
          ((3 * ⟪p, unitI * p * unitI⟫ + ν ⬝ᵥ m + β) * ⟪p, ∫ z, w.2.2 z ∂haar 3⟫ -
            2 * ⟪∫ z, w.2.2 z ∂haar 3, unitI * p * unitI⟫) • p - w.1 y • (p * unitI)) := by
  obtain ⟨hξ, hb, hΦ⟩ := hw
  set P := ∫ z, w.2.2 z ∂haar 3 with hP
  set t := ⟪p, P⟫ with ht
  set L := ⟪p, unitI * p * unitI⟫ with hL
  have iΦ := integrable_of_continuous_torus hΦ.continuous
  have h1 : toTangent (torusFrame (d := 3)) (cubePoint m 0 p) w.2 =
      (w.2.1, t, fun y => w.2.2 y - t • p) := by
    have h2 : ∫ y, ⟪p, w.2.2 y⟫ ∂haar 3 = t := integral_inner iΦ p
    simp only [toTangent, frameVolume_torusFrame_eq_haar, cubePoint, h2]
  have hη : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => w.2.2 y - t • p := hΦ.sub contMDiff_const
  have h3 : ∫ y, w.2.2 y - t • p ∂haar 3 = P - t • p := by
    rw [integral_sub iΦ (integrable_const _)]
    simp [hP]
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have h4 : IsTangent (torusFrame (d := 3)) (cubePoint m 0 p)
      (w.2.1, t, fun y => w.2.2 y - t • p) := by
    refine ⟨⟨hb, hη⟩, ?_⟩
    rw [frameVolume_torusFrame_eq_haar]
    show ∫ y, ⟪p, w.2.2 y - t • p⟫ ∂haar 3 = 0
    rw [integral_inner (integrable_of_continuous_torus hη.continuous), h3, inner_sub_right,
      real_inner_smul_right, hpp, mul_one, sub_self]
  rw [extendedHessian]
  simp only [h1, hessian_cube (ν := ν) (β := β) (isConfiguration_cubePoint le_rfl hp) h4,
    blownGradient_cubePoint m 0 hp]
  have hr : turnedRate (cubePoint m 0 p).spinor = L := turnedRate_const p
  have hr' : turnedRateDeriv (cubePoint m 0 p).spinor (fun y => w.2.2 y - t • p) =
      2 * (⟪P, unitI * p * unitI⟫ - t * L) := by
    refine (turnedRateDeriv_const p hη).trans ?_
    rw [h3, inner_sub_left, real_inner_smul_left]
  have hT (y : FlatTorus 3) : turnedDirac (fun y => w.2.2 y - t • p) y =
      turnedDirac w.2.2 y - t • (unitI * p * unitI) := by
    rw [turnedDirac, flatDirac_sub_const hΦ, h3, turnedDirac, ← hP]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    abel
  refine Prod.ext (funext fun y => ?_) (Prod.ext (funext fun y => ?_) (funext fun y => ?_))
  · have h5 : ∫ z, ⟪-(p * unitI), w.2.2 z⟫ ∂haar 3 = -⟪p * unitI, P⟫ := by
      rw [integral_inner iΦ, inner_neg_left]
    simp only [gaugeFixing, cubePoint, spinorSMul_I_torus, frameVolume_torusFrame_eq_haar, h5, hp,
      frameDivergence_torusFrame, zero_mul, add_zero]
    ring
  · rfl
  · have hm : ∫ z, (cubePoint m 0 p).form z ∂haar 3 = m := by simp [cubePoint]
    simp only [hr, hr', hT, hm, Prod.snd_add, Prod.fst_add, Pi.add_apply]
    simp only [gaugeDirection, cubePoint, spinorSMul_I_torus, add_zero]
    module

/-- What the operator at the spinor `p` does to the values. -/
def valueCoeff (p : ℍ[ℝ]) : SpinorPair →L[ℝ] SpinorPair :=
  extendedValue.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap
    { toFun := fun x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] =>
        (0, x.2.1, x.2.2 * unitI - ⟪p, unitI * p * unitI⟫ • x.2.2 - x.1 • (p * unitI))
      map_add' := fun x x' => by
        refine Prod.ext (add_zero _).symm (Prod.ext rfl ?_)
        simp only [Prod.fst_add, Prod.snd_add, add_mul, smul_add, add_smul]
        abel
      map_smul' := fun c x => by
        refine Prod.ext (smul_zero _).symm (Prod.ext rfl ?_)
        simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, RingHom.id_apply, smul_eq_mul]
        module } ∘L extendedValue.symm.toContinuousLinearMap

variable (ν β) in
/-- What the operator at the form `m` and the spinor `p` does to the mean. -/
def meanCoeff (m : Fin 3 → ℝ) (p : ℍ[ℝ]) : SpinorPair →L[ℝ] SpinorPair :=
  extendedValue.toContinuousLinearMap ∘L LinearMap.toContinuousLinearMap
    { toFun := fun x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] =>
        (-⟪p * unitI, x.2.2⟫, fun k => (4 * m k - 1) * x.2.1 k,
          unitI * x.2.2 * unitI - x.2.2 * unitI +
            ((3 * ⟪p, unitI * p * unitI⟫ + ν ⬝ᵥ m + β) * ⟪p, x.2.2⟫ -
              2 * ⟪x.2.2, unitI * p * unitI⟫) • p)
      map_add' := fun x x' => by
        refine Prod.ext ?_ (Prod.ext (funext fun k => mul_add _ _ _) ?_)
        · simp only [Prod.fst_add, Prod.snd_add, inner_add_right, neg_add]
        · simp only [Prod.snd_add, add_mul, mul_add, inner_add_right, inner_add_left]
          module
      map_smul' := fun c x => by
        refine Prod.ext ?_ (Prod.ext (funext fun k => mul_left_comm _ _ _) ?_)
        · simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, RingHom.id_apply,
            smul_eq_mul, mul_neg]
        · simp only [Prod.smul_snd, smul_mul_assoc, mul_smul_comm, real_inner_smul_right,
            real_inner_smul_left, RingHom.id_apply]
          module } ∘L extendedValue.symm.toContinuousLinearMap

/-- The values of the first map. -/
theorem valueCoeff_apply (p : ℍ[ℝ]) (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    valueCoeff p (extendedValue x) = extendedValue
      (0, x.2.1, x.2.2 * unitI - ⟪p, unitI * p * unitI⟫ • x.2.2 - x.1 • (p * unitI)) := by
  simp [valueCoeff]

/-- The values of the second map. -/
theorem meanCoeff_apply (m : Fin 3 → ℝ) (p : ℍ[ℝ]) (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
    meanCoeff ν β m p (extendedValue x) = extendedValue
      (-⟪p * unitI, x.2.2⟫, fun k => (4 * m k - 1) * x.2.1 k,
        unitI * x.2.2 * unitI - x.2.2 * unitI +
          ((3 * ⟪p, unitI * p * unitI⟫ + ν ⬝ᵥ m + β) * ⟪p, x.2.2⟫ -
            2 * ⟪x.2.2, unitI * p * unitI⟫) • p) := by
  simp [meanCoeff]

attribute [local fun_prop] ContDiff.inner

/-- The first map is smooth in the spinor. -/
theorem contDiff_valueCoeff : ContDiff ℝ ∞ valueCoeff := by
  refine contDiff_clm_apply_iff.2 fun v => extendedValue.contDiff.comp ?_
  exact contDiff_const.prodMk (contDiff_const.prodMk (by fun_prop))

/-- The second map is smooth in the data. -/
theorem contDiff_meanCoeff : ContDiff ℝ ∞ fun x : (Fin 3 → ℝ) × ℍ[ℝ] => meanCoeff ν β x.1 x.2 := by
  refine contDiff_clm_apply_iff.2 fun v => extendedValue.contDiff.comp ?_
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · fun_prop
  · fun_prop
  · simp only [dotProduct]
    fun_prop

/-- The Dirac operator on the quaternions of a triple. -/
theorem flatDirac_fst_extendedSection (hw : IsSmoothExtended w) (y : FlatTorus 3) :
    flatDirac (fun y => (extendedSection w y).fst) y =
      (1 / 2 : ℝ) • ((∑ i, frameDeriv torusFrame i (fun z => w.2.1 z i) y : ℝ) : ℍ[ℝ]) -
        (1 / 2 : ℝ) • imQ (starCurvature isLocalFrameOn_torus (torusFrame 0) w.2.1 y +
          fun k => -2 * frameDeriv torusFrame k w.1 y) := by
  have h (i : Fin 3) : frameDeriv torusFrame i (fun y => (extendedSection w y).fst) y =
      (1 / 2 : ℝ) • imQ (fun k => frameDeriv torusFrame i (fun z => w.2.1 z k) y) -
        (frameDeriv torusFrame i w.1 y : ℝ) := by
    obtain ⟨hξ, hb, -⟩ := hw
    have h1 := (hb.prodMk_space hξ).mdifferentiableAt (x := y) (by simp)
    have h2 := frameDeriv_clm_apply torusFrame i ((1 / 2 : ℝ) • imQCLM ∘L .fst ℝ (Fin 3 → ℝ) ℝ -
      (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ]) ∘L .snd ℝ (Fin 3 → ℝ) ℝ) h1
    have h3 := frameDeriv_clm_apply torusFrame i (.snd ℝ (Fin 3 → ℝ) ℝ) h1
    have h4 := fun k => frameDeriv_clm_apply torusFrame i
      (.proj (R := ℝ) k ∘L .fst ℝ (Fin 3 → ℝ) ℝ) h1
    have hc (r : ℝ) : r • (1 : ℍ[ℝ]) = r := (Algebra.algebraMap_eq_smul_one r).symm
    refine Eq.trans (congrArg (frameDeriv torusFrame i · y) (funext fun y => ?_)) (h2.trans ?_)
    · exact congrArg (_ - ·) (hc _).symm
    · exact congrArg₂ (· - ·) (congrArg (fun v => (1 / 2 : ℝ) • imQ v) (funext fun k =>
        (h4 k).symm)) ((hc _).trans (congrArg _ h3.symm))
  simp only [flatDirac, h, Fin.sum_univ_three]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, starCurvature_torus] <;> ring

/-- The mean of the section of a triple. -/
theorem meanTerm_eq (hw : IsSmoothExtended w) {v : FrameFields isLocalFrameOn_torus SpinorPair}
    (hv : ⇑v = extendedSection w) : meanTerm isLocalFrameOn_torus v =
      constantSection isLocalFrameOn_torus (extendedValue
        (∫ y, w.1 y ∂haar 3, ∫ y, w.2.1 y ∂haar 3, ∫ y, w.2.2 y ∂haar 3)) := by
  have hi : Integrable (fun y => (w.1 y, w.2.1 y, w.2.2 y)) (haar 3) :=
    integrable_of_continuous_torus (hw.1.continuous.prodMk
      (hw.2.1.continuous.prodMk hw.2.2.continuous))
  rw [meanTerm_apply, frameVolume_torusFrame_eq_haar, hv]
  refine congrArg _ ((extendedValue.toContinuousLinearMap.integral_comp_comm hi).trans
    (congrArg extendedValue (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · exact ((ContinuousLinearMap.fst ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])).integral_comp_comm hi).symm
  · exact ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L
      .snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])).integral_comp_comm hi).symm
  · exact ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L
      .snd ℝ ℝ ((Fin 3 → ℝ) × ℍ[ℝ])).integral_comp_comm hi).symm

/-- **The operators of the points** of a path of constant data on the boundary. -/
theorem haveOperators_cube {m : EReal → Fin 3 → ℝ} {p : EReal → ℍ[ℝ]} (hp : ∀ a, ‖p a‖ = 1) :
    HaveOperators (cubePerturbation ν β) (fun a => cubePoint (m a) 0 (p a)) hn 0 fun a =>
      valueTerm isLocalFrameOn_torus (valueCoeff (p a)) +
        valueTerm isLocalFrameOn_torus (meanCoeff ν β (m a) (p a)) *
          meanTerm isLocalFrameOn_torus := fun a v => by
  set w := extendedSection.symm ⇑v with hw
  have hws : IsSmoothExtended w := isSmoothExtended_symm v.contMDiff
  have hv (y : FlatTorus 3) : v y = extendedValue (w.1 y, w.2.1 y, w.2.2 y) :=
    congrFun (extendedSection.apply_symm_apply ⇑v).symm y
  have hm := meanTerm_eq hws (v := v) (extendedSection.apply_symm_apply _).symm
  have h1 : deformedHessian isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) 0
      (cubePoint (m a) 0 (p a)) w = extendedHessian isLocalFrameOn_torus (torusFrame 0)
        (cubePerturbation ν β) (cubePoint (m a) 0 (p a)) w := by simp [deformedHessian]
  rw [h1, extendedHessian_cube (hp a) hws]
  funext y
  have h2 : (valueTerm isLocalFrameOn_torus (valueCoeff (p a)) +
      valueTerm isLocalFrameOn_torus (meanCoeff ν β (m a) (p a)) *
        meanTerm isLocalFrameOn_torus) v y = valueCoeff (p a) (v y) + meanCoeff ν β (m a) (p a)
          (extendedValue (∫ y, w.1 y ∂haar 3, ∫ y, w.2.1 y ∂haar 3, ∫ y, w.2.2 y ∂haar 3)) := by
    rw [LinearMap.add_apply, Module.End.mul_apply, hm]
    rfl
  rw [FrameFields.coe_sub, Pi.sub_apply, h2, freeOperator_torus, hv, valueCoeff_apply,
    meanCoeff_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · have h3 := flatDirac_fst_extendedSection hws y
    rw [show extendedSection w = ⇑v from extendedSection.apply_symm_apply _] at h3
    have e (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :
        (extendedValue x).ofLp.1 = (1 / 2 : ℝ) • imQ x.2.1 - (x.1 : ℍ[ℝ]) := rfl
    have hma : ∫ _ : FlatTorus 3, m a ∂haar 3 = m a := by simp
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub, Prod.fst_add, h3, extendedSection_eq,
      e, formDriftDeriv, hma, Quaternion.coe_sub, Quaternion.coe_mul, Quaternion.coe_mul_eq_smul]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  · have e (x : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) : (extendedValue x).ofLp.2 = x.2.2 := rfl
    have h3 : (fun y => (v y).snd) = w.2.2 := rfl
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Prod.snd_sub, Prod.snd_add, extendedSection_eq, e,
      turnedDirac, h3, sub_mul]
    module

/-- **The operators along a path** of constant data on the boundary, and the complex linear ones,
converge at both ends. -/
theorem exists_haveOperators_cube {hT : SpectralFlow.SolvableOperator (freeOperator hn)}
    {m : EReal → Fin 3 → ℝ} {p : EReal → ℍ[ℝ]} (hm : IsConverging m) (hp : IsConverging p)
    (h1 : ∀ a, ‖p a‖ = 1) : ∃ K ∈ convergingTerms hT, ∃ N ∈ convergingTerms hT,
      HaveOperators (cubePerturbation ν β) (fun a => cubePoint (m a) 0 (p a)) hn 0 K ∧
        HaveOperators (cubePerturbation ν β) (fun a => cubePoint (m a) 0 (p a)) hn 1 N := by
  have hu := contMDiff_torusFrame (d := 3) 0
  have hu0 := torusFrame_ne_zero (d := 3) 0
  have hmp : IsConverging fun a => (m a, p a) := by
    simpa using (hm.map (.inl ℝ (Fin 3 → ℝ) ℍ[ℝ])).add (hp.map (.inr ℝ (Fin 3 → ℝ) ℍ[ℝ]))
  have hK := valueTerm_add_mem_convergingTerms (hT := hT) hu hu0
    (isConverging_comp hp contDiff_valueCoeff)
    (isConverging_comp hmp (contDiff_meanCoeff (ν := ν) (β := β)))
  obtain ⟨N, hN, hN'⟩ := exists_haveOperators_one hu hu0 hK (haveOperators_cube (m := m) h1)
  exact ⟨_, hK, N, hN, haveOperators_cube h1, hN'⟩

end FurtherTheory.TorusCube
