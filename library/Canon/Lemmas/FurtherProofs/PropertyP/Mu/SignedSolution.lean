/-
Solutions of perturbed equations and functions which are defined up to sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.EndCut
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Invariant
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.LineDerivative
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedTransform

/-!
# Solutions and signed fields

If a perturbation commutes with the transforms by a signed field, then these carry solutions to
solutions.  This is the case if the signed field has the values `1` and `-1` on the set where the
perturbation lies.

## Main definitions

* `FurtherProofs.PropertyP.Perturbation.LiesIn P O`: the perturbation lies in the set `O`.
* `FurtherProofs.PropertyP.Perturbation.CommutesWith P w`: the perturbation commutes with the
  transform by `w`.

## Main results

* `FurtherProofs.PropertyP.Perturbation.CommutesWith.deriv_eq`: the derivative commutes, too.
* `FurtherProofs.PropertyP.IsSignedField.isSolution`: transforms of solutions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P Q : Perturbation (I := I) e q}
  {A : Fin 4 → M → ℍ[ℝ]} {w : M → ℍ[ℝ]} {O : Set M}

namespace Perturbation

/-- The perturbation vanishes off the set `O`, and it only depends on the connection on `O`. -/
structure LiesIn (P : Perturbation (I := I) e q) (O : Set M) : Prop where
  hasDomain : P.HasDomain O
  support_subset : P.support ⊆ O

theorem liesIn_zero : (0 : Perturbation (I := I) e q).LiesIn O :=
  ⟨fun _ _ _ => rfl, empty_subset O⟩

theorem LiesIn.add (hP : P.LiesIn O) (hQ : Q.LiesIn O) : (P + Q).LiesIn O where
  hasDomain f h hfh := congrArg₂ (· + ·) (hP.hasDomain f h hfh) (hQ.hasDomain f h hfh)
  support_subset := union_subset hP.support_subset hQ.support_subset

theorem LiesIn.smul (c : ℝ) (hP : P.LiesIn O) : (c • P).LiesIn O where
  hasDomain f h hfh := funext fun x => congrArg (_ * ·) (congrFun (hP.hasDomain f h hfh) x)
  support_subset := hP.support_subset

/-- The perturbation commutes with the transform by the signed field `w`. -/
def CommutesWith (P : Perturbation (I := I) e q) (w : M → ℍ[ℝ]) : Prop :=
  ∀ ⦃A : Fin 4 → M → ℍ[ℝ]⦄, IsConnection I q A → ∀ (i : Fin 3) (x : M),
    P.toFun (signedTransform e w A) i x = (w x)⁻¹ * P.toFun A i x * w x

/-- Perturbations commute with gauge transformations. -/
theorem commutesWith_of_mem_gaugeGroup (hw : w ∈ gaugeGroup I q) : P.CommutesWith w :=
  fun A hA i x => by rw [signedTransform_of_mem_gaugeGroup hw, P.gaugeTransform i x hA hw]

end Perturbation

variable [T2Space M] [SigmaCompactSpace M] (hw : IsSignedField I q univ w) (ht : IsTwist e q)
  (he : IsLocalFrameOn I E ∞ e univ)
include hw ht he

/-- A perturbation does not see signed fields which are signs where it lies. -/
theorem Perturbation.LiesIn.commutesWith (hP : P.LiesIn O) (hO : IsOpen O)
    (hwO : ∀ x ∈ O, w x = 1 ∨ w x = -1) : P.CommutesWith w := fun A hA i x => by
  rw [P.toFun_congr hP.hasDomain hA (hw.isConnection ht he hA) fun x hx i =>
    signedTransform_eq_self ((hO.eventually_mem hx).mono hwO) A i]
  by_cases hx : x ∈ O
  · rcases hwO x hx with h | h <;> simp [h, inv_neg]
  · rw [P.eq_zero i fun h => hx (hP.support_subset h), mul_zero, zero_mul]

/-- Perturbations which commute with two signed fields commute with the product. -/
theorem Perturbation.CommutesWith.mul {w' : M → ℍ[ℝ]} (hP : P.CommutesWith w)
    (hP' : P.CommutesWith w') (hw' : IsSignedField I q univ w') : P.CommutesWith (w * w') :=
  fun A hA i x => by
    rw [hw.signedTransform_mul hw', hP' (hw.isConnection ht he hA), hP hA, Pi.mul_apply,
      mul_inv_rev]
    simp only [mul_assoc]

variable [BoundarylessManifold I M]

/-- **The derivative of the perturbation** commutes with the conjugation. -/
theorem Perturbation.CommutesWith.deriv_eq (hP : P.CommutesWith w) {a : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) (ha : IsConnection I q a) (i : Fin 3) (x : M) :
    P.deriv (signedTransform e w A) (fun k y => (w y)⁻¹ * a k y * w y) i x =
      (w x)⁻¹ * P.deriv A a i x * w x := by
  have := isOpenPosMeasure_frameVolume he
  have hb : IsConnection I q fun k y => (w y)⁻¹ * a k y * w y := by
    simpa using (hw.isDoubleGauge (e := e) A).inv.isConnection_conj ht.ne_zero ha
  have hB := hw.isConnection ht he hA
  have hs : ∀ t : ℝ, signedTransform e w A + t • (fun k y => (w y)⁻¹ * a k y * w y) =
      signedTransform e w (A + t • a) := fun t => by
    funext k y
    have h1 := signedTransform_sub (e := e) w (A + t • a) A k y
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    simp [add_comm]
  have hline : ∀ t : ℝ, IsConnection I q (A + t • a) := fun t j =>
    ⟨(hA j).1.add ((t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (ha j).1),
      fun y => by simp [(hA j).2.1 y, (ha j).2.1 y],
      (hA j).2.2.add ((ha j).2.2.smul (w := fun _ => t) fun _ _ => rfl)⟩
  obtain ⟨u, hu, hu1, hwu, -⟩ := hw.exists_eventuallyEq (e := e) x
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hwu
  have h1 : ∀ y ∈ O, ∀ v : ℍ[ℝ], (w y)⁻¹ * v * w y = (u y)⁻¹ * v * u y := fun y hy v => by
    rcases hO y hy with h | h <;> simp [h, inv_neg]
  rw [h1 x hxO]
  refine Measure.eqOn_open_of_ae_eq (μ := frameVolume e) (U := O) ?_ hOo
    (P.contMDiff_deriv i hB hb).continuous.continuousOn
    (((hu.continuous.inv₀ fun y => norm_ne_zero_iff.1 (by simp [hu1])).mul
      (P.contMDiff_deriv i hA ha).continuous).mul hu.continuous).continuousOn hxO
  filter_upwards [ae_restrict_of_ae (P.ae_hasDerivAt_line hA ha i),
    ae_restrict_of_ae (P.ae_hasDerivAt_line hB hb i), ae_restrict_mem hOo.measurableSet]
    with y h2 h3 hy
  simp only [hs, hP (hline _)] at h3
  exact (h3.unique ((h2.const_mul _).mul_const _)).trans (h1 y hy _)

/-- **Transforms of solutions.** -/
theorem IsSignedField.isSolution (hP : P.CommutesWith w) (hA : IsSolution he P A) :
    IsSolution he P (signedTransform e w A) where
  isConnection := hw.isConnection ht he hA.isConnection
  selfDualCurvature_add i x := by
    rw [hw.selfDualCurvature_signedTransform he fun i => (hA.isConnection i).1,
      hP hA.isConnection, ← add_mul, ← mul_add, hA.selfDualCurvature_add, mul_zero,
      zero_mul]
  integrable := by
    rw [hw.energyDensity_signedTransform he fun i => (hA.isConnection i).1]
    exact hA.integrable

omit [SigmaCompactSpace M] ht in
theorem IsSignedField.charge_signedTransform (hA : IsConnection I q A) :
    charge he (signedTransform e w A) = charge he A := by
  rw [charge, charge, hw.chargeDensity_signedTransform he fun i => (hA i).1]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] he in
/-- **Transforms have the same gap.** -/
theorem IsSignedField.hasGap {C : ℝ≥0} (h : HasGap (I := I) e q A C) :
    HasGap (I := I) e q (signedTransform e w A) C := fun φ hφ => by
  set ψ : M → ℍ[ℝ] := fun x => w x * φ x * (w x)⁻¹
  have hloc : ∀ x, ∃ u : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ y, ‖u y‖ = 1) ∧
      (∀ i, signedTransform e w A i x = gaugeTransform e u A i x) ∧
        ψ =ᶠ[𝓝 x] fun y => u y * φ y * (u y)⁻¹ := fun x => by
    obtain ⟨u, hu, hu1, hwu, h⟩ := hw.exists_eventuallyEq (e := e) x
    refine ⟨u, hu, hu1, fun i => (h A i).eq_of_nhds, ?_⟩
    filter_upwards [hwu] with y hy
    rcases hy with hy | hy <;> simp [ψ, hy, inv_neg]
  have hinv : ∀ {u : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u → (∀ y, ‖u y‖ = 1) → ∀ x,
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => u y * φ y * (u y)⁻¹) x := fun hu hu1 x =>
    contMDiffAt_mul (contMDiffAt_mul (hu x) (hφ.contMDiff x))
      (contMDiffAt_inv (hu x) (norm_ne_zero_iff.1 (by simp [hu1])))
  have hψ : IsTwistedTest I q ψ := by
    refine ⟨fun x => ?_, (hφ.hasCompactSupport.mul_left).mul_right, fun x => ?_, fun g x => ?_⟩
    · obtain ⟨u, hu, hu1, -, h⟩ := hloc x
      exact (hinv hu hu1 x).congr_of_eventuallyEq h
    · rw [re_mul_comm, inv_mul_cancel_left₀ (hw.ne_zero x), hφ.re_eq_zero]
    · rcases hw.smul g x with h | h <;>
        simp [ψ, h, hφ.isTwisted g x, inv_neg, mul_assoc, inv_mul_cancel_left₀ (ht.ne_zero g)]
  have h3 : eLpNorm (covForm e A ψ) 2 (frameVolume e) =
      eLpNorm (covForm e (signedTransform e w A) φ) 2 (frameVolume e) :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
      obtain ⟨u, hu, hu1, hA, h⟩ := hloc x
      have h0 : ∀ y, u y ≠ 0 := fun y => norm_ne_zero_iff.1 (by simp [hu1])
      have h4 : φ = fun y => (u y)⁻¹ * (u y * φ y * (u y)⁻¹) * u y := funext fun y => by
        simp [mul_assoc, h0 y]
      have h5 : ∀ i, covForm e (signedTransform e w A) φ x i = (u x)⁻¹ * covForm e A ψ x i * u x :=
        fun i => by
          have h6 : covForm e (signedTransform e w A) φ x i =
              covForm e (PropertyP.gaugeTransform e u A) φ x i := by
            rw [covForm_apply, covForm_apply, hA]
          have h7 : covForm e A ψ x i = covForm e A (fun y => u y * φ y * (u y)⁻¹) x i := by
            rw [covForm_apply, covForm_apply, frameDeriv_eq_of_eventuallyEq h, h.eq_of_nhds]
          rw [h6, h7]
          conv_lhs => rw [h4]
          exact covForm_gaugeTransform (hu.mdifferentiable (by simp) x) (h0 x)
            ((hinv hu hu1 x).mdifferentiableAt (by simp)) i
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      simp only [h5, norm_mul, norm_inv, hu1 x, inv_one, one_mul, mul_one])
  rw [← h3]
  refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le (h ψ hψ)
  simp [ψ, hw.norm_eq_one x]

end FurtherProofs.PropertyP
