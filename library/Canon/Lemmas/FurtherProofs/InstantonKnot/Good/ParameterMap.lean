/-
The equation of anti-self-duality with multiples of further terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Represents
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.SecondOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SingularZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.BracketComm

/-!
# Terms with coefficients

Multiples of finitely many terms are added to the perturbed equation of anti-self-duality near a
connection.  The coefficients are parameters of the equation on forms of class `L²_1`.  If the terms
are smooth, the coefficients with a small solution at which the linearised equation is not onto form
a meagre set.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.parameterMap P R`: the equation with coefficients.
* `FurtherProofs.InstantonKnot.Perturbation.IsSingularSet P R`: meagre sets which contain the
  coefficients of the singular solutions.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.represents_parameterMap`: the values at smooth forms.
* `FurtherProofs.InstantonKnot.Perturbation.exists_isSingularSet`: the coefficients of the
  singular solutions.
* `FurtherProofs.InstantonKnot.Perturbation.IsObstruction.eq_zero_of_denseRange`: there are no
  obstructions at regular solutions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace formBracket IsSobolevPiece)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F}
  {ι : Type*} [Fintype ι] {R : ι → Perturbation F} {A : M → FormSpace} {C : ℝ≥0}
  {q : ι → Lp (ImaginaryForm 4) 2 T.volume} {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
  (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)

variable (P R) in
/-- Sums with small multiples of terms have common bounds. -/
theorem exists_majorant_bound_le : ∃ D : ℝ≥0, ∃ Q : (ι → ℝ) → Perturbation F,
    ∀ c, (∀ A, (Q c).toFun A = P.toFun A + ∑ j, c j • (R j).toFun A) ∧
      (‖c‖ ≤ 1 → (Q c).majorant.bound ≤ D) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ D : ℝ≥0, ∃ Q : (ι → ℝ) → Perturbation F,
      ∀ c, (∀ A, (Q c).toFun A = P.toFun A + ∑ j ∈ s, c j • (R j).toFun A) ∧
        (‖c‖ ≤ 1 → (Q c).majorant.bound ≤ D) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, fun _ => P, fun c => ⟨fun A => by simp, fun _ => le_rfl⟩⟩
  | insert j s hj ih =>
    obtain ⟨D, Q, hQ⟩ := ih
    refine ⟨D + (1 + 1) * (R j).majorant.bound, fun c => Q c + c j • R j, fun c =>
      ⟨fun A => ?_, fun hc => add_le_add ((hQ c).2 hc) (mul_le_mul' (add_le_add le_rfl
        ((norm_le_pi_norm c j).trans hc)) le_rfl)⟩⟩
    rw [add_toFun, (hQ c).1, smul_toFun, Finset.sum_insert hj]
    abel

variable (P R q) in
/-- **The equation with multiples of the terms `R j`** near the connection `A`, on forms of class
`L²_1` and without the constant term.  The value of `R j` at `A` is `q j`. -/
def parameterMap (z : (ι → ℝ) × F.imaginaryForms.jets) : Lp (ImaginaryForm 4) 2 T.volume :=
  P.sliceMap hA hb hC z.2 + ∑ j, z.1 j • ((R j).jetMap hA hC z.2 + q j)

/-- **The values at smooth forms.** -/
theorem represents_parameterMap (hq : ∀ j, Represents (q j) ((R j).toFun A)) (c : ι → ℝ)
    (hJ : F.imaginaryForms.IsJet J.1 w) : Represents (P.parameterMap R q hA hb hC (c, J)) fun x =>
      F.deformation A (fun y => toForm (w y)) x +
        (1 / 2 : ℝ) • formBracket (toForm (w x)) (toForm (w x)) +
          (P.toFun (A + fun y => toForm (w y)) x - P.toFun A x) +
            ∑ j, c j • (R j).toFun (A + fun y => toForm (w y)) x := by
  have h1 : Represents (P.sliceMap hA hb hC J) fun x => F.deformation A (fun y => toForm (w y)) x +
      (1 / 2 : ℝ) • formBracket (toForm (w x)) (toForm (w x)) +
        (P.toFun (A + fun y => toForm (w y)) x - P.toFun A x) := toForm_sliceMap hA hb hC hJ
  have h2 (j : ι) : Represents ((R j).jetMap hA hC J)
      ((R j).toFun (A + fun y => toForm (w y)) - (R j).toFun A) := toForm_jetMap hA hC hJ
  refine (h1.add (.sum Finset.univ fun j => ((h2 j).add (hq j)).smul (c j))).mono fun x hx =>
    hx.trans ?_
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, sub_add_cancel]

theorem contDiff_parameterMap : ContDiff ℝ 1 (P.parameterMap R q hA hb hC) := by
  have h1 : ContDiff ℝ 1 fun z : (ι → ℝ) × F.imaginaryForms.jets => P.sliceMap hA hb hC z.2 :=
    ((contDiff_two_sliceMap hA hC hb).of_le one_le_two).comp contDiff_snd
  have h2 (j : ι) : ContDiff ℝ 1 fun z : (ι → ℝ) × F.imaginaryForms.jets =>
      (R j).jetMap hA hC z.2 :=
    ((contDiff_two_jetMap hA hC).of_le one_le_two).comp contDiff_snd
  exact h1.add (.sum fun j _ => ContDiff.fun_smul (by fun_prop) ((h2 j).add contDiff_const))

/-- The derivative for fixed coefficients. -/
theorem fderiv_parameterMap_comp_inr (z : (ι → ℝ) × F.imaginaryForms.jets) :
    fderiv ℝ (P.parameterMap R q hA hb hC) z ∘L .inr ℝ (ι → ℝ) F.imaginaryForms.jets =
      P.sliceDeriv hA hb hC z.2 + ∑ j, z.1 j • (R j).jetDeriv hA hC z.2 := by
  have h1 : HasFDerivAt (fun J => P.parameterMap R q hA hb hC (z.1, J))
      (fderiv ℝ (P.parameterMap R q hA hb hC) z ∘L .inr ℝ (ι → ℝ) F.imaginaryForms.jets) z.2 :=
    HasFDerivAt.comp (f := fun J => (z.1, J)) z.2 ((contDiff_parameterMap hA hb hC).differentiable
      one_ne_zero z).hasFDerivAt (hasFDerivAt_prodMk_right z.1 z.2)
  exact h1.unique ((hasFDerivAt_sliceMap hA hb hC z.2).add (HasFDerivAt.fun_sum fun j _ =>
    ((hasFDerivAt_jetMap hA hC z.2).add_const (q j)).const_smul (z.1 j)))

/-- The derivative at the connection. -/
theorem fderiv_parameterMap_zero : fderiv ℝ (P.parameterMap R q hA hb hC) 0 =
    (∑ j, (ContinuousLinearMap.proj (R := ℝ) j).smulRight (q j)).coprod
      (P.sliceDeriv hA hb hC 0) := by
  have h0 (Q : Perturbation F) : Q.jetMap hA hC 0 = 0 := by
    refine Lp.ext ?_
    filter_upwards [Q.toForm_jetMap hA hC (J := 0) .zero,
      Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2
    have h3 : (A + fun y => toForm ((0 : M → ImaginaryForm 4) y)) = A :=
      (congrArg (A + ·) (funext fun y => map_zero toForm)).trans (add_zero A)
    rw [h3, sub_self] at h1
    rw [h2]
    exact toForm.injective (h1.trans (map_zero _).symm)
  have h1 := fderiv_parameterMap_comp_inr (P := P) (R := R) (q := q) hA hb hC 0
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero] at h1
  have h2 : HasFDerivAt (fun c => P.parameterMap R q hA hb hC (c, 0))
      (fderiv ℝ (P.parameterMap R q hA hb hC) 0 ∘L .inl ℝ (ι → ℝ) F.imaginaryForms.jets) 0 :=
    HasFDerivAt.comp (f := fun c => (c, 0)) 0 ((contDiff_parameterMap hA hb hC).differentiable
      one_ne_zero 0).hasFDerivAt (hasFDerivAt_prodMk_left 0 0)
  have h3 : HasFDerivAt (fun c => P.parameterMap R q hA hb hC (c, 0))
      (∑ j, (ContinuousLinearMap.proj (R := ℝ) j).smulRight (q j)) 0 := by
    refine ((∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).smulRight
      (q j)).hasFDerivAt.const_add (P.sliceMap hA hb hC 0)).congr_of_eventuallyEq
        (.of_forall fun c => ?_)
    simp [parameterMap, h0]
  refine (ContinuousLinearMap.coprod_comp_inl_inr _).symm.trans ?_
  rw [h1, h2.unique h3]

variable (P R q) in
/-- The meagre set `Z` contains the coefficients of the solutions near the connection `A` at which
the linearised equation is not onto. -/
structure IsSingularSet (Z : Set (ι → ℝ)) : Prop where
  isMeagre : IsMeagre Z
  eventually_denseRange : ∀ᶠ z in 𝓝 (0 : (ι → ℝ) × F.imaginaryForms.jets),
    P.parameterMap R q hA hb hC z = 0 → z.1 ∉ Z →
      DenseRange (P.sliceDeriv hA hb hC z.2 + ∑ j, z.1 j • (R j).jetDeriv hA hC z.2)

/-- **The coefficients of the singular solutions** near a connection at which the linearised
equation is onto together with the terms. -/
theorem exists_isSingularSet [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    (hP : P.IsSmoothTerm) (hR : ∀ j, (R j).IsSmoothTerm) {τ : M → ℝ} (hτ : IsSecondExhaustion T τ)
    {N N' : ℝ} (hN : F.imaginaryForms.IsCurvatureBound N)
    (hN' : F.imaginaryForms.forms.IsCurvatureBound N') {D : ℝ≥0}
    (hD : IsSobolevPiece I T.frame univ D) {k : ℝ≥0} (hk : ∀ x, F.forms.orderSize 1 A x ≤ k)
    (hF : (P.sliceDeriv hA hb hC 0).IsFredholm) {r : ι → F.imaginaryValues.jets}
    (hr : ∀ j, F.imaginaryValues.jetValue (r j) = q j)
    (hs : ∀ y, ∃ J, ∃ c : ι → ℝ, P.sliceDeriv hA hb hC 0 J + ∑ j, c j • q j = y) :
    ∃ Z, P.IsSingularSet R q hA hb hC Z := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := hP.exists_contDiff_sliceMap hA hk hb hC hD
  choose Ψ hΨ hΨ' using fun j => (hR j).exists_contDiff hA hk hC
  have h1 := isRegularRestriction hτ hN hN' hA hk hb hC (hΦ.differentiable (by simp) 0) hΦ'
  have h2 : ContDiff ℝ ∞ fun z : (ι → ℝ) × F.imaginaryForms.secondJets =>
      Φ z.2 + ∑ j, z.1 j • (Ψ j z.2 + r j) :=
    (hΦ.comp contDiff_snd).add (.sum fun j _ => ContDiff.fun_smul (by fun_prop)
      (((hΨ j).comp contDiff_snd).add contDiff_const))
  have h3 := fderiv_parameterMap_zero (P := P) (R := R) (q := q) hA hb hC
  have h4 : fderiv ℝ (P.parameterMap R q hA hb hC) 0 = (F.imaginaryValues.jetValue ∘L
      ∑ j, (ContinuousLinearMap.proj (R := ℝ) j).smulRight (r j)).coprod
        (P.sliceDeriv hA hb hC 0) := by
    rw [h3]
    congr 1
    ext c
    simp [hr]
  obtain ⟨Z, hZ, hZ', h5⟩ := h1.exists_isClosed _
    (contDiff_parameterMap (P := P) (R := R) (q := q) hA hb hC) h2 (fun z => by
      simp only [parameterMap, map_add, map_sum, map_smul, hΦ', hΨ', hr]) h4 hF fun y => by
      obtain ⟨J, c, rfl⟩ := hs y
      refine ⟨(c, J), (congrArg (fun L => L (c, J)) h3).trans ?_⟩
      simp only [ContinuousLinearMap.coprod_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
      exact add_comm _ _
  simp only [fderiv_parameterMap_comp_inr] at h5
  exact ⟨Z, (hZ.isNowhereDense_iff.2 hZ').isMeagre, h5⟩

variable {c : ι → ℝ} {Q : Perturbation F} {ψ : M → FormSpace}

/-- The derivative at smooth forms. -/
private theorem represents_deriv {K : F.imaginaryForms.jets} {u : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) (hK : F.imaginaryForms.IsJet K.1 u) :
    Represents ((P.sliceDeriv hA hb hC J + ∑ j, c j • (R j).jetDeriv hA hC J) K) fun x =>
      F.deformation A (fun y => toForm (u y)) x + (1 / 2 : ℝ) •
        (formBracket (toForm (w x)) (toForm (u x)) + formBracket (toForm (u x)) (toForm (w x))) +
          P.deriv (A + fun y => toForm (w y)) (fun y => toForm (u y)) x +
            ∑ j, c j • (R j).deriv (A + fun y => toForm (w y)) (fun y => toForm (u y)) x := by
  have h1 {K K' : F.imaginaryForms.jets} {u u' : M → ImaginaryForm 4}
      (hK : F.imaginaryForms.IsJet K.1 u) (hK' : F.imaginaryForms.IsJet K'.1 u') :
      Represents (MetricBundle.jetProduct hC imaginaryBracket K K') fun x =>
        formBracket (toForm (u x)) (toForm (u' x)) := by
    filter_upwards [MetricBundle.coeFn_jetProduct hC imaginaryBracket K K', hK.fst_ae_eq,
      hK'.fst_ae_eq] with x h1 h2 h3
    rw [h1, toForm_imaginaryBracket, show F.imaginaryForms.jetValue K x = u x from h2,
      show F.imaginaryForms.jetValue K' x = u' x from h3]
  have h2 : Represents (F.deformationOperator hA hb K) (F.deformation A fun y => toForm (u y)) :=
    QuaternionBundle.toForm_deformationOperator hA hb hK
  have h3 (S : Perturbation F) : Represents (S.jetDeriv hA hC J K)
      (S.deriv (A + fun y => toForm (w y)) fun y => toForm (u y)) := S.toForm_jetDeriv hA hC hJ hK
  have h4 := ((h2.add (((h1 hJ hK).add (h1 hK hJ)).smul (1 / 2))).add (h3 P)).add
    (.sum Finset.univ fun j => (h3 (R j)).smul (c j))
  have h5 : (P.sliceDeriv hA hb hC J + ∑ j, c j • (R j).jetDeriv hA hC J) K =
      F.deformationOperator hA hb K + (1 / 2 : ℝ) •
        (MetricBundle.jetProduct hC imaginaryBracket J K +
          MetricBundle.jetProduct hC imaginaryBracket K J) + P.jetDeriv hA hC J K +
            ∑ j, c j • (R j).jetDeriv hA hC J K := by
    simp [sliceDeriv]
  rw [h5]
  refine h4.mono fun x hx => hx.trans ?_
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply]

/-- **There are no obstructions** at a regular solution, except for the direction of the gauge
group. -/
theorem IsObstruction.eq_zero_of_denseRange [BoundarylessManifold I M]
    (hJ : F.imaginaryForms.IsJet J.1 w)
    (hQ : ∀ a, F.IsConnection a → Q.deriv (A + fun y => toForm (w y)) a =
      P.deriv (A + fun y => toForm (w y)) a + ∑ j, c j • (R j).deriv (A + fun y => toForm (w y)) a)
    (hd : DenseRange (P.sliceDeriv hA hb hC J + ∑ j, c j • (R j).jetDeriv hA hC J))
    (hψ : Q.IsObstruction (A + fun y => toForm (w y)) ψ) (h0 : ∀ x, ψ x 0 = 0) : ψ = 0 := by
  have hψ2 : MemLp (fun x => imaginaryPart (ψ x)) 2 T.volume :=
    imaginaryPart.comp_memLp' hψ.memLp
  set p := hψ2.toLp _
  have hp : Represents p ψ := hψ2.coeFn_toLp.mono fun x hx => by
    rw [hx, toForm_imaginaryPart (hψ.re_eq_zero x)]
  set L := P.sliceDeriv hA hb hC J + ∑ j, c j • (R j).jetDeriv hA hC J
  have h1 (K : F.imaginaryForms.jets) : ⟪p, L K⟫ = 0 := by
    refine MetricBundle.jets_induction (P := fun K => ⟪p, L K⟫ = 0)
      (isClosed_eq (by fun_prop) continuous_const) (fun K u hu hK => ?_) K
    have ha := QuaternionBundle.isConnection_toForm (F := F) hK.isSmooth
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (hψ.integral_eq_zero ha (hu.comp_left (map_zero toForm)))
    filter_upwards [hp, represents_deriv (P := P) (R := R) (c := c) hA hb hC hJ hK] with x h2 h3
    rw [← toForm.inner_map_map, h2, h3, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [h0, inner_zero_left, inner_zero_left]
    · have h4 := PropertyP.formBracket_apply_succ_comm (toForm (u x)) (toForm (w x)) i
      rw [hQ _ ha, QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq]
      simp only [Pi.add_apply, map_add, add_apply, Finset.sum_apply, Pi.smul_apply, PiLp.add_apply,
        PiLp.smul_apply, h4]
      congr 1
      module
  have h2 : p = 0 := ext_inner_right ℝ fun y => by
    rw [inner_zero_left]
    exact hd.induction_on y (isClosed_eq (by fun_prop) continuous_const) h1
  have h3 : (fun x => ‖ψ x‖) =ᵐ[T.volume] fun _ => 0 := by
    filter_upwards [hp, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h3 h4
    rw [← h3, h2, h4, Pi.zero_apply, map_zero, norm_zero]
  exact funext fun x => norm_eq_zero.1 (congrFun ((hψ.isSmooth.continuous_norm.ae_eq_iff_eq
    T.volume continuous_const).1 h3) x)

end FurtherProofs.InstantonKnot.Perturbation
