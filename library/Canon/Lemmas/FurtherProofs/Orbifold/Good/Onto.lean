/-
Linearised equations of anti-self-duality over an orbifold which are onto together with some terms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.KernelFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.BracketComm

/-!
# Equations which are onto together with further terms

The linearised equation of anti-self-duality at a connection over an orbifold is onto together with
further perturbations, if no square-integrable form is orthogonal to its range and to them.

## Main definition

* `FurtherProofs.Orbifold.Perturbation.IsOntoWith P 𝓢 A`: the linearised equation at `A` is onto
  together with the terms in `𝓢`.

## Main results

* `FurtherProofs.Orbifold.Perturbation.represents_sliceDeriv`: the linearised equation.
* `FurtherProofs.Orbifold.Perturbation.IsOntoWith.of_isGaugeEquivalent`: gauge transforms.
* `FurtherProofs.Orbifold.Perturbation.isOntoWith_empty_of_denseRange`: solutions nearby.
-/

open scoped Quaternion NNReal RealInnerProductSpace
open MeasureTheory
open FurtherProofs.PropertyP (FormSpace formBracket formBracket_apply_succ_comm
  norm_twistForm_apply twistForm twistForm_apply)
open FurtherProofs.InstantonKnot (ImaginaryForm Represents conjugate imaginaryBracket toForm
  toForm_conjugate toForm_imaginaryBracket)

noncomputable section

namespace FurtherProofs.Orbifold.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {P Q : Perturbation F}
  {𝓢 : Set (Perturbation F)} {A B : M → FormSpace} {C : ℝ≥0}

omit [I.Boundaryless] in
/-- The linearised equation near a connection, at smooth forms. -/
theorem represents_sliceDeriv (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hC : F.imaginaryForms.IsEmbedded C) {J K : F.imaginaryForms.jets} {w u : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) (hK : F.imaginaryForms.IsJet K.1 u) :
    Represents (P.sliceDeriv hA hb hC J K) fun x =>
      F.deformation A (fun y => toForm (u y)) x + (1 / 2 : ℝ) •
        (formBracket (toForm (w x)) (toForm (u x)) + formBracket (toForm (u x)) (toForm (w x))) +
          P.deriv (A + fun y => toForm (w y)) (fun y => toForm (u y)) x := by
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
  have h3 : Represents (P.jetDeriv hA hC J K)
      (P.deriv (A + fun y => toForm (w y)) fun y => toForm (u y)) := P.toForm_jetDeriv hA hC hJ hK
  have h5 : P.sliceDeriv hA hb hC J K = F.deformationOperator hA hb K + (1 / 2 : ℝ) •
      (MetricBundle.jetProduct hC imaginaryBracket J K +
        MetricBundle.jetProduct hC imaginaryBracket K J) + P.jetDeriv hA hC J K := by
    simp [sliceDeriv]
  rw [h5]
  exact (h2.add (((h1 hJ hK).add (h1 hK hJ)).smul (1 / 2))).add h3

omit [I.Boundaryless] in
/-- **The equation determines its derivative.** -/
theorem ae_deriv_eq (h : ∀ B, F.IsConnection B → P.toFun B = Q.toFun B) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (h2 : eLpNorm B 2 T.volume ≠ ⊤) :
    ∀ᵐ x ∂T.volume, P.deriv A B x = Q.deriv A B x := by
  filter_upwards [ae_majorant_ne_top (P := P) hB.1 h2, ae_majorant_ne_top (P := Q) hB.1 h2] with
    x hx hx'
  refine (hasDerivAt_toFun hA hB x hx).unique ?_
  simpa only [h _ (hA.add (hB.const_smul _))] using hasDerivAt_toFun hA hB x hx'

variable (P 𝓢 A) in
/-- **The linearised equation at `A` is onto together with the terms in `𝓢`**: no square-integrable
form is orthogonal to its range and to these terms. -/
def IsOntoWith : Prop :=
  ∀ (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (p : Lp (ImaginaryForm 4) 2 T.volume),
    (∀ J, ⟪p, P.sliceDeriv hA hb hC 0 J⟫ = 0) →
      (∀ R ∈ 𝓢, ∫ x, ⟪toForm (p x), R.toFun A x⟫ ∂T.volume = 0) → p = 0

/-- Products with the values of a perturbation do not change under gauge transformations. -/
private theorem inner_toFun_gaugeTransform {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup)
    (hA : F.IsConnection A) {R : Perturbation F} {v : ImaginaryForm 4} {x : M} :
    ⟪toForm (conjugate (fun y => (u y)⁻¹) x v), R.toFun (F.gaugeTransform u A) x⟫ =
      ⟪toForm v, R.toFun A x⟫ := by
  have h1 : R.toFun (F.gaugeTransform u A) x = twistForm (fun y => (u y)⁻¹) x (R.toFun A x) :=
    PiLp.ext fun i => by rw [R.toFun_gaugeTransform hA hu, twistForm_apply, inv_inv]
  rw [h1, toForm_conjugate]
  exact LinearIsometry.inner_map_map (⟨(twistForm (fun y => (u y)⁻¹) x).toLinearMap, fun a =>
    norm_twistForm_apply (by rw [norm_inv, hu.2, inv_one]) a⟩ : FormSpace →ₗᵢ[ℝ] FormSpace) _ _

variable [T2Space M]

/-- **The equation determines** where it is onto together with some terms. -/
theorem IsOntoWith.congr {𝓣 : Set (Perturbation F)} (h : P.IsOntoWith 𝓢 A)
    (hPQ : ∀ B, F.IsConnection B → P.toFun B = Q.toFun B)
    (h𝓢 : ∀ R ∈ 𝓢, ∃ R' ∈ 𝓣, R'.toFun A = R.toFun A) : Q.IsOntoWith 𝓣 A := by
  intro hA hb C hC p hp h𝓣
  refine h hA hb hC p (fun J => ?_) fun R hR => ?_
  · refine MetricBundle.jets_induction (P := fun J => ⟪p, P.sliceDeriv hA hb hC 0 J⟫ = 0)
      (isClosed_eq (by fun_prop) continuous_const) (fun J u hu hJ => ?_) J
    have ha := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
    have h0 : (A + fun y => toForm ((0 : M → ImaginaryForm 4) y)) = A :=
      (congrArg (A + ·) (funext fun _ => map_zero toForm)).trans (add_zero A)
    rw [← hp J]
    refine congrArg _ ((represents_sliceDeriv hA hb hC (J := 0) (w := 0) .zero hJ).eq ?_)
    filter_upwards [represents_sliceDeriv (P := Q) hA hb hC (J := 0) (w := 0) .zero hJ,
      ae_deriv_eq hPQ hA ha (ha.1.memLp 2 (hu.comp_left (map_zero toForm))).2.ne] with x h1 h2
    rw [h1, h0, h2]
  · obtain ⟨R', hR', h1⟩ := h𝓢 R hR
    rw [← h1, h𝓣 R' hR']

/-- **Gauge transforms.** -/
theorem IsOntoWith.of_isGaugeEquivalent (h : P.IsOntoWith 𝓢 A) (hA : F.theory.IsField A)
    (hB : F.theory.IsField B) (hAB : F.IsGaugeEquivalent A B) : P.IsOntoWith 𝓢 B := by
  intro hB1 hB2 C hC p hp h𝓢
  obtain ⟨g, rfl⟩ := QuaternionBundle.exists_boundedGaugeGroup hA hB hAB
  obtain ⟨L, hL⟩ := (P.family Unit).exists_isLinearization
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (z := ((), A)) hA hC
  have h1 := hL.gaugeTransform ((P.family Unit).isGaugeInvariant_problem
    (F.theory.isCondition_of_subsingleton fun _ _ => ())) hA g⁻¹
  have h2 : (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 := funext fun x => inv_inv _
  rw [h2] at h1
  set Φ := QuaternionBundle.conjugateLp (T := T) (g⁻¹).1
  have h3 (J : F.imaginaryForms.jets) : Φ (P.sliceDeriv hA.1 hA.2 hC 0 J) =
      P.sliceDeriv hB1 hB2 hC 0 (QuaternionBundle.conjugateJets g⁻¹ J) := by
    refine Eq.trans ?_ (congrArg Prod.fst
      (linearization_apply h1 hB1 hB2 hC ((), QuaternionBundle.conjugateJets g⁻¹ J)))
    show Φ _ = Φ (L ((), (QuaternionBundle.conjugateJets g⁻¹).symm
      (QuaternionBundle.conjugateJets g⁻¹ J))).1
    have h4 := linearization_apply hL hA.1 hA.2 hC ((), J)
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (fun y => Φ y.1) h4.symm
  have h4 : Φ.symm p = 0 := h hA.1 hA.2 hC _ (fun J => by
    rw [← Φ.inner_map_map, Φ.apply_symm_apply, h3, hp]) fun R hR => by
      rw [← h𝓢 R hR]
      refine integral_congr_ae ?_
      have h5 := QuaternionBundle.coeFn_conjugateLp (T := T) (g⁻¹).1 (Φ.symm p)
      rw [Φ.apply_symm_apply] at h5
      filter_upwards [h5] with x hx
      have h6 : (g⁻¹).1.1 = fun y => (g.1.1 y)⁻¹ := rfl
      rw [hx, h6, inner_toFun_gaugeTransform g.1.2 hA.1]
  rw [← Φ.apply_symm_apply p, h4, map_zero]

/-- **Solutions nearby** at which the linearised equation has dense range: it is onto there, except
for the direction of the gauge group, and this one is no exception if all components have infinite
volume. -/
theorem isOntoWith_empty_of_denseRange {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hC : F.imaginaryForms.IsEmbedded C)
    (hJ : F.imaginaryForms.IsJet J.1 w) (hs : F.IsSolution Q.toFun (A + fun y => toForm (w y)))
    (hQ : ∀ B, F.IsConnection B → Q.toFun B = P.toFun B)
    (hd : DenseRange (P.sliceDeriv hA hb hC J)) {τ : M → ℝ} (hτ : T.IsExhaustion τ) {R : ℝ}
    (hR : F.imaginaryValues.IsCurvatureBound R)
    (hM : ∀ S : Set M, IsClopen S → S.Nonempty → T.volume S = ⊤) :
    Q.IsOntoWith ∅ (A + fun y => toForm (w y)) := by
  intro hB hb' C' hC' p hp _
  have h0 := hs.ae_apply_zero_eq_zero hb' hC' hτ hR hp hM
  have h1 (K : F.imaginaryForms.jets) : ⟪p, P.sliceDeriv hA hb hC J K⟫ = 0 := by
    refine MetricBundle.jets_induction (P := fun K => ⟪p, P.sliceDeriv hA hb hC J K⟫ = 0)
      (isClosed_eq (by fun_prop) continuous_const) (fun K u hu hK => ?_) K
    have ha := QuaternionBundle.isConnection_toForm (F := F) hK.isSmooth
    rw [← hp K, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h0, represents_sliceDeriv (P := P) hA hb hC hJ hK,
      represents_sliceDeriv (P := Q) hB hb' hC' (J := 0) (w := 0) .zero hK, ae_deriv_eq hQ hB ha
        (ha.1.memLp 2 (hu.comp_left (map_zero toForm))).2.ne] with x h2 h3 h4 h5
    rw [← toForm.inner_map_map, ← toForm.inner_map_map, h3, h4, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [h2, inner_zero_left, inner_zero_left]
    · have h6 := formBracket_apply_succ_comm (toForm (u x)) (toForm (w x)) i
      have h7 : (A + (fun y => toForm (w y)) + fun y => toForm ((0 : M → ImaginaryForm 4) y)) =
          A + fun y => toForm (w y) :=
        (congrArg (_ + ·) (funext fun y => map_zero toForm)).trans (add_zero _)
      rw [h7, h5]
      simp only [Pi.zero_apply, map_zero, QuaternionBundle.deformation_eq, Pi.add_apply, map_add,
        add_apply, zero_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, h6]
      congr 1
      module
  exact ext_inner_right ℝ fun y => by
    rw [inner_zero_left]
    exact hd.induction_on y (isClosed_eq (by fun_prop) continuous_const) h1

end FurtherProofs.Orbifold.Perturbation
