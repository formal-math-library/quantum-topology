/-
The linearised problem of a family of perturbations in the direction of the forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.ValueDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Perturbation

/-!
# The linearised problem in the direction of the forms

For each parameter the linearised problem of a family of perturbations in the direction of the forms
is the linearised equation with gauge fixing for the metric of this parameter.

## Main results

* `FurtherProofs.Orbifold.Family.exists_perturbation`: the term for one parameter is the
  fixed perturbation up to one with compact domain.
* `FurtherProofs.Orbifold.Family.hasDerivAt_sliceEquation`: the derivative of the equation
  with gauge fixing, for the metric of the manifold.
* `FurtherProofs.Orbifold.Family.toForm_linearization`: the linearised problem in the
  direction of the forms.
* `FurtherProofs.Orbifold.Family.linearization_apply_zero`: the same for the metric of the
  manifold.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (ImaginaryForm)

open FurtherProofs.InstantonKnot (toForm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A a : M → FormSpace} {x : M}

section Metric

variable {G : T.Stretch} (hG : ∀ x, G.toFun x = 1)
include hG

theorem QuaternionBundle.equation_of_eq_one (hA : F.forms.IsSmoothAt A x) :
    F.theory.equation G A x = WithLp.toLp 2 (Fin.cons 0 fun i => F.selfDualCurvature A i x) := by
  refine congrArg (WithLp.toLp 2) (congrArg _ (funext fun i => ?_))
  have h (j k : Fin 4) : (F.stretch G).curvature (G.components A) j k x = F.curvature A j k x := by
    rw [F.curvature_stretch G hA, hG]
    simp [PropertyP.rotated, Matrix.one_apply]
  simp only [selfDualCurvature, PropertyP.selfDual, h]

private theorem QuaternionBundle.deformation_of_eq_one (ha : F.forms.IsSmoothAt a x) :
    (F.stretch G).deformation (G.components A) (G.components a) x = F.deformation A a x := by
  have h1 := F.toMetricBundle.gradient_components isOpen_univ (fun x _ => hG x) ha (mem_univ x)
  have h2 (i : Fin 4) : (F.stretch G).forms.deriv i (G.components a) x = F.forms.deriv i a x :=
    congrArg (fun b : PiLp 2 fun _ : Fin 4 => FormSpace => b i) h1
  rw [deformation_eq, deformation_eq, G.components_of_eq_one A (hG x),
    G.components_of_eq_one a (hG x)]
  simp only [h2]

end Metric

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

namespace Family

open FurtherProofs.InstantonKnot (ImaginaryForm)

open FurtherProofs.InstantonKnot (toForm)

/-- **The term for one parameter** is the fixed one up to a perturbation with compact domain. -/
theorem exists_perturbation (P : Family F Λ) (l : Λ) : ∃ Q R : Perturbation F,
    Q.toFun = P.term l ∧ R.HasCompactDomain ∧
      ∀ A a, Q.deriv A a = P.fixedTerm.deriv A a + R.deriv A a := by
  have h (s : Finset P.Index) : ∃ R : Perturbation F, R.HasCompactDomain ∧ ∀ A x,
      R.toFun A x = ∑ m ∈ s, P.coefficient m l • (P.localTerm m).toFun A x := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
    | cons m s hm ih =>
      obtain ⟨R, hR, h⟩ := ih
      refine ⟨P.coefficient m l • P.localTerm m + R, ((P.hasCompactDomain m).smul _).add hR,
        fun A x => ?_⟩
      rw [Finset.sum_cons, ← h]
      rfl
  obtain ⟨R, hR, h⟩ := h Finset.univ
  exact ⟨P.fixedTerm + R, R, funext fun A => funext fun x => congrArg (_ + ·) (h A x), hR,
    fun _ _ => rfl⟩

variable {P : Family F Λ} {l : Λ} {Q : Perturbation F} {c : Λ → (M → FormSpace) → Φ}

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- The equation with gauge fixing near a connection. -/
private theorem sliceEquation_eq (hQ : Q.toFun = P.term l) (hA : F.IsConnection A)
    (ha : F.IsConnection a) :
    (P.problem c).sliceEquation (l, A) (0, a) x =
      WithLp.toLp 2 (Fin.cons 0 fun i =>
          (F.stretch (P.metric l)).selfDualCurvature ((P.metric l).components A) i x) +
        (F.stretch (P.metric l)).deformation ((P.metric l).components A)
          ((P.metric l).components a) x +
        (1 / 2 : ℝ) • formBracket ((P.metric l).components a x) ((P.metric l).components a x) +
          Q.toFun (A + a) x := by
  set G := P.metric l
  have hA' := (F.isConnection_components G).2 hA
  have ha' := (F.isConnection_components G).2 ha
  have h1 : (P.problem c).sliceEquation (l, A) (0, a) x =
      WithLp.toLp 2 (Fin.cons 0 fun i =>
        (F.stretch G).selfDualCurvature (G.components A + G.components a) i x) +
      P.term l (A + a) x + WithLp.toLp 2 (Fin.cons ((F.stretch G).divergence (G.components a) x +
        ∑ k, ⁅G.components A x k, G.components a x k⁆) 0) := by
    show F.theory.equation (P.metric (l + 0)) (A + a) x + P.term (l + 0) (A + a) x + _ = _
    rw [add_zero, ← G.components_add]
    rfl
  have h2 (i : Fin 3) := QuaternionBundle.selfDualCurvature_add (F := F.stretch G)
    (hA'.1.isDiffAt x) (ha'.1.isDiffAt x) i
  have h3 : WithLp.toLp 2 (Fin.cons 0 fun i =>
        (F.stretch G).selfDualCurvature (G.components A + G.components a) i x) +
      WithLp.toLp 2 (Fin.cons ((F.stretch G).divergence (G.components a) x +
        ∑ k, ⁅G.components A x k, G.components a x k⁆) 0) =
      WithLp.toLp 2 (Fin.cons 0 fun i => (F.stretch G).selfDualCurvature (G.components A) i x) +
        (F.stretch G).deformation (G.components A) (G.components a) x +
          (1 / 2 : ℝ) • formBracket (G.components a x) (G.components a x) := by
    refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · have h4 (p : ℍ[ℝ]) : ⁅p, p⁆ = 0 := sub_self _
      show 0 + ((F.stretch G).divergence (G.components a) x +
          ∑ k, ⁅G.components A x k, G.components a x k⁆) =
        0 + ((F.stretch G).divergence (G.components a) x +
          ∑ k, ⁅G.components A x k, G.components a x k⁆) +
            (1 / 2 : ℝ) • formBracket (G.components a x) (G.components a x) 0
      rw [PropertyP.formBracket_apply_zero, Finset.sum_eq_zero fun k _ => h4 _, smul_zero, add_zero]
    · exact (add_zero _).trans (h2 i)
  rw [h1, ← h3, hQ]
  abel

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **The derivative of the equation with gauge fixing** in the direction of a form, for any metric
of the family. -/
theorem hasDerivAt_sliceEquation_stretch (hQ : Q.toFun = P.term l) (hA : F.IsConnection A)
    (ha : F.IsConnection a) (h : Q.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤) :
    HasDerivAt (fun s : ℝ => (P.problem c).sliceEquation (l, A) (s • (0, a)) x)
      ((F.stretch (P.metric l)).deformation ((P.metric l).components A)
        ((P.metric l).components a) x + Q.deriv A a x) 0 := by
  set G := P.metric l
  have ha' := (F.isConnection_components G).2 ha
  have h1 (s : ℝ) : (F.stretch G).deformation (G.components A) (s • G.components a) x =
      s • (F.stretch G).deformation (G.components A) (G.components a) x := by
    rw [QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq, smul_add,
      Finset.smul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) (map_smul _ s _)
    rw [← map_smul]
    exact congrArg _ (MetricBundle.deriv_const_smul (ha'.1.isDiffAt x) s)
  set D := (F.stretch G).deformation (G.components A) (G.components a) x
  have h2 (s : ℝ) : (P.problem c).sliceEquation (l, A) (s • (0, a)) x =
      WithLp.toLp 2 (Fin.cons 0 fun i => (F.stretch G).selfDualCurvature (G.components A) i x) +
        s • D + (s * s) • ((1 / 2 : ℝ) • formBracket (G.components a x) (G.components a x)) +
          Q.toFun (A + s • a) x := by
    have h3 : formBracket ((s • G.components a) x) ((s • G.components a) x) =
        (s * s) • formBracket (G.components a x) (G.components a x) := by
      simp only [Pi.smul_apply, map_smul, _root_.smul_apply, smul_smul]
    rw [Prod.smul_mk, smul_zero, sliceEquation_eq hQ hA (ha.const_smul s), G.components_smul, h1,
      h3, smul_comm]
  have h3 := ((((hasDerivAt_id (0 : ℝ)).smul_const D).const_add
    (WithLp.toLp 2 (Fin.cons 0 fun i => (F.stretch G).selfDualCurvature (G.components A) i x))).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).smul_const
        ((1 / 2 : ℝ) • formBracket (G.components a x) (G.components a x)))).add
          (Perturbation.hasDerivAt_toFun hA ha x h)
  refine (h3.congr_of_eventuallyEq (.of_forall h2)).congr_deriv ?_
  simp

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- The derivative of the equation with gauge fixing in the direction of a form, for the metric of
the manifold. -/
theorem hasDerivAt_sliceEquation (hl : ∀ x, (P.metric l).toFun x = 1) (hQ : Q.toFun = P.term l)
    (hA : F.IsConnection A) (ha : F.IsConnection a)
    (h : Q.majorant.toFun (fun y => ‖a y‖ₑ) x ≠ ⊤) :
    HasDerivAt (fun s : ℝ => (P.problem c).sliceEquation (l, A) (s • (0, a)) x)
      (F.deformation A a x + Q.deriv A a x) 0 := by
  rw [← QuaternionBundle.deformation_of_eq_one hl (ha.1.isSmoothAt x)]
  exact hasDerivAt_sliceEquation_stretch hQ hA ha h

/-- **The linearised problem in the direction of the forms.** -/
theorem toForm_linearization (hQ : Q.toFun = P.term l) (hA : F.IsConnection A)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, A) L) {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (hJ : F.imaginaryForms.IsJet J.1 w) :
    ∀ᵐ x ∂T.volume, toForm ((L (0, J)).1 x) = (F.stretch (P.metric l)).deformation
      ((P.metric l).components A) ((P.metric l).components fun y => toForm (w y)) x +
        Q.deriv A (fun y => toForm (w y)) x := by
  have ha := QuaternionBundle.isConnection_toForm hJ.isSmooth
  have h1 : eLpNorm (fun y => toForm (w y)) 2 T.volume ≠ ⊤ := by
    rw [eLpNorm_congr_norm_ae (ae_of_all _ fun x => toForm.norm_map (w x)),
      ← eLpNorm_congr_ae hJ.fst_ae_eq]
    exact Lp.eLpNorm_ne_top _
  filter_upwards [(hL 0 J w hJ).1, Perturbation.ae_majorant_ne_top (P := Q) ha.1 h1] with x h2 h3
  exact h2.unique (hasDerivAt_sliceEquation_stretch hQ hA ha h3)

variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
/-- The linearised problem in the direction of the forms, for the metric of the manifold. -/
theorem linearization_apply_zero (hl : ∀ x, (P.metric l).toFun x = 1) (hQ : Q.toFun = P.term l)
    (hA : F.IsConnection A)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, A) L) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (J : F.imaginaryForms.jets) :
    (L (0, J)).1 = Q.sliceDeriv hA hb hC 0 J := by
  refine MetricBundle.jets_induction (P := fun J => (L (0, J)).1 = Q.sliceDeriv hA hb hC 0 J)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  have h1 : Q.sliceDeriv hA hb hC 0 J =
      F.deformationOperator hA hb J + Q.valueDeriv hA hC (F.imaginaryForms.jetValue J) := by
    rw [Perturbation.valueDeriv_jetValue]
    simp [Perturbation.sliceDeriv]
  filter_upwards [toForm_linearization hQ hA hL hJ,
    QuaternionBundle.toForm_deformationOperator hA hb hJ,
    Perturbation.toForm_valueDeriv (P := Q) hA hC hJ,
    Lp.coeFn_add (F.deformationOperator hA hb J) (Q.valueDeriv hA hC (F.imaginaryForms.jetValue J))]
    with x h2 h3 h4 h5
  refine toForm.injective (h2.trans ?_)
  rw [h1, h5, Pi.add_apply, map_add, h3, h4, QuaternionBundle.deformation_of_eq_one hl
    ((QuaternionBundle.isConnection_toForm hJ.isSmooth).1.isSmoothAt x)]

end Family

end FurtherProofs.Orbifold
