/-
The small solutions of a family of metrics on a closed four-manifold as zeros.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Represents
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.MovingMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SliceZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.SmoothKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmallSolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.QuadraticFamily

/-!
# The small solutions of a family are zeros

In a family of metrics on a closed four-manifold the equation of anti-self-duality with gauge fixing
for the metric of the parameter is a map on the pairs of a parameter and a one-form of class `L²_1`.
Its zeros are smooth, and they are the small solutions.  Without perturbations the map is smooth.

## Main results

* `FurtherProofs.InstantonKnot.Family.eq_zero_iff_isSmallSolution`: the zeros of the equation.
* `FurtherProofs.InstantonKnot.Family.apply_eq_linearization`: the derivative of the equation is
  the linearised problem.
* `FurtherProofs.InstantonKnot.Family.exists_contDiff_equation`: the equation is smooth.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {z : Λ × (M → FormSpace)} {R : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume}

namespace QuaternionBundle

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [BoundarylessManifold I M]

/-- The projection to the pairs with imaginary values is parallel. -/
theorem isParallel_imaginaryPart_values :
    IsParallel F.values F.imaginaryValues (imaginaryPart (n := 4)).toLinearMap :=
  MetricBundle.isParallel_projection (F.isInvariant_imaginary.tensor T.values)

/-- The left side of the equation of anti-self-duality is imaginary. -/
theorem toForm_imaginaryPart_equation (G : T.Stretch) {A : M → FormSpace} (hA : F.IsConnection A)
    (x : M) : toForm (imaginaryPart (F.theory.equation G A x)) = F.theory.equation G A x := by
  have h1 := (F.isConnection_components G).2 hA
  have h2 (j k : Fin 4) := re_curvature h1.2 (h1.1.isDiffAt x) j k
  have h3 (i : Fin 4) : F.theory.equation G A x i ∈ imaginary :=
    Fin.cases (zero_mem _) (fun i => add_mem (S := Submodule ℝ ℍ[ℝ]) (h2 _ _) (h2 _ _)) i
  exact toForm_imaginaryPart h3

/-- The components of one-forms for the metrics of a smooth family. -/
theorem isFieldFamily_changeForm [CompactSpace M] (F : QuaternionBundle T) {G : Λ → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) :
    F.imaginaryForms.IsFieldFamily F.imaginaryForms univ fun l x => changeForm ((G l).toFun x) where
  isCompact := isCompact_univ
  eq_zero _ _ hx := (hx (mem_univ _)).elim
  isSmoothFamily {w} hw := by
    refine (isParallel_imaginaryPart.isSmoothFamily (hG.isSmoothFamily_components
      (isConnection_toForm hw).1.isSmoothFamily)).congr fun l _ x => ?_
    rw [← imaginaryPart_toForm (changeForm _ _)]
    exact congrArg imaginaryPart (PiLp.ext fun i => toForm_changeForm _ _ i)

end QuaternionBundle

namespace Family

omit [T2Space M] [BoundarylessManifold I M] in
private theorem sliceEquation_eq {Φ : Type*} {c : Λ → (M → FormSpace) → Φ} (l : Λ)
    (a : M → FormSpace) (x : M) : (P.problem c).sliceEquation (z.1 + l, z.2) (0, a) x =
      F.theory.equation (P.metric (z.1 + l)) (z.2 + a) x + P.term (z.1 + l) (z.2 + a) x +
        F.theory.fixing (P.metric (z.1 + l)) z.2 a x :=
  (P.problem c).sliceEquation_add z l a x

/-- **The small solutions are the zeros** of the equation with gauge fixing for the metric of the
parameter. -/
theorem eq_zero_iff_isSmallSolution [CompactSpace M] (hz : F.theory.IsField z.2) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (hR : Continuous R)
    (hR' : ∀ (l : Λ) (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
      Represents (R (l, J)) ((P.problem fun _ _ => ()).sliceEquation (z.1 + l, z.2)
        (0, fun y => toForm (w y)))) (x : Λ × F.imaginaryForms.jets) :
    R x = 0 ↔ ∃ w, P.IsSmallSolution z x w := by
  obtain ⟨l, J⟩ := x
  constructor
  · intro h
    obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation (z.1 + l)
    obtain ⟨w, hw, hw0⟩ := QuaternionBundle.exists_isJet_of_equation (P := Q)
      (G := P.metric (z.1 + l)) P.isCompact_core (fun x hx => P.metric_eq_one _ hx) hz hC
      (R := fun J => R (l, J)) (by fun_prop) (fun J w hJ => by
        rw [hQ]
        exact (hR' l J w hJ).mono fun x hx => hx.trans (sliceEquation_eq l _ x)) h
    have ha : F.IsConnection fun y => toForm (w y) :=
      QuaternionBundle.isConnection_toForm hw.isSmooth
    have h2 (x : M) : F.theory.fixing (P.metric (z.1 + l)) z.2 (fun y => toForm (w y)) x = 0 := by
      refine PiLp.ext (Fin.cases ?_ fun i => rfl)
      have h3 := congrArg (fun a : FormSpace => a 0) (hw0 x)
      simp only [PiLp.add_apply, Q.apply_zero x (hz.1.add ha), add_zero] at h3
      exact (zero_add _).symm.trans h3
    obtain ⟨b, hb⟩ := hz.2
    obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
    refine ⟨w, hw, ⟨⟨hz.1.add ha, b + c, fun x => norm_add_le_of_le (hb x)
      (by simpa using hc x (mem_univ x))⟩, funext fun x => ?_, rfl⟩, funext h2⟩
    have h3 := hw0 x
    rw [h2, add_zero, hQ] at h3
    exact h3
  · rintro ⟨w, hw, hw1, hw2⟩
    refine Lp.ext ?_
    filter_upwards [hR' l J w hw, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h2 h3
    have h4 := congrArg₂ (· + ·) (congrFun hw1.equation_eq_zero x) (congrFun hw2 x)
    rw [h3]
    exact toForm.injective (h2.trans ((sliceEquation_eq l _ x).trans (h4.trans
      ((add_zero _).trans (map_zero toForm).symm))))

omit [T2Space M] [BoundarylessManifold I M] in
/-- The gauge fixing for the metrics of a family is continuous. -/
theorem hasContinuousFixing {Φ : Type*} {c : Λ → (M → FormSpace) → Φ} (hz : F.forms.IsSmooth z.2) :
    (P.problem c).HasContinuousFixing z where
  fixing_smul G {w} hw s x := by
    have hw' := (QuaternionBundle.isConnection_toForm (F := F) hw).1
    have h1 : (F.stretch G).forms.IsDiffAt (G.components fun y => toForm (w y)) x :=
      ((F.isSmooth_components G).2 hw').isDiffAt x
    have h2 : (fun y => toForm (s • w y)) = s • fun y => toForm (w y) :=
      funext fun y => map_smul _ _ _
    show F.theory.fixing G z.2 (fun y => toForm (s • w y)) x =
      s • F.theory.fixing G z.2 (fun y => toForm (w y)) x
    rw [h2, QuaternionBundle.fixing_eq, QuaternionBundle.fixing_eq, G.components_smul,
      QuaternionBundle.deformation_const_smul _ _ h1, map_smul]
  continuous l {w} hw x := by
    have h1 := ((QuaternionBundle.isSmoothFamily_deformation P.isSmoothFamily_metric
      hz.isSmoothFamily (QuaternionBundle.isConnection_toForm hw).1.isSmoothFamily).contDiffOn
        x).continuousOn.comp_continuous (f := fun s : ℝ => z.1 + s • l) (by fun_prop)
          fun _ => mem_univ _
    exact (scalarPart.continuous.comp h1).congr fun s => (QuaternionBundle.fixing_eq _ _ _ x).symm

omit [T2Space M] [BoundarylessManifold I M] in
/-- The solution itself is a small solution. -/
theorem isSmallSolution_zero (hz : (P.problem fun _ _ => ()).IsSolution z) :
    P.IsSmallSolution z 0 0 := by
  have h1 : (fun y => toForm ((0 : M → ImaginaryForm 4) y)) = 0 := funext fun _ => map_zero _
  refine ⟨.zero, ?_, funext fun x => ?_⟩
  · rw [h1]
    exact (congrArg _ (Prod.ext (add_zero _) (add_zero _))).mpr hz
  · have h2 := (hasContinuousFixing (P := P) (c := fun _ _ => ()) hz.isField.1.1).fixing_smul
      (P.metric (z.1 + 0)) (w := 0) MetricBundle.isSmooth_zero 0 x
    rw [zero_smul] at h2
    exact (congrArg (fun a => F.theory.fixing _ z.2 a x) (funext fun y =>
      congrArg toForm (zero_smul ℝ (0 : ImaginaryForm 4)).symm)).trans h2

omit [T2Space M] [BoundarylessManifold I M] in
/-- **The derivative** of the equation with gauge fixing for the metric of the parameter. -/
theorem apply_eq_linearization {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {c : Λ → (M → FormSpace) → Φ} (hz : F.forms.IsSmooth z.2)
    (hR' : ∀ (l : Λ) (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
      Represents (R (l, J)) ((P.problem c).sliceEquation (z.1 + l, z.2)
        (0, fun y => toForm (w y))))
    {D : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hR : HasFDerivAt R D 0)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization z L) (v : Λ × F.imaginaryForms.jets) : D v = (L v).1 := by
  obtain ⟨l, J⟩ := v
  refine MetricBundle.jets_induction (P := fun J => D (l, J) = (L (l, J)).1)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  have h1 := ae_eq_of_hasDerivAt (hasDerivAt_comp_smul hR (l, J)) toForm.toContinuousLinearMap
    (f' := fun x => toForm ((L (l, J)).1 x)) (fun s => hR' (s • l) (s • J) _ (hJ.smul s))
    ((hL l J w hJ).1.mono fun x hx => (hasContinuousFixing hz).hasDerivAt l hJ.isSmooth hx)
  exact h1.mono fun x hx => toForm.injective hx

variable [FiniteDimensional ℝ Λ] [CompactSpace M]

/-- **The equation of anti-self-duality with gauge fixing** for the metrics of a family is a smooth
map on the one-forms of class `L²_1`. -/
theorem exists_contDiff_equation (P : Family F Λ) {A : M → FormSpace} (hA : F.theory.IsField A)
    {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ R : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume, ContDiff ℝ ∞ R ∧
      ∀ (l : Λ) (J : F.imaginaryForms.jets) w, F.imaginaryForms.IsJet J.1 w →
        Represents (R (l, J)) fun x =>
          F.theory.equation (P.metric l) (A + fun y => toForm (w y)) x +
            F.theory.fixing (P.metric l) A (fun y => toForm (w y)) x := by
  obtain ⟨-, D, hD, -, hDw⟩ := QuaternionBundle.exists_contDiff_deformation P.isSmoothFamily_metric
    P.isCompact_core (fun l _ hx => P.metric_eq_one l hx) (A := fun _ => A) hA.1.1.isSmoothFamily
      (fun _ => hA.1) hA.1 hA.2 fun _ _ _ => rfl
  obtain ⟨c, hc, hcw⟩ := MetricBundle.exists_contDiff_isJet
    (QuaternionBundle.isParallel_imaginaryPart_values.isSmoothFamily
      (QuaternionBundle.isSmoothFamily_equation P.isSmoothFamily_metric hA.1.1)) isCompact_univ
        fun _ _ hx => (hx (mem_univ _)).elim
  have hN := F.isFieldFamily_changeForm P.isSmoothFamily_metric
  let Q := MetricBundle.jetProduct hC imaginaryBracket
  refine ⟨fun x => F.imaginaryValues.jetValue (c x.1) + D x.1 x.2 +
    (1 / 2 : ℝ) • Q (hN.jetMap x.1 x.2) (hN.jetMap x.1 x.2), ?_, fun l J w hJ => ?_⟩
  · have := hN.contDiff_jetMap
    fun_prop
  · have h2 : Represents (F.imaginaryValues.jetValue (c l)) (F.theory.equation (P.metric l) A) :=
      (hcw l).fst_ae_eq.mono fun x hx => (congrArg toForm hx).trans
        (QuaternionBundle.toForm_imaginaryPart_equation _ hA.1 x)
    have h3 : Represents (Q (hN.jetMap l J) (hN.jetMap l J)) fun x =>
        formBracket ((P.metric l).components (fun y => toForm (w y)) x)
          ((P.metric l).components (fun y => toForm (w y)) x) := by
      filter_upwards [MetricBundle.coeFn_jetProduct hC imaginaryBracket (hN.jetMap l J)
        (hN.jetMap l J), (hN.isJet_jetMap hJ l).fst_ae_eq] with x h4 h5
      have h6 : toForm (F.imaginaryForms.jetValue (hN.jetMap l J) x) =
          (P.metric l).components (fun y => toForm (w y)) x :=
        (congrArg toForm h5).trans (PiLp.ext fun i => toForm_changeForm _ _ i)
      rw [h4, toForm_imaginaryBracket, h6]
    refine ((h2.add (hDw l J w hJ)).add (h3.smul (1 / 2))).mono fun x hx => hx.trans ?_
    exact (QuaternionBundle.equation_add_fixing (P.metric l) (hA.1.1.isSmoothAt x)
      ((QuaternionBundle.isConnection_toForm hJ.isSmooth).1.isSmoothAt x)).symm

end Family

end FurtherProofs.InstantonKnot
