/-
The slice equation of a family of metrics and perturbations, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Condition
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SecondOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Fixing

/-!
# The slice equation of a family over orbifolds

Near a connection the equation for the metrics and perturbations of a family, together with gauge
fixing and the conditions, is a map of class `C²` on the parameters and the one-forms of class
`L²_1`.  Its derivative is the linearised problem.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.contDiff`: the metrics at a point.
* `FurtherProofs.Orbifold.Family.exists_isSliceMap`: the map.
* `FurtherProofs.Orbifold.Family.isLinearization`: its derivative.
* `FurtherProofs.Orbifold.Family.exists_isLinearization`: the linearised problem at a field.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion Matrix
open MeasureTheory Set Filter Manifold
open FurtherProofs.InstantonKnot
  (ImaginaryForm Represents imaginary imaginaryBracket imaginaryPart toForm
  toForm_imaginaryBracket toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace formBracket)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {A a : M → FormSpace} {C : ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The metrics of a smooth family at a point. -/
theorem MetricFrame.IsSmoothFamily.contDiff {n : ℕ} {T : MetricFrame I M n} {G : Λ → T.Stretch}
    (hG : IsSmoothFamily G) (x : M) (i j : Fin n) : ContDiff ℝ ∞ fun l => (G l).toFun x i j := by
  have h := InstantonKnot.MetricFrame.IsSmoothFamily.contDiff hG (lift x) i j
  simpa only [Stretch.cover, Function.comp_apply, proj_lift] using h

namespace Family

variable (P : Family F Λ)

/-- The metrics of a family depend continuously on the parameter. -/
theorem continuous_metric (y : M) :
    Continuous fun l => (P.metric l).toFun y :=
  continuous_matrix fun i j => (P.isSmoothFamily_metric.contDiff y i j).continuous

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The curvature along a line of connections. -/
private theorem differentiable_curvature [I.Boundaryless] (hA : F.IsConnection A)
    (ha : F.IsConnection a) (i j : Fin 4) (x : M) :
    Differentiable ℝ fun s : ℝ => F.curvature (A + s • a) i j x := by
  have h (s : ℝ) : F.curvature (A + s • a) i j x = F.curvature 0 i j x +
      (F.forms.deriv i A x j + s • F.forms.deriv i a x j -
        (F.forms.deriv j A x i + s • F.forms.deriv j a x i)) +
          ((A x i + s • a x i) * (A x j + s • a x j) -
            (A x j + s • a x j) * (A x i + s • a x i)) := by
    have h1 := hA.1.isDiffAt x
    have h2 := (ha.1.const_smul s).isDiffAt x
    have h3 (k : Fin 4) : F.forms.deriv k (A + s • a) x =
        F.forms.deriv k A x + s • F.forms.deriv k a x :=
      (MetricBundle.deriv_add h1 h2).trans
        (congrArg _ (MetricBundle.deriv_const_smul (ha.1.isDiffAt x) s))
    refine (QuaternionBundle.curvature_eq (A := A + s • a) (h1.add h2) i j).trans ?_
    rw [MetricBundle.extDeriv, h3, h3]
    rfl
  simp only [h]
  fun_prop

/-- The equation for each metric along a line. -/
private theorem differentiable_equation [I.Boundaryless] (hA : F.IsConnection A)
    (ha : F.IsConnection a) (l l' : Λ) (x : M) :
    Differentiable ℝ fun s : ℝ => F.theory.equation (P.metric (l + s • l')) (A + s • a) x := by
  have h1 (i j : Fin 4) : Differentiable ℝ fun s : ℝ => (P.metric (l + s • l')).toFun x i j :=
    ((P.isSmoothFamily_metric.contDiff x i j).differentiable (by simp)).comp (by fun_prop)
  have h2 := differentiable_curvature hA ha (x := x)
  refine (differentiable_piLp 2).2 fun i => ?_
  refine Fin.cases (differentiable_const _) (fun i => ?_) i
  have h3 (s : ℝ) : F.theory.equation (P.metric (l + s • l')) (A + s • a) x i.succ =
      PropertyP.selfDual (PropertyP.rotated ((P.metric (l + s • l')).toFun x)
        fun j k => F.curvature (A + s • a) j k x) i := by
    rw [← funext₂ fun j k => F.curvature_stretch (P.metric (l + s • l'))
      ((hA.add (ha.const_smul s)).1.isSmoothAt x) j k]
    rfl
  simp only [h3, PropertyP.selfDual, PropertyP.rotated]
  fun_prop

variable {P}

/-- The terms with coefficients which change are square integrable. -/
private theorem memLp_localTerm [I.Boundaryless] [T2Space M] (hA : F.IsConnection A) (m : P.Index) :
    MemLp (fun x => imaginaryPart ((P.localTerm m).toFun A x)) 2 T.volume := by
  have h1 : HasCompactSupport ((P.localTerm m).toFun A) := HasCompactSupport.intro
    P.isCompact_core fun x hx => (P.localTerm m).eq_zero fun h => hx (P.support_subset m h)
  have h2 := ((P.localTerm m).isSmooth hA).memLp (p := 2) h1
  exact imaginaryPart.comp_memLp' h2

/-- The terms of a family on forms of class `L²_1`. -/
private theorem exists_termPart [I.Boundaryless] [T2Space M] (hA : F.IsConnection A)
    (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ R : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume, ContDiff ℝ 2 R ∧
      ∀ (l : Λ) (J : F.imaginaryForms.jets) (w : M → ImaginaryForm 4),
        F.imaginaryForms.IsJet J.1 w → Represents (R (l, J))
          (P.term l (A + fun y => toForm (w y)) - P.fixedTerm.toFun A) := by
  let q (m : P.Index) : Lp (ImaginaryForm 4) 2 T.volume := (memLp_localTerm hA m).toLp _
  have hq (m : P.Index) : Represents (q m) ((P.localTerm m).toFun A) := by
    filter_upwards [(memLp_localTerm hA m).coeFn_toLp] with x hx
    rw [hx, toForm_imaginaryPart fun i => (P.localTerm m).re_eq_zero x i hA]
  refine ⟨fun y => P.fixedTerm.jetMap hA hC y.2 + ∑ m, P.coefficient m y.1 •
    (q m + (P.localTerm m).jetMap hA hC y.2), ?_, fun l J w hJ => ?_⟩
  · have h1 (Q : Perturbation F) : ContDiff ℝ 2 fun y : Λ × F.imaginaryForms.jets =>
        Q.jetMap hA hC y.2 := (Perturbation.contDiff_two_jetMap hA hC).comp contDiff_snd
    refine (h1 _).add (ContDiff.sum fun m _ => ContDiff.fun_smul ?_ (contDiff_const.add (h1 _)))
    exact ((P.contDiff_coefficient m).of_le ENat.LEInfty.out).comp contDiff_fst
  · have h1 (Q : Perturbation F) : Represents (Q.jetMap hA hC J)
        (Q.toFun (A + fun y => toForm (w y)) - Q.toFun A) := Perturbation.toForm_jetMap hA hC hJ
    refine ((h1 P.fixedTerm).add (Represents.sum _ fun m => ((hq m).add (h1 _)).smul
      (P.coefficient m l))).mono fun x hx => hx.trans ?_
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, term]
    simp only [add_sub_cancel]
    abel

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- The left side of the equation is imaginary. -/
private theorem re_equation [I.Boundaryless] (c : Λ → (M → FormSpace) → Φ) (l : Λ)
    (hA : F.IsConnection A) (x : M) (i : Fin 4) : ((P.problem c).equation (l, A) x i).re = 0 := by
  have h1 := (F.isConnection_components (G := P.metric l)).2 hA
  have h2 (j k : Fin 4) := QuaternionBundle.re_curvature h1.2 (h1.1.isDiffAt x) j k
  have h3 : P.term l A x i ∈ imaginary := by
    rw [term, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
    exact add_mem (P.fixedTerm.re_eq_zero x i hA) (sum_mem fun m _ =>
      imaginary.smul_mem _ ((P.localTerm m).re_eq_zero x i hA))
  have h4 : F.theory.equation (P.metric l) A x i ∈ imaginary :=
    Fin.cases (zero_mem imaginary) (fun i => add_mem (S := Submodule ℝ ℍ[ℝ]) (h2 _ _) (h2 _ _)) i
  exact add_mem h4 h3

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The self-dual curvature of a sum, together with the gauge fixing. -/
private theorem selfDualCurvature_add_divergence [I.Boundaryless] (hA : F.IsConnection A)
    (ha : F.IsConnection a) (x : M) :
    (WithLp.toLp 2 (Fin.cons 0 fun i => F.selfDualCurvature (A + a) i x) : FormSpace) +
      WithLp.toLp 2 (Fin.cons (F.divergence a x + ∑ i, ⁅A x i, a x i⁆) 0) =
        WithLp.toLp 2 (Fin.cons 0 fun i => F.selfDualCurvature A i x) + F.deformation A a x +
          (1 / 2 : ℝ) • formBracket (a x) (a x) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · have h : formBracket (a x) (a x) 0 = 0 := by
      rw [PropertyP.formBracket_apply_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [Ring.lie_def, sub_self]
    show 0 + (F.divergence a x + ∑ i, ⁅A x i, a x i⁆) =
      0 + F.deformation A a x 0 + (1 / 2 : ℝ) • formBracket (a x) (a x) 0
    rw [h, smul_zero, add_zero, QuaternionBundle.deformation_apply_zero]
  · have h := F.selfDualCurvature_add (hA.1.isDiffAt x) (ha.1.isDiffAt x) i
    exact (add_zero _).trans h

section SliceMap

variable [FiniteDimensional ℝ Λ] {c : Λ → (M → FormSpace) → Φ} {z : Λ × (M → FormSpace)}

/-- The slice equation of a family near a field, less its value at the field. -/
private theorem exists_isSliceMap_sub [I.Boundaryless] [T2Space M] (hc : F.theory.IsCondition c)
    (hz : F.theory.IsField z.2) (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ S : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ, ContDiff ℝ 2 S ∧
      ({ P.problem c with term := fun l B => P.term l B - (P.problem c).equation z } :
        Problem F.theory Λ Φ).IsSliceMap z S := by
  obtain ⟨l₀, A⟩ := z
  have hA : F.IsConnection A := hz.1
  have hb : ∃ C, ∀ x, ‖A x‖ ≤ C := hz.2
  obtain ⟨R, hR, hR'⟩ := P.exists_termPart hA hC
  obtain ⟨m, hm, hm'⟩ := P.exists_equationPart hA hC
  obtain ⟨B, hB⟩ := (P.metric l₀).exists_fixingPart P.isCompact_core
    (fun x hx => P.metric_eq_one l₀ hx) hA
  obtain ⟨c', hc', hcv⟩ := hc.exists_contDiff hz
  let D := F.deformationOperator hA hb
  let Q := MetricBundle.jetProduct hC imaginaryBracket
  have hS : ContDiff ℝ 2 fun y : Λ × F.imaginaryForms.jets => (D y.2 - m (l₀, 0) - R (l₀, 0) +
      (1 / 2 : ℝ) • Q y.2 y.2 + m (l₀ + y.1, y.2) + B y.2 + R (l₀ + y.1, y.2),
        c' (l₀ + y.1, y.2)) := by
    have h1 : ContDiff ℝ 2 fun y : Λ × F.imaginaryForms.jets => (l₀ + y.1, y.2) :=
      (contDiff_const.add contDiff_fst).prodMk contDiff_snd
    have h2 : ContDiff ℝ 2 fun y : Λ × F.imaginaryForms.jets => y.2 := contDiff_snd
    exact (((((((D.contDiff.comp h2).sub contDiff_const).sub contDiff_const).add
      (((Q.contDiff.comp h2).clm_apply h2).const_smul (1 / 2 : ℝ))).add
        ((hm.of_le ENat.LEInfty.out).comp h1)).add (B.contDiff.comp h2)).add
          (hR.comp h1)).prodMk (hc'.comp h1)
  refine ⟨_, hS, hS.continuous, fun l J w hJ => ⟨?_, (hcv _ J w hJ).symm⟩⟩
  have ha := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
  have h0 : A + (fun y => toForm ((0 : M → ImaginaryForm 4) y)) = A := by
    funext y
    simp
  have h1 : Represents (Q J J) fun x => formBracket (toForm (w x)) (toForm (w x)) := by
    filter_upwards [MetricBundle.coeFn_jetProduct hC imaginaryBracket J J, hJ.fst_ae_eq] with x h h'
    rw [h, toForm_imaginaryBracket, show F.imaginaryForms.jetValue J x = w x from h']
  have h2 := hm' l₀ 0 0 .zero
  have h3 := hR' l₀ 0 0 .zero
  rw [h0] at h2 h3
  have h4 : Represents (D J) (F.deformation A fun y => toForm (w y)) :=
    QuaternionBundle.toForm_deformationOperator hA hb hJ
  refine ((((((h4.sub h2).sub h3).add (h1.smul (1 / 2))).add (hm' (l₀ + l) J w hJ)).add
    (hB J w hJ)).add (hR' (l₀ + l) J w hJ)).mono fun x hx => hx.trans ?_
  have h5 := eq_sub_of_add_eq (selfDualCurvature_add_divergence hA ha x)
  show _ = F.theory.equation (P.metric (l₀ + l)) (A + fun y => toForm (w y)) x +
    (P.term (l₀ + l) (A + fun y => toForm (w y)) x - (P.problem c).equation (l₀, A) x) +
      F.theory.fixing (P.metric l₀) A (fun y => toForm (w y)) x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Problem.equation, problem_metric,
    problem_term, h5]
  abel

/-- **The slice equation of a family** is a map of class `C²` on forms of class `L²_1`. -/
theorem exists_isSliceMap [T2Space M] [I.Boundaryless] (hc : F.theory.IsCondition c)
    (hz : F.theory.IsField z.2) (h : MemLp ((P.problem c).equation z) 2 T.volume)
    (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ S : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ,
      ContDiff ℝ 2 S ∧ (P.problem c).IsSliceMap z S := by
  obtain ⟨S, hS, hS'⟩ := P.exists_isSliceMap_sub hc hz hC
  have h1 := imaginaryPart.comp_memLp' h
  refine ⟨fun y => S y + (h1.toLp _, 0), hS.add contDiff_const, hS'.continuous.add continuous_const,
    fun l J w hJ => ⟨?_, (add_zero _).trans (hS'.apply_eq l hJ).2⟩⟩
  filter_upwards [(hS'.apply_eq l hJ).1, Lp.coeFn_add (S (l, J)).1 (h1.toLp _), h1.coeFn_toLp]
    with x h2 h3 h4
  refine ((congrArg toForm h3).trans (map_add toForm _ _)).trans ?_
  rw [h4]
  refine (congrArg₂ (· + ·) h2 (toForm_imaginaryPart fun i => re_equation c z.1 hz.1 x i)).trans ?_
  simp only [Problem.sliceEquation, Problem.equation, Pi.sub_apply, problem_metric, problem_term]
  abel

end SliceMap

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The gauge fixing is homogeneous. -/
private theorem fixing_smul [I.Boundaryless] (G : T.Stretch) (A : M → FormSpace)
    (ha : F.IsConnection a) (s : ℝ) (x : M) :
    F.theory.fixing G A (s • a) x = s • F.theory.fixing G A a x := by
  have h1 : G.components (s • a) = fun y => s • G.components a y := by
    funext y
    ext i : 1
    simp only [MetricFrame.Stretch.components_apply, Pi.smul_apply, PiLp.smul_apply,
      Finset.smul_sum, smul_comm s]
  have h2 := ((F.isConnection_components (G := G)).2 ha).1.isDiffAt x
  have h3 : (F.stretch G).divergence (G.components (s • a)) x =
      s • (F.stretch G).divergence (G.components a) x := by
    rw [h1, MetricBundle.divergence, MetricBundle.divergence, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun b : FormSpace => b i)
      (MetricBundle.deriv_const_smul h2 s)
  ext i : 1
  refine Fin.cases ?_ (fun i => (smul_zero s).symm) i
  show (F.stretch G).divergence (G.components (s • a)) x +
    ∑ k, ⁅G.components A x k, G.components (s • a) x k⁆ =
      s • ((F.stretch G).divergence (G.components a) x +
        ∑ k, ⁅G.components A x k, G.components a x k⁆)
  rw [h3, h1, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PiLp.smul_apply, Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

omit [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] in
/-- **The slice equation along a line** is differentiable at almost every point. -/
theorem ae_differentiableAt_sliceEquation [I.Boundaryless] {c : Λ → (M → FormSpace) → Φ} {l₀ : Λ}
    (hA : F.IsConnection A) (l : Λ) {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4}
    (hJ : F.imaginaryForms.IsJet J.1 w) : ∀ᵐ x ∂T.volume, DifferentiableAt ℝ (fun s : ℝ =>
      (P.problem c).sliceEquation (l₀, A) (s • (l, fun x => toForm (w x))) x) 0 := by
  have ha := QuaternionBundle.isConnection_toForm (F := F) hJ.isSmooth
  have h2 : eLpNorm (fun x => toForm (w x)) 2 T.volume ≠ ⊤ :=
    (toForm.toContinuousLinearMap.comp_memLp'
      ((memLp_congr_ae hJ.fst_ae_eq).1 (Lp.memLp J.1.fst))).eLpNorm_ne_top
  have h3 (Q : Perturbation F) := Perturbation.ae_majorant_ne_top (P := Q) ha.1 h2
  filter_upwards [h3 P.fixedTerm, ae_all_iff.2 fun m => h3 (P.localTerm m)] with x h4 h5
  have h6 : (fun s : ℝ => (P.problem c).sliceEquation (l₀, A)
      (s • (l, fun x => toForm (w x))) x) = fun s =>
        F.theory.equation (P.metric (l₀ + s • l)) (A + s • fun x => toForm (w x)) x +
          (P.fixedTerm.toFun (A + s • fun x => toForm (w x)) x +
            ∑ m, P.coefficient m (l₀ + s • l) •
              (P.localTerm m).toFun (A + s • fun x => toForm (w x)) x) +
                s • F.theory.fixing (P.metric l₀) A (fun x => toForm (w x)) x :=
    funext fun s => congrArg (_ + ·) (fixing_smul _ _ ha s x)
  rw [h6]
  have h7 (m : P.Index) : Differentiable ℝ fun s : ℝ => P.coefficient m (l₀ + s • l) :=
    ((P.contDiff_coefficient m).differentiable (by simp)).comp (by fun_prop)
  have h8 := (Perturbation.hasDerivAt_toFun hA ha x h4).differentiableAt
  have h9 (m : P.Index) := (Perturbation.hasDerivAt_toFun hA ha x (h5 m)).differentiableAt
  exact ((differentiable_equation P hA ha l₀ l x 0).add (h8.add (DifferentiableAt.fun_sum
    fun m _ => (h7 m 0).smul (h9 m)))).add (differentiableAt_id.smul_const _)

/-- **The derivative of the slice equation** is the linearised problem. -/
theorem isLinearization [I.Boundaryless] {c : Λ → (M → FormSpace) → Φ} {z : Λ × (M → FormSpace)}
    (hz : F.theory.IsField z.2)
    {S : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hS : (P.problem c).IsSliceMap z S) (hS' : DifferentiableAt ℝ S 0) :
    (P.problem c).IsLinearization z (fderiv ℝ S 0) :=
  hS.isLinearization hS'.hasFDerivAt fun l _ _ hJ => ae_differentiableAt_sliceEquation hz.1 l hJ

/-- **The linearised problem exists** at each field. -/
theorem exists_isLinearization [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ Λ]
    {c : Λ → (M → FormSpace) → Φ} (hc : F.theory.IsCondition c)
    {z : Λ × (M → FormSpace)} (hz : F.theory.IsField z.2) (hC : F.imaginaryForms.IsEmbedded C) :
    ∃ L, (P.problem c).IsLinearization z L := by
  obtain ⟨S, hS, hS'⟩ := P.exists_isSliceMap_sub hc hz hC
  have h1 (y : Λ × (M → FormSpace)) (x : M) :
      ({ P.problem c with term := fun l B => P.term l B - (P.problem c).equation z } :
        Problem F.theory Λ Φ).sliceEquation z y x =
          (P.problem c).sliceEquation z y x - (P.problem c).equation z x := by
    simp only [Problem.sliceEquation, Problem.equation, Pi.sub_apply, problem_metric, problem_term]
    abel
  have h2 := hS'.isLinearization (hS.contDiffAt.differentiableAt two_ne_zero).hasFDerivAt
    fun l J w hJ => (ae_differentiableAt_sliceEquation hz.1 l hJ).mono fun x hx => by
      simp only [h1]
      exact hx.sub_const _
  refine ⟨_, fun l J w hJ => ⟨(h2 l J w hJ).1.mono fun x hx => ?_, (h2 l J w hJ).2⟩⟩
  simpa only [h1, sub_add_cancel] using hx.add_const ((P.problem c).equation z x)

end Family

end FurtherProofs.Orbifold
