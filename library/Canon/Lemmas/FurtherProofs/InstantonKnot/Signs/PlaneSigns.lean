/-
Invariant orientations over closed four-manifolds with two parallel vector fields.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyVelocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactor

/-!
# Orientations over products with a flat plane

On the product of a surface and a flat plane there is a parallel self-dual two-form of length one.
The product with it is a complex structure, and over a closed manifold the linearised equations are
complex linear up to compact operators.  So they have an orientation which gauge transformations
keep.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.exists_isInvariant`: **invariant
  orientations**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace IsAlmostComplex approximable
  mem_approximable_of_isCompactOperator)
open FurtherProofs.InstantonKnot.MetricBundle (pairJets coeFn_jetValue_pairJets trivial)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The self-dual two-form which is the sum of the areas of the surface and of the plane. -/
private def areaForm : PiLp 2 fun _ : Fin 4 => ℝ := WithLp.toLp 2 ![0, 1, 0, 0]

private theorem imaginaryProduct_areaForm (a : ImaginaryForm 4) :
    imaginaryProduct areaForm (imaginaryProduct areaForm a) = -a := by
  rw [imaginaryProduct_imaginaryProduct rfl, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
  simp [areaForm]

private theorem isAlmostComplex_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (J : X →L[ℝ] X) (J' : Y →L[ℝ] Y) :
    IsAlmostComplex J J' 0 := by
  rw [IsAlmostComplex, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, sub_self]
  exact zero_mem _

/-- Gauge transformations are linear for the product with two-forms. -/
private theorem conjugate_imaginaryProduct {M : Type*} (u : M → ℍ[ℝ]) (x : M)
    (w : PiLp 2 fun _ : Fin 4 => ℝ) (a : ImaginaryForm 4) :
    conjugate u x (imaginaryProduct w a) = imaginaryProduct w (conjugate u x a) :=
  toForm.injective <| by
    rw [toForm_conjugate, toForm_imaginaryProduct, toForm_imaginaryProduct, toForm_conjugate]
    refine PiLp.ext fun i => ?_
    change u x * (∑ k, productMatrix w i k • toForm a k) * (u x)⁻¹ =
      ∑ k, productMatrix w i k • (u x * toForm a k * (u x)⁻¹)
    simp [Finset.mul_sum, Finset.sum_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ : M → ℝ}

/-- The two-form is parallel. -/
private theorem areaForm_mem_parallelSections (hT : T.HasPlaneFactor κ) :
    (fun _ : M => areaForm) ∈ (trivial T ℝ).values.parallelSections := by
  have h1 : IsParallel (trivial T ℝ).values (trivial T ℝ)
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1 : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] ℝ) :=
    hT.isParallel_values_proj_one _
  have h2 : ContinuousLinearMap.adjoint
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 1 : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] ℝ) 1 = areaForm :=
    ext_inner_right ℝ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, Fin.sum_univ_four]
      simp [areaForm]
  exact h2 ▸ h1.adjoint.mem_parallelSections (w := fun _ => 1)
    ⟨MetricBundle.isSmooth_trivial.2 contMDiff_const, funext fun x => PiLp.ext fun i =>
      (MetricBundle.deriv_trivial i _ x).trans (frameDeriv_fun_const _ _ _ _)⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [T2Space M] [CompactSpace M] {F : QuaternionBundle T}

/-- The linearised equations are complex linear for the product with a parallel two-form, up to
compact operators. -/
private theorem isAlmostComplex_fieldOperator {w : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (hp : w ∈ (trivial T ℝ).values.parallelSections) (hw : (trivial T ℝ).values.IsBounded w)
    {P : Perturbation F} {z : Unit × (M → FormSpace)}
    {K : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hK : K = P.problem.fieldOperator z) :
    IsAlmostComplex (pairJets F.isParallelPairing_imaginaryProduct hw)
      (fieldMulL T.volume _ (hw.memLp imaginaryProduct)) K := by
  by_cases hz : F.theory.IsField z.2
  · obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
    have h0 : IsAlmostComplex (pairJets F.isParallelPairing_imaginaryProduct hw)
        (fieldMulL T.volume _ (hw.memLp imaginaryProduct))
        (F.imaginaryForms.diracOperator imaginarySymbol 0) := by
      refine (congrArg (· ∈ approximable _ _) (ContinuousLinearMap.ext fun u => ?_)).mp
        (zero_mem (approximable _ _))
      refine (sub_eq_zero.2 ((MetricBundle.diracOperator_pairJets _
        (fun i w a => imaginarySymbol_imaginaryProduct w i a) hw u).trans
          (add_eq_left.2 (Lp.ext ?_)))).symm
      filter_upwards [coeFn_fieldMulL (hw.memLp_gradient
        (symbolPairing imaginarySymbol imaginaryProduct)) (F.imaginaryForms.jetValue u),
        Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h2 h3
      rw [h2, h3, hp.2]
      simp
    have h2 : P.HasCompactDomain := ⟨univ, isCompact_univ, fun f h hf =>
      congrArg P.majorant.toFun ((eqOn_univ f h).1 hf)⟩
    obtain ⟨B, hB⟩ : ∃ B, F.deformationOperator hz.1 hz.2 =
      F.imaginaryForms.diracOperator imaginarySymbol B := ⟨_, rfl⟩
    have h3 : K - F.imaginaryForms.diracOperator imaginarySymbol 0 =
        B ∘L F.imaginaryForms.jetValue + P.jetDeriv hz.1 hC 0 := by
      rw [hK.trans (Perturbation.fieldOperator_eq_sliceDeriv hz hC)]
      refine ContinuousLinearMap.ext fun u => ?_
      simp [Perturbation.sliceDeriv, hB, MetricBundle.diracOperator_eq_add (B := B)]
      abel
    refine h0.of_sub_mem (mem_approximable_of_isCompactOperator ?_)
    rw [h3]
    exact (F.imaginaryForms.isCompactOperator_jetValue.clm_comp B).add
      (h2.isCompactOperator_jetDeriv hz.1 hC)
  · have h0 : P.problem.fieldOperator z = 0 := if_neg hz
    have h1 : K = 0 := ContinuousLinearMap.ext fun u => by
      rw [hK]
      exact congrArg (fun L => L u) h0
    exact h1 ▸ isAlmostComplex_zero _ _

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem conjugateLp_fieldMulL {w : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (hw : (trivial T ℝ).values.IsBounded w) (g : F.gaugeGroup)
    (v : Lp (ImaginaryForm 4) 2 T.volume) :
    QuaternionBundle.conjugateLp g (fieldMulL T.volume _ (hw.memLp imaginaryProduct) v) =
      fieldMulL T.volume _ (hw.memLp imaginaryProduct) (QuaternionBundle.conjugateLp g v) := by
  refine Lp.ext ?_
  have h2 := QuaternionBundle.coeFn_conjugateLp g
    (fieldMulL T.volume _ (hw.memLp imaginaryProduct) v)
  have h3 := coeFn_fieldMulL (hw.memLp imaginaryProduct) v
  have h4 := coeFn_fieldMulL (hw.memLp imaginaryProduct) (QuaternionBundle.conjugateLp g v)
  have h5 := QuaternionBundle.coeFn_conjugateLp g v
  filter_upwards [h2, h3, h4, h5] with x h2 h3 h4 h5
  rw [h2, h3, h4, h5]
  exact conjugate_imaginaryProduct _ _ _ _

private theorem conjugateJets_pairJets {w : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (hw : (trivial T ℝ).values.IsBounded w) (g : F.boundedGaugeGroup) (u : F.imaginaryForms.jets) :
    QuaternionBundle.conjugateJets g (pairJets F.isParallelPairing_imaginaryProduct hw u) =
      pairJets F.isParallelPairing_imaginaryProduct hw (QuaternionBundle.conjugateJets g u) := by
  have h (u : F.imaginaryForms.jets) : F.imaginaryForms.jetValue
      (pairJets F.isParallelPairing_imaginaryProduct hw u) =
        fieldMulL T.volume _ (hw.memLp imaginaryProduct) (F.imaginaryForms.jetValue u) :=
    Lp.ext ((coeFn_jetValue_pairJets F.isParallelPairing_imaginaryProduct hw u).trans
      (coeFn_fieldMulL (hw.memLp imaginaryProduct) (F.imaginaryForms.jetValue u)).symm)
  refine F.imaginaryForms.injective_jetValue ?_
  rw [Family.jetValue_conjugateJets, h, h, conjugateLp_fieldMulL hw, Family.jetValue_conjugateJets]

/-- **Invariant orientations exist** over a closed four-manifold which is locally the product of a
surface and a flat plane. -/
theorem MetricFrame.HasPlaneFactor.exists_isInvariant (hT : T.HasPlaneFactor κ)
    (P : Perturbation F) (S : Set (M → FormSpace)) :
    ∃ o : (P.family Unit).Signs S, o.IsInvariant := by
  have hp := areaForm_mem_parallelSections hT
  have hw : (trivial T ℝ).values.IsBounded fun _ => areaForm :=
    ⟨hp.1, ‖areaForm‖, fun x => ⟨le_rfl, by simp [hp.2]⟩⟩
  have hJ := MetricBundle.pairJets_comp_self F.isParallelPairing_imaginaryProduct hw fun _ =>
    imaginaryProduct_areaForm
  have hJ' := fieldMulL_comp_self (hw.memLp imaginaryProduct) fun _ => imaginaryProduct_areaForm
  refine ⟨complexOrientation hJ hJ' fun z => isAlmostComplex_fieldOperator hp hw rfl,
    fun g z z' hz hz' p q L hL i => ?_⟩
  exact (isMultiple_complexSigns (𝒟 := {corner L}) (a := QuaternionBundle.conjugateJets g)
    (b := (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv) hJ hJ'
    (conjugateJets_pairJets hw g) (conjugateLp_fieldMulL hw g.1)
    (fun T hT => hT.symm ▸ isAlmostComplex_fieldOperator hp hw hL) L rfl i).trans (one_mul _)

end FurtherProofs.InstantonKnot
