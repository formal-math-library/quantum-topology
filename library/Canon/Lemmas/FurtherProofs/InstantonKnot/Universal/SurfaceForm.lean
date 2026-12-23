/-
The two-form of a surface on the irreducible connections of a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BasicForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PairForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointFormChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Values

/-!
# The two-form of a surface

The slant product of the universal four-form with a closed form of degree `n - 2` on a closed
manifold of dimension `n`, which is three or four, is a two-form on the irreducible connections.  It
is closed and it comes from the connections modulo gauge.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.surfaceForm F β`: the two-form.
* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugePrimitive F β`: a one-form whose exterior
  derivative is the sum of the two-form and a multiple of the integral of `β ∧ ⟪b ∧ c⟫`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isExtDeriv_surfaceForm`: it is closed.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isBasic_surfaceForm`: it is basic.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}

section Definitions

variable (F : QuaternionBundle T) (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ)

/-- The pairing with the product of `β` and the curvature at `x`. -/
def curvaturePairing (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) : (M → ℍ[ℝ]) →ₗ[ℝ] ℝ :=
  (∑ i, ∑ j, β x i j • innerₗ ℍ[ℝ] (F.curvature A i j x)) ∘ₗ LinearMap.proj x

/-- The integral of the product of `β` with the pairing of the vertical part and the curvature. -/
def gaugePrimitive : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 1 :=
  .ofLinear fun A => linearIntegral T.volume ∘ₗ
    LinearMap.pi fun x => F.curvaturePairing β A x ∘ₗ F.gaugeMap A

/-- The two-form of the surface which is dual to `β`. -/
def surfaceForm : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) 2 :=
  .integral T.volume fun x A => (F.curvaturePairing β A x).compAlternatingMap
    (F.horizontalCurvatureForm A) - alternate (∑ i, ∑ j, β x i j • (innerₗ ℍ[ℝ]).compl₁₂
      (componentAt x i ∘ₗ F.horizontalMap A) (componentAt x j ∘ₗ F.horizontalMap A))

end Definitions

variable {F : QuaternionBundle T} {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} [I.Boundaryless] [T2Space M] [T.HasGreen]
  (hβ : IsClosedBivector T β)
include hβ

/-- **The values of the form of a surface.** -/
theorem surfaceForm_apply (hA : A ∈ F.irreducibles)
    (b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : F.surfaceForm β A b = ∫ x, ∑ i, ∑ j, β x i j *
      (⟪F.horizontalCurvatureForm A b x, F.curvature A i j x⟫ -
        2 * ⟪F.horizontalMap A (b 0) x i, F.horizontalMap A (b 1) x j⟫) ∂T.volume := by
  have hs (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) := (isConnection_horizontalMap hA b).1
  have h1 := hβ.integrable (F.isParallelPairing_innerForm.forms.isSmooth
    (isSmooth_green (F := F) (A := A) fun x => (2 : ℝ) •
      ∑ i, ⁅F.horizontalMap A (b 0) x i, F.horizontalMap A (b 1) x i⁆)
        (isSmooth_curvatureForm hA.1.1))
  have h2 := (integrable_pair hβ (hs (b 0)) (hs (b 1))).const_mul 2
  have h3 (x : M) : ((F.curvaturePairing β A x).compAlternatingMap
    (F.horizontalCurvatureForm A) - alternate (∑ i, ∑ j, β x i j • (innerₗ ℍ[ℝ]).compl₁₂
      (componentAt x i ∘ₗ F.horizontalMap A) (componentAt x j ∘ₗ F.horizontalMap A))) b =
        ∑ i, ∑ j, β x i j * (⟪F.horizontalCurvatureForm A b x, F.curvature A i j x⟫ -
          2 * ⟪F.horizontalMap A (b 0) x i, F.horizontalMap A (b 1) x j⟫) := by
    have h4 (b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : (∑ i, ∑ j, β x i j • (innerₗ ℍ[ℝ]).compl₁₂
        (componentAt x i ∘ₗ F.horizontalMap A) (componentAt x j ∘ₗ F.horizontalMap A)) b c =
          ∑ i, ∑ j, β x i j * ⟪F.horizontalMap A b x i, F.horizontalMap A c x j⟫ := by
      simp [componentAt]
    have h5 : F.curvaturePairing β A x (F.horizontalCurvatureForm A b) =
        ∑ i, ∑ j, β x i j * ⟪F.horizontalCurvatureForm A b x, F.curvature A i j x⟫ := by
      simp [curvaturePairing, real_inner_comm]
    rw [AlternatingMap.sub_apply, LinearMap.compAlternatingMap_apply, h5, alternate_apply, h4, h4,
      sum_pair_swap hβ (F.horizontalMap A (b 0)) (F.horizontalMap A (b 1))]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
    ring
  refine (SectionForm.integral_apply ?_).trans (integral_congr_ae (ae_of_all _ h3))
  refine (h1.sub h2).congr (ae_of_all _ fun x => Eq.trans ?_ (h3 x).symm)
  rw [horizontalCurvatureForm_apply hA]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum]
  rfl

/-- The form of a surface on smooth tangent vectors. -/
theorem surfaceForm_eq_surfaceValue (hA : A ∈ F.irreducibles)
    {b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : ∀ i, F.IsConnection (b i)) :
    F.surfaceForm β A b = F.surfaceValue A β (b 0) (b 1) := by
  have h i : F.horizontalMap A (b i) = F.horizontalPart A (b i) := by
    rw [horizontalMap_apply hA, smoothPart_apply (hb i)]
  rw [surfaceForm_apply hβ hA, horizontalCurvatureForm_apply hA, h, h]
  rfl

theorem gaugePrimitive_apply (hA : A ∈ F.irreducibles) (b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (linearIntegral T.volume ∘ₗ LinearMap.pi fun x => F.curvaturePairing β A x ∘ₗ F.gaugeMap A) b =
      ∫ x, ∑ i, ∑ j, β x i j * ⟪F.gaugeMap A b x, F.curvature A i j x⟫ ∂T.volume := by
  have h1 := hβ.integrable (F.isParallelPairing_innerForm.forms.isSmooth
    (isSmooth_green (F := F) (A := A) (F.covDivergence A (F.smoothPart b)))
      (isSmooth_curvatureForm hA.1.1))
  rw [gaugeMap_apply hA]
  refine (congrArg (linearIntegral T.volume) (funext fun x => ?_)).trans (linearIntegral_apply h1)
  rw [LinearMap.pi_apply, LinearMap.comp_apply, gaugeMap_apply hA]
  simp [curvaturePairing, real_inner_comm, gaugePart]

/-- **The exterior derivative** of the pairing of the vertical part with the curvature. -/
theorem isExtDeriv_gaugePrimitive [SigmaCompactSpace M] :
    F.forms.IsExtDeriv F.irreducibles (F.gaugePrimitive β)
    (F.surfaceForm β + (2 : ℝ) • pairForm T β) := by
  refine MetricBundle.isExtDeriv_ofLinear fun {P _ _ _ U B} hU hB hB' => ?_
  have hΘ := isSmoothFamily_gaugeForm hU hB (fun _ hp => (hB' hp).1.2) fun _ hp => (hB' hp).2
  refine ⟨fun w p => F.slantPrimitive β B (F.gaugeForm B) p w, fun w p hp => ?_, fun w => ?_,
    fun p hp v w => ?_⟩
  · rw [gaugePrimitive_apply hβ (hB' hp), gaugeMap_variation hU hB hB' hp]
    rfl
  · have h := (F.isParallelPairing_innerForm.forms.isSmoothFamily (hΘ w)
      (isSmoothFamily_curvatureForm hU hB)).contDiffOn_integral_inner hU hβ.isSmooth
        hβ.hasCompactSupport
    simp only [inner_eq_sum_mul] at h
    exact h
  · have h1 : F.slantForm β B (F.gaugeForm B) p v w = F.surfaceForm β (B p)
        ![variation B p v, variation B p w] := by
      have h := horizontalCurvatureForm_variation hU hB hB' hp ![v, w]
      have h' : (fun i => variation B p (![v, w] i)) = ![variation B p v, variation B p w] :=
        funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      rw [surfaceForm_apply hβ (hB' hp), ← h', h]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, horizontalMap_variation hU hB hB' hp]
      rfl
    have h2 : pairForm T β (B p) ![variation B p v, variation B p w] = _ :=
      pairForm_apply hβ ((hB.fderiv hU v).isSmooth hp) ((hB.fderiv hU w).isSmooth hp) (B p)
    rw [slantForm_eq hβ hU hB hΘ hp v w] at h1
    show _ = F.surfaceForm β (B p) _ + 2 * pairForm T β (B p) _
    rw [← h1, h2]
    ring

/-- **The form of a surface is closed.** -/
theorem isExtDeriv_surfaceForm [SigmaCompactSpace M] :
    F.forms.IsExtDeriv F.irreducibles (F.surfaceForm β) 0 := by
  have h := (isExtDeriv_gaugePrimitive (F := F) hβ).closed.add
    (((isExtDeriv_pairForm (F := F) hβ).mono (subset_univ _)).const_smul (-2))
  simpa using h

/-- **The form of a surface is basic.** -/
theorem isBasic_surfaceForm : F.IsBasic F.irreducibles (F.surfaceForm β) where
  apply_gaugeTransform {A u a} hA hA' hu ha := by
    have h0 := ne_zero_of_mem_gaugeGroup hu
    rw [surfaceForm_apply hβ (mem_irreducibles_gaugeTransform hA hu), surfaceForm_apply hβ hA,
      horizontalMap_gaugeTransform hA hu (ha 0), horizontalMap_gaugeTransform hA hu (ha 1),
      horizontalCurvatureForm_gaugeTransform hA hu ha]
    simp only [curvature_gaugeTransform (hA.1.1.isDiffAt _) (hu.1.isSmoothAt _) (h0 _), conjForm,
      inner_conj (h0 _)]
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha := by
    have h1 : F.horizontalMap A (a i) = 0 := (congrArg _ ha).trans (horizontalMap_covForm hA hξ hξ')
    have h2 (x : M) (j k : Fin n) :
        ⟪F.horizontalMap A (a 0) x j, F.horizontalMap A (a 1) x k⟫ = 0 := by
      fin_cases i
      · exact (congrArg (fun b => ⟪b x j, _⟫) h1).trans (inner_zero_left _)
      · exact (congrArg (fun b => ⟪_, b x k⟫) h1).trans (inner_zero_right _)
    rw [surfaceForm_apply hβ hA, horizontalCurvatureForm_eq_zero hA h1]
    simp [h2]

end FurtherProofs.InstantonKnot.QuaternionBundle
