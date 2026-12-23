/-
Averages of connections at a point over the connections modulo gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointConnection

/-!
# Averages of connections at a point

The connections on the fibre at a point over the connections modulo gauge are an affine space.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection.average`: the average with given
  weights.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T} {𝒟 𝒟' : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {x : M}

/-- A connection over fewer connections. -/
def mono (θ : F.PointConnection 𝒟 x) (h : 𝒟' ⊆ 𝒟) : F.PointConnection 𝒟' x where
  form := θ.form
  curvature := θ.curvature
  support := θ.support
  contDiffOn hU hB h' := θ.contDiffOn hU hB (h'.mono_right h)
  curvature_eq hU hB h' := θ.curvature_eq hU hB (h'.mono_right h)
  form_gaugeTransform hA := θ.form_gaugeTransform (h hA)
  curvature_gaugeTransform hA := θ.curvature_gaugeTransform (h hA)
  form_covForm hA := θ.form_covForm (h hA)
  curvature_eq_zero hA := θ.curvature_eq_zero (h hA)
  form_congr := θ.form_congr
  curvature_congr := θ.curvature_congr

/-- The connections are the same, over perhaps different sets of connections. -/
structure Agrees (θ : F.PointConnection 𝒟 x) (θ' : F.PointConnection 𝒟' x) : Prop where
  form_eq : θ.form = θ'.form
  curvature_eq : θ.curvature = θ'.curvature
  support_eq : θ.support = θ'.support

theorem Agrees.trans {𝒟'' : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {θ : F.PointConnection 𝒟 x}
    {θ' : F.PointConnection 𝒟' x} {θ'' : F.PointConnection 𝒟'' x} (h : θ.Agrees θ')
    (h' : θ'.Agrees θ'') : θ.Agrees θ'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2, h.3.trans h'.3⟩

theorem mono_agrees (θ : F.PointConnection 𝒟 x) (h : 𝒟' ⊆ 𝒟) : (θ.mono h).Agrees θ :=
  ⟨rfl, rfl, rfl⟩

variable {ι : Type*} [Fintype ι]

private theorem parameterForm_sum (w : ι → ℝ) (θ : ι → F.PointConnection 𝒟 x) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    parameterForm (fun A => ∑ i, w i • (θ i).form A) B =
      fun p => ∑ i, w i • parameterForm (θ i).form B p := by
  ext p v : 2
  simp [parameterForm]

/-- The curvature of an average of connections. -/
def averageCurvature (w : ι → ℝ) (θ : ι → F.PointConnection 𝒟 x)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) [⋀^Fin 2]→ₗ[ℝ] ℍ[ℝ] :=
  let square (f : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ]) :=
    alternate ((LinearMap.mul ℝ ℍ[ℝ]).compl₁₂ f f)
  ∑ i, w i • ((θ i).curvature A - square ((θ i).form A)) + square (∑ i, w i • (θ i).form A)

theorem averageCurvature_apply (w : ι → ℝ) (θ : ι → F.PointConnection 𝒟 x)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (b : Fin 2 → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    averageCurvature w θ A b =
      ∑ i, w i • ((θ i).curvature A b - ⁅(θ i).form A (b 0), (θ i).form A (b 1)⁆) +
        ⁅∑ i, w i • (θ i).form A (b 0), ∑ i, w i • (θ i).form A (b 1)⁆ := by
  refine congrArg₂ (· + ·) ((map_sum (AddMonoidHom.mk' (fun Ω : (M → PiLp 2 fun _ : Fin n =>
    ℍ[ℝ]) [⋀^Fin 2]→ₗ[ℝ] ℍ[ℝ] => Ω b) fun _ _ => rfl) _ _).trans ?_) ?_
  · exact Finset.sum_congr rfl fun i _ => congrArg (fun q => w i • ((θ i).curvature A b - q))
      (alternate_apply _ _)
  · exact (alternate_apply _ _).trans (by simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearMap.sum_apply, LinearMap.smul_apply, Ring.lie_def])

/-- **The average of connections** with the weights `w`. -/
def average (w : ι → ℝ) (θ : ι → F.PointConnection 𝒟 x) (hw : 𝒟.Nonempty → ∑ i, w i = 1) :
    F.PointConnection 𝒟 x where
  form A := ∑ i, w i • (θ i).form A
  curvature := averageCurvature w θ
  support := ⋃ i, (θ i).support
  contDiffOn hU hB h𝒟 := by
    rw [parameterForm_sum]
    exact ContDiffOn.sum fun i _ => ((θ i).contDiffOn hU hB h𝒟).const_smul (w i)
  curvature_eq {P _ _ _ U B} hU hB h𝒟 p hp v := by
    have h1 (i : ι) : HasFDerivAt (parameterForm (θ i).form B)
        (fderiv ℝ (parameterForm (θ i).form B) p) p :=
      (((θ i).contDiffOn hU hB h𝒟).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
        |>.hasFDerivAt
    have h2 : fderiv ℝ (fun q => ∑ i, w i • parameterForm (θ i).form B q) p = _ :=
      (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (h1 i).const_smul (w i)).fderiv
    have h3 (i : ι) := (θ i).curvature_eq hU hB h𝒟 p hp v
    have h4 (i : ι) (w : P) : (θ i).form (B p) (variation B p w) = parameterForm (θ i).form B p w :=
      rfl
    simp only [localCurvature, fderivWithin_univ] at h3 ⊢
    simp only [averageCurvature_apply, h3, h4, parameterForm_sum, h2]
    simp [Ring.lie_def, smul_sub]
  form_gaugeTransform {A b u} hA hA' hu hb := by
    simp [(θ _).form_gaugeTransform hA hA' hu hb, Finset.mul_sum, Finset.sum_mul]
  curvature_gaugeTransform {A u b} hA hA' hu hb := by
    have h0 := ne_zero_of_mem_gaugeGroup hu x
    have h1 (a b : ℍ[ℝ]) : ⁅(u x)⁻¹ * a * u x, (u x)⁻¹ * b * u x⁆ = (u x)⁻¹ * ⁅a, b⁆ * u x := by
      simp only [Ring.lie_def, mul_assoc, mul_inv_cancel_left₀ h0, mul_sub, sub_mul]
    have h2 (f : ι → ℍ[ℝ]) : ∑ i, w i • ((u x)⁻¹ * f i * u x) =
        (u x)⁻¹ * (∑ i, w i • f i) * u x := by simp [Finset.mul_sum, Finset.sum_mul]
    simp only [averageCurvature_apply, (θ _).curvature_gaugeTransform hA hA' hu hb,
      (θ _).form_gaugeTransform hA hA' hu (hb _), h1, h2, ← mul_sub, ← sub_mul, ← mul_add,
      ← add_mul]
  form_covForm {A ξ} hA hA' hξ hξ' := by
    simp [(θ _).form_covForm hA hA' hξ hξ', ← Finset.sum_smul, hw ⟨A, hA⟩]
  curvature_eq_zero {A ξ b i} hA hA' hξ hξ' hb := by
    have h1 (j) : (θ j).form A (b i) = ξ x := by rw [hb, (θ j).form_covForm hA hA' hξ hξ']
    have h2 : ∑ i, w i • ξ x = ξ x := by rw [← Finset.sum_smul, hw ⟨A, hA⟩, one_smul]
    have h3 (f : ι → ℍ[ℝ]) : ∑ i, w i • ⁅ξ x, f i⁆ = ⁅ξ x, ∑ i, w i • f i⁆ := by
      simp [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, smul_sub]
    have h4 (f : ι → ℍ[ℝ]) : ∑ i, w i • ⁅f i, ξ x⁆ = ⁅∑ i, w i • f i, ξ x⁆ := by
      simp [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, smul_sub]
    rw [averageCurvature_apply]
    match i, h1 with
    | 0, h1 => simp [(θ _).curvature_eq_zero hA hA' hξ hξ' hb, h1, h2, h3]
    | 1, h1 => simp [(θ _).curvature_eq_zero hA hA' hξ hξ' hb, h1, h2, h4]
  form_congr {A A' b b'} hA hb := by
    have h (i) : (θ i).support ⊆ ⋃ i, (θ i).support := subset_iUnion (fun i => (θ i).support) i
    simp [fun i => (θ i).form_congr (hA.mono (h i)) (hb.mono (h i))]
  curvature_congr {A A' b b'} hA hb := by
    have h (i) : (θ i).support ⊆ ⋃ i, (θ i).support := subset_iUnion (fun i => (θ i).support) i
    simp only [averageCurvature_apply, fun i => (θ i).curvature_congr (hA.mono (h i))
      fun j => (hb j).mono (h i), fun i j => (θ i).form_congr (hA.mono (h i)) ((hb j).mono (h i))]

/-- An average with only one weight. -/
theorem average_agrees [Subsingleton ι] {w : ι → ℝ} {θ : ι → F.PointConnection 𝒟 x} {i : ι}
    (hi : w i = 1) :
    (average w θ fun _ => (Fintype.sum_subsingleton w i).trans hi).Agrees (θ i) where
  form_eq := funext fun A => (Fintype.sum_subsingleton _ i).trans (by rw [hi, one_smul])
  curvature_eq := funext fun A => AlternatingMap.ext fun b => by
    refine (averageCurvature_apply _ _ _ _).trans ?_
    simp only [Fintype.sum_subsingleton _ i, hi, one_smul, sub_add_cancel]
  support_eq := ciSup_subsingleton i fun i => (θ i).support

end FurtherProofs.InstantonKnot.QuaternionBundle.PointConnection
