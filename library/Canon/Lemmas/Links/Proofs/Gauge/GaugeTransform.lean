import Canon.Lemmas.SharedLemmasB.GaugeTransformation
import Canon.Lemmas.Links.Proofs.Gauge.SpecialUnitary
import Canon.Other.Proofs.Manifold.GaugeTransformation

/-!
# Gauge transformations of connections on a trivial bundle with group `SU(n)`

A gauge transformation `g` carries a connection `A` on a trivial bundle to `g⁻¹ A g + g⁻¹ dg`. For
every Lie group this is `LieGroup.gaugeTransform`, of one-forms with values in the Lie algebra, and
for the group `SU(n)` it is also `Canon.gaugeTransform`, of one-forms with values in the matrices.
The group `SU(n)` is a Lie group by `Published.Links.SpecialUnitary.lieGroup`, and its Lie algebra
consists of the skew Hermitian matrices of trace zero. Here the two transformations are identified.

## Main definitions

* `Published.Links.GaugeTransform.matrixForm`: a one-form with values in the Lie algebra of `SU(n)`,
  with values in the matrices.

## Main results

* `Published.Links.GaugeTransform.isGaugeTransformation_iff`: the gauge transformations in the sense
  of `Canon.IsGaugeTransformation` are the smooth maps to the Lie group `SU(n)`.
* `Published.Links.GaugeTransform.exists_matrixForm_eq_iff`: the one-forms with values in the skew
  Hermitian matrices of trace zero are the ones with values in the Lie algebra.
* `Published.Links.GaugeTransform.gaugeTransform_matrixForm`: the two transformations agree.
-/

open FurtherTheory.Faithful Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Published.Links.GaugeTransform

attribute [local instance] SpecialUnitary.chartedSpace SpecialUnitary.lieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- A one-form with values in the Lie algebra of `SU(n)` as a one-form with values in the
matrices. -/
def matrixForm (A : ∀ x : M, TangentSpace I x →L[ℝ]
    GroupLieAlgebra 𝓘(ℝ, suAlgebra n) (specialUnitaryGroup (Fin n) ℂ)) :
    Canon.MatrixOneForm I M n := fun x =>
  (suAlgebra n).subtype ∘ₗ (A x).toLinearMap

/-- Different one-forms with values in the Lie algebra have different matrices. -/
theorem matrixForm_injective : Function.Injective (matrixForm (I := I) (M := M) (n := n)) :=
  fun _ _ h => funext fun x => ContinuousLinearMap.ext fun v =>
    Subtype.ext (LinearMap.congr_fun (congrFun h x) v)

/-- The one-forms with values in the Lie algebra of `SU(n)` are those whose values are skew
Hermitian matrices of trace zero. -/
theorem exists_matrixForm_eq_iff [FiniteDimensional ℝ E] {B : Canon.MatrixOneForm I M n} :
    (∃ A, matrixForm A = B) ↔ ∀ x v, (B x v)ᴴ = -B x v ∧ (B x v).trace = 0 := by
  constructor
  · rintro ⟨A, rfl⟩ x v
    exact (A x v).2
  · intro h
    let A (x : M) : E →ₗ[ℝ] suAlgebra n := LinearMap.codRestrict (suAlgebra n) (B x) (h x)
    exact ⟨fun x => (A x).toContinuousLinearMap, rfl⟩

/-- An entry of a matrix, as a continuous linear function. -/
def entry (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

/-- A matrix-valued function is smooth exactly when its entries are. -/
theorem contMDiff_matrix_iff {g : M → Matrix (Fin n) (Fin n) ℂ} :
    ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ g ↔
      ∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => g x i j := by
  refine ⟨fun h i j => (entry i j).contMDiff.comp h, fun h => ?_⟩
  have h' : ContMDiff I 𝓘(ℝ, Fin n → Fin n → ℂ) ∞ fun x i j => g x i j :=
    contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 (h i)
  exact (LinearMap.toContinuousLinearMap
    (Matrix.ofLinearEquiv ℝ : (Fin n → Fin n → ℂ) ≃ₗ[ℝ] _).toLinearMap).contMDiff.comp h'

/-- The smooth maps to the Lie group `SU(n)` are the gauge transformations
`Canon.IsGaugeTransformation`. -/
theorem isGaugeTransformation_iff [IsManifold I ∞ M] {g : M → Matrix (Fin n) (Fin n) ℂ} :
    Canon.IsGaugeTransformation I g ↔
      ∃ u : C^∞⟮I, M; 𝓘(ℝ, suAlgebra n), specialUnitaryGroup (Fin n) ℂ⟯, ∀ x, g x = (u x).1 := by
  constructor
  · intro h
    exact ⟨⟨fun x => ⟨g x, h.mem x⟩, SpecialUnitary.contMDiff_iff.2
      (contMDiff_matrix_iff.2 h.smooth)⟩, fun _ => rfl⟩
  · rintro ⟨u, hu⟩
    obtain rfl : g = fun x => (u x).1 := funext hu
    exact ⟨fun x => (u x).2, contMDiff_matrix_iff.1 (SpecialUnitary.contMDiff_iff.1 u.contMDiff)⟩

/-- The derivative of a smooth matrix-valued function, taken entry by entry. -/
theorem matrixDifferential_apply {g : M → Matrix (Fin n) (Fin n) ℂ} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x) (v : TangentSpace I x) :
    Canon.matrixDifferential I g x v =
      NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x v) := by
  refine Matrix.ext fun i j => ?_
  have h := ((entry i j).hasFDerivAt.hasMFDerivAt.comp x hg.hasMFDerivAt).mfderiv
  exact congrArg (fun L : E →L[ℝ] ℂ => L v) h

/-- **The gauge transformations agree.** For the Lie group `SU(n)`, every one-form `A` on `M` with
values in its Lie algebra and every smooth map `g` from `M` to it, `Canon.gaugeTransform` carries
the matrices of `A` to those of `LieGroup.gaugeTransform`. -/
theorem gaugeTransform_matrixForm [IsManifold I ∞ M] (A : ∀ x : M, TangentSpace I x →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, suAlgebra n) (specialUnitaryGroup (Fin n) ℂ))
    (g : C^∞⟮I, M; 𝓘(ℝ, suAlgebra n), specialUnitaryGroup (Fin n) ℂ⟯) :
    Canon.gaugeTransform (fun x => (g x).1) (matrixForm A) =
      matrixForm (LieGroup.gaugeTransform 𝓘(ℝ, suAlgebra n) I A g) := by
  funext x
  refine LinearMap.ext fun v => ?_
  have h := SharedLemmasB.mfderiv_gaugeTransform
    (ρ := (specialUnitaryGroup (Fin n) ℂ).subtype) SpecialUnitary.contMDiff_coe A g x v
  have hg := (SpecialUnitary.contMDiff_iff.1 g.contMDiff x).mdifferentiableAt (by simp)
  show (g x).1ᴴ * ((matrixForm A x v) * (g x).1 + Canon.matrixDifferential I _ x v) = _
  rw [matrixDifferential_apply hg, mul_add, ← mul_assoc]
  refine (congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => (g x).1ᴴ * X * (g x).1 + _)
    (SpecialUnitary.mfderiv_coe_one (A x v)).symm).trans
      (h.symm.trans (SpecialUnitary.mfderiv_coe_one _))

end Published.Links.GaugeTransform
