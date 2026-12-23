/-
The bilinear form of a linear functional on an algebra, and wedge products combined with it.
-/
import Canon.Lemmas.Gauge.ChernSimons.Form

/-!
# The bilinear form `τ (X Y)`

A continuous real-linear map `τ` on a normed algebra gives the bilinear map `(X, Y) ↦ τ (X Y)`
(`Gauge.mulForm`).  The wedge product of forms combined with it is `τ` of the wedge product
combined with the multiplication, so that for a connection `A` with values in matrices

`⟨A ∧ dA⟩ + κ ⟨A ∧ (A ∧ A)⟩ = τ (A ∧ dA + κ A ∧ A ∧ A)`

(`Gauge.Connection.wedgeOne_mulForm_add_smul`), the form `Gauge.Connection.csFormOf`.  The wedge
product is homogeneous in the bilinear map (`Gauge.wedgeOne_smul_bilin`).
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bilinear map `(X, Y) ↦ τ (X Y)` of a continuous real-linear map `τ` on a normed
algebra. -/
def mulForm (τ : 𝔸 →L[ℝ] F) : 𝔸 →L[ℝ] 𝔸 →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ 𝔸 𝔸 F τ) ∘L (ContinuousLinearMap.mul ℝ 𝔸)

/-- The value of `mulForm τ` on `X` and `Y` is `τ (X * Y)`. -/
theorem mulForm_apply (τ : 𝔸 →L[ℝ] F) (X Y : 𝔸) : mulForm τ X Y = τ (X * Y) := rfl

/-- The wedge product of a one-form and a form combined with the bilinear map `τ (X Y)` is `τ`
of their wedge product combined with the multiplication. -/
theorem wedgeOne_mulForm (τ : 𝔸 →L[ℝ] F) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) (x : M) :
    Manifold.wedgeOne I (mulForm τ) α β x =
      τ.compContinuousAlternatingMap
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) α β x) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.wedgeOne_apply]
  show _ = τ (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ 𝔸) α β x v)
  rw [Manifold.wedgeOne_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl

/-- The wedge product combined with a multiple `c B` of a bilinear map is `c` times the wedge
product combined with `B`. -/
theorem wedgeOne_smul_bilin {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    (c : ℝ) (B : V₁ →L[ℝ] V₂ →L[ℝ] V₃) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V₁)
    (β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V₂) (x : M) :
    Manifold.wedgeOne I (c • B) α β x = c • Manifold.wedgeOne I B α β x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.wedgeOne_apply]
  show _ = c • Manifold.wedgeOne I B α β x v
  rw [Manifold.wedgeOne_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm c]
  rfl

variable [IsManifold I ∞ M] {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- For a connection `A` with values in matrices, the three-form
`⟨A ∧ dA⟩ + κ ⟨A ∧ (A ∧ A)⟩` of the bilinear form `⟨X, Y⟩ = τ (X Y)` is the form
`τ (A ∧ dA + κ A ∧ A ∧ A)`. -/
theorem Connection.wedgeOne_mulForm_add_smul (τ : Matrix (Fin n) (Fin n) ℂ →L[ℝ] F) (κ : ℝ)
    (A : Connection I M G) :
    Manifold.wedgeOne I (mulForm τ) A.toFun (Manifold.extDeriv I A.toFun) +
        κ • Manifold.wedgeOne I (mulForm τ) A.toFun
          (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
            A.toFun) =
      A.csFormOf τ κ := by
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  show Manifold.wedgeOne I (mulForm τ) A.toFun (Manifold.extDeriv I A.toFun) x v +
      κ • Manifold.wedgeOne I (mulForm τ) A.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
          A.toFun) x v = τ (_ + κ • _)
  rw [wedgeOne_mulForm, wedgeOne_mulForm, map_add, map_smul]
  rfl

end Gauge
