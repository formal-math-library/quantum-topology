import Canon.Lemmas.StatementNotions.TubaWenzl.HasParameters
import Canon.Published3.KazhdanWenzl.Parameters

/-!
# The parameters of a labelled braided category

A braided category whose objects are labelled by Young diagrams has the parameters `(q, r)` with the
twist `γ` in the sense of `StatementNotions.HasParameters` when the braiding of the object of one box
has the eigenvalues `γ q`, `-γ q⁻¹` and `γ r⁻¹`.  The official notion multiplies the braiding by the
fourth root of unity instead, so it takes `γ⁻¹`.  The scalar `γ² d` of the self-duality is the
official `TubaWenzl.IsSelfDualityScalar`.

## Main result

* `Published3.Links.BraidingParameters.hasParameters_iff`
-/

open CategoryTheory TubaWenzl TensorCat

namespace Published3.Links.BraidingParameters

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The braiding has the eigenvalue `γ a` exactly when `γ⁻¹` times the braiding has the eigenvalue
`a`. -/
theorem eq_smul_iff {X W : C} {γ : ℂ} (hγ : γ ≠ 0) (a : ℂ) :
    rSymbol ℂ X X W = (γ * a) • LinearMap.id ↔ γ⁻¹ • rSymbol ℂ X X W = a • LinearMap.id := by
  rw [inv_smul_eq_iff₀ hγ, smul_smul]

/-- **The parameters agree.**  For a fourth root of unity `γ` the category has the parameters of `P`
with the twist `γ` exactly when it has the official parameters with the root `γ⁻¹` and the scalar
`γ² d` of the self-duality. -/
theorem hasParameters_iff (X : YoungDiagram → C) (P : Param ℂ) {γ : ℂ} (hγ : γ ^ 4 = 1) :
    StatementNotions.HasParameters X P γ ↔
      Published3.TubaWenzl.HasParameters (X oneBox) (X twoRow) (X twoCol) (P.q : ℂ) P.r γ⁻¹ ∧
        IsSelfDualityScalar ℂ (X oneBox) (γ ^ 2 * P.d) := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    norm_num at hγ
  have h1 : γ⁻¹ ^ 4 = 1 := by rw [inv_pow, hγ, inv_one]
  rw [StatementNotions.HasParameters, HasEigenvalues, Published3.TubaWenzl.HasParameters,
    neg_mul_comm, eq_smul_iff h0, eq_smul_iff h0, eq_smul_iff h0]
  exact and_congr_left' (and_iff_right h1).symm

end Published3.Links.BraidingParameters
