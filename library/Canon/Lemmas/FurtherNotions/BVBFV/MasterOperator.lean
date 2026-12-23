/-
The operator of the modified quantum master equation squares to zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.BoundarySquare
import Canon.Lemmas.FieldTheory.BVBFV.GaugeChange
import Canon.Lemmas.FurtherNotions.BVBFV.Laplacian

/-!
# The square of the operator of the master equation

The boundary operator `Ω` of abelian BF theory acts on the boundary fields alone and is odd, so it
anticommutes with the BV Laplacian `Δ` of the residual fields.  Both square to zero, hence so does
`ħ²Δ + Ω`.

## Main results

* `FurtherNotions.BVBFV.laplacian_boundaryOperator`: `Δ` and `Ω` anticommute.
* `FurtherNotions.BVBFV.quantumOperator_quantumOperator`: `(ħ²Δ + Ω)² = 0`.
-/

open Module

noncomputable section

namespace FurtherNotions.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

/-- The derivative of the boundary fields passes the derivative along a residual vector with the
sign of its degree. -/
theorem insertion_derivation_boundaryVectorField {g : ℤ} (v : V g)
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    insertion (leftPoint (boundaryFields P) v) ((boundaryVectorField P).derivation f) =
      koszulSign ℂ (-1) g •
        (boundaryVectorField P).derivation (insertion (leftPoint (boundaryFields P) v) f) := by
  classical
  exact funext fun l => (congrArg (· + _) DFinsupp.sum_zero_index).trans (zero_add _)

/-- **The Laplacian of the residual fields and the boundary operator anticommute.** -/
theorem laplacian_boundaryOperator (hb : IsOddSymplectic b) (ħ : ℝ)
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    laplacian b (abelianBoundaryOperator P ħ f) = -abelianBoundaryOperator P ħ (laplacian b f) := by
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  let D : (List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) →ₗ[ℂ]
      (List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :=
    { toFun := (boundaryVectorField P).derivation
      map_add' := fun f g => by simpa using (boundaryVectorField P).derivation_smul_add 1 f g
      map_smul' := fun c f => by
        simpa [sub_smul] using (boundaryVectorField P).derivation_smul_add (c - 1) f f }
  have hD : ∀ F, laplacian b (D F) = -D (laplacian b F) := fun F => by
    rw [laplacian_eq_sum hb subset_rfl, laplacian_eq_sum hb subset_rfl, map_smul, map_sum,
      ← smul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show insertion _ (insertion _ ((boundaryVectorField P).derivation F)) = _
    rw [insertion_derivation_boundaryVectorField]
    show koszulSign ℂ (-1) (-1 - g) • insertion _ ((boundaryVectorField P).derivation _) = _
    rw [insertion_derivation_boundaryVectorField, smul_smul,
      show koszulSign ℂ (-1) (-1 - g) * koszulSign ℂ (-1) g = -1 from ?_, neg_one_smul]
    · rfl
    · rw [← koszulSign_add_right, show -1 - g + g = -1 by ring]
      simp [koszulSign]
  rw [abelianBoundaryOperator, laplacian_smul hb, abelianBoundaryOperator, ← smul_neg]
  exact congrArg _ (hD f)

/-- **The operator of the modified quantum master equation squares to zero** on formal
functions. -/
theorem quantumOperator_quantumOperator (hb : IsOddSymplectic b) (ħ : ℝ)
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ) :
    quantumOperator b ħ (quantumOperator b ħ f) = 0 := by
  have hc : ∀ F : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ,
      quantumOperator b ħ F = ((ħ ^ 2 : ℝ) : ℂ) • laplacian b F + abelianBoundaryOperator P ħ F :=
    fun F => by rw [quantumOperator, Complex.coe_smul]
  have hΩ : ∀ (c : ℂ) F G, abelianBoundaryOperator P ħ (c • F + G) =
      c • abelianBoundaryOperator P ħ F + abelianBoundaryOperator (V := V) P ħ G := fun c F G => by
    simp only [abelianBoundaryOperator, GradedLinearMap.derivation_smul_add, smul_add]
    rw [smul_comm]
  rw [hc, hc, laplacian_add hb, laplacian_smul hb, OddSymplectic.laplacian_laplacian hb hf, hΩ,
    abelianBoundaryOperator_abelianBoundaryOperator P ħ hf, laplacian_boundaryOperator hb]
  simp

end FurtherNotions.BVBFV
