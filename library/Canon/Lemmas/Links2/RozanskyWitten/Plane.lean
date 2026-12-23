/-
Constant symplectic forms on the complex plane.
-/
import Canon.Lemmas.Links2.HolomorphicConnection.VectorSpace
import Canon.Manifold.HolomorphicSymplecticForm
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The forms `c dz₁ ∧ dz₂` on the complex plane

For `c ≠ 0` they are holomorphic and nondegenerate.  A connection of the plane with curvature and
torsion goes with them.
-/

open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.RozanskyWitten

open Manifold

/-- The coordinate plane `ℂ²`. -/
abbrev Plane : Type := EuclideanSpace ℂ (Fin 2)

/-- The form `c dz₁ ∧ dz₂` on the plane. -/
def areaForm (c : ℂ) : Plane [⋀^Fin 2]→L[ℂ] ℂ :=
  c • ContinuousAlternatingMap.alternatizeUncurryFin ((EuclideanSpace.proj (0 : Fin 2)).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℂ Plane ℂ (0 : Fin 1) (EuclideanSpace.proj (1 : Fin 2))))

/-- The values of `c dz₁ ∧ dz₂`. -/
theorem areaForm_apply (c : ℂ) (u v : Plane) : areaForm c ![u, v] = c * (u 0 * v 1 - u 1 * v 0) := by
  simp [areaForm, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two,
    Fin.removeNth_apply]
  ring_nf
  simp

/-- On a vector space a 2-form in any chart is the form. -/
theorem twoFormInChart_vectorSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : E → E [⋀^Fin 2]→L[ℂ] ℂ) (a : E) : twoFormInChart (X := E) a σ = σ := by
  funext z
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [twoFormInChart, chartAt_self_eq]

/-- The form `c dz₁ ∧ dz₂` with `c ≠ 0` is nondegenerate. -/
theorem eq_zero_of_areaForm {c : ℂ} (hc : c ≠ 0) (v : Plane) (hv : ∀ w, areaForm c ![v, w] = 0) :
    v = 0 := by
  have h0 := hv (EuclideanSpace.single 1 1)
  have h1 := hv (EuclideanSpace.single 0 1)
  simp [areaForm_apply, hc] at h0 h1
  refine PiLp.ext fun i => ?_
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The form `c dz₁ ∧ dz₂` with `c ≠ 0` is holomorphic and nondegenerate. -/
theorem isNondegenerateHolomorphicTwoForm_areaForm {c : ℂ} (hc : c ≠ 0) :
    IsNondegenerateHolomorphicTwoForm (X := Plane) fun _ => areaForm c := by
  refine ⟨fun a => ?_, fun _ => eq_zero_of_areaForm hc⟩
  rw [twoFormInChart_vectorSpace]
  exact contDiffOn_const

/-- The connection of the plane with the symbols `(u, v) ↦ z̄₁ u₁ v`. -/
def planeSymbols (z : Plane) : Plane →L[ℂ] Plane →L[ℂ] Plane :=
  conj (z 0) • (EuclideanSpace.proj (0 : Fin 2)).smulRight (ContinuousLinearMap.id ℂ Plane)

/-- The symbols as a real linear function of the point. -/
def planeSymbolsL : Plane →L[ℝ] Plane →L[ℂ] Plane →L[ℂ] Plane :=
  (Complex.conjCLE.toContinuousLinearMap.comp
    ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ)).smulRight
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight (ContinuousLinearMap.id ℂ Plane))

/-- The symbols are a connection. -/
theorem isConnectionOneZero_planeSymbols :
    IsConnectionOneZero planeSymbols :=
  HolomorphicConnection.isConnectionOneZero_iff_contDiff.2 planeSymbolsL.contDiff

/-- The curvature of the connection sends `u` to `(v, w) ↦ ū₁ v₁ w`. -/
theorem atiyahForm_planeSymbols (z u v w : Plane) :
    (show Plane [⋀^Fin 1]→L[ℝ] (Plane →L[ℂ] Plane →L[ℂ] Plane) from
      atiyahForm planeSymbols z) (fun _ => u) v w = (conj (u 0) * v 0) • w := by
  have h : fderiv ℝ planeSymbols z = planeSymbolsL := planeSymbolsL.hasFDerivAt.fderiv
  rw [HolomorphicConnection.atiyahForm_vectorSpace, h]
  refine (congrArg (fun A : Plane →L[ℂ] Plane →L[ℂ] Plane => A v w)
    (conjLinearPart_apply planeSymbolsL u)).trans ?_
  refine PiLp.ext fun i => ?_
  simp [planeSymbolsL]
  linear_combination -(2 : ℂ)⁻¹ * conj (u 0) * v 0 * w i * Complex.I_mul_I

/-- The form `dz̄₁ ⊗ dz₁³ + dz̄₂ ⊗ dz₂³` of the plane. -/
def cubeForm : Plane [⋀^Fin 1]→L[ℝ] CovariantTensor Plane 3 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Plane (CovariantTensor Plane 3) (0 : Fin 1)
    (∑ b : Fin 2, (Complex.conjCLE.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) b).restrictScalars ℝ)).smulRight
        ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 3) ℂ).compContinuousLinearMap
          fun _ => EuclideanSpace.proj b))

/-- The values of the form on basis vectors are `0` and `1`. -/
theorem cubeForm_single (b : Fin 2) (w : Fin 3 → Fin 2) :
    cubeForm (fun _ => EuclideanSpace.single b (1 : ℂ))
      (fun s => EuclideanSpace.single (w s) (1 : ℂ)) = if ∀ s, w s = b then 1 else 0 := by
  fin_cases b <;> simp [cubeForm, Fin.sum_univ_two, Finset.prod_boole, eq_comm]

/-- The form put at the two vertices of the theta graph and contracted with a matrix on the
edges. -/
def thetaContraction (π : Matrix (Fin 2) (Fin 2) ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Plane) ℂ :=
  ∑ l : Fin 2 × Fin 3 → Fin 2, (∏ j : Fin 3, π (l (0, j)) (l (1, j))) •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℂ).compContinuousLinearMap fun i =>
      ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 3 => Plane) ℂ
        fun s => EuclideanSpace.single (l (i, s)) (1 : ℂ)).restrictScalars ℝ).comp
        ((ContinuousAlternatingMap.ofSubsingleton ℝ Plane
          (CovariantTensor Plane 3) (0 : Fin 1)).symm cubeForm)

/-- Its values on basis vectors. -/
theorem thetaContraction_single (π : Matrix (Fin 2) (Fin 2) ℂ) (b : Fin 2 → Fin 2) :
    thetaContraction π (fun i => EuclideanSpace.single (b i) 1) = π (b 0) (b 1) ^ 3 := by
  have h : thetaContraction π (fun i => EuclideanSpace.single (b i) 1) =
      ∑ l : Fin 2 × Fin 3 → Fin 2, (∏ j : Fin 3, π (l (0, j)) (l (1, j))) *
        ∏ i, cubeForm (fun _ => EuclideanSpace.single (b i) (1 : ℂ))
          fun s => EuclideanSpace.single (l (i, s)) (1 : ℂ) := by
    rw [thetaContraction, sum_apply]
    rfl
  rw [h]
  simp only [cubeForm_single]
  rw [Finset.sum_eq_single fun p : Fin 2 × Fin 3 => b p.1]
  · simp
  · intro l _ hl
    obtain ⟨⟨i, s⟩, h⟩ := Function.ne_iff.1 hl
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h' => h (h' s)), mul_zero]
  · simp

/-- The standard basis of the plane. -/
def frame (i : Fin 2) : Plane := EuclideanSpace.single i 1

/-- The contraction made alternating, on the two basis vectors. -/
theorem alternatization_thetaContraction (π : Matrix (Fin 2) (Fin 2) ℂ) :
    ContinuousMultilinearMap.alternatization (thetaContraction π) frame = π 0 1 ^ 3 - π 1 0 ^ 3 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h : ∀ τ : Equiv.Perm (Fin 2), Equiv.Perm.sign τ • thetaContraction π (frame ∘ ⇑τ) =
      Equiv.Perm.sign τ • π (τ 0) (τ 1) ^ 3 := fun τ => by
    have e : frame ∘ ⇑τ = fun i => EuclideanSpace.single (τ i) 1 := rfl
    rw [e, thetaContraction_single]
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  simp only [h]
  rw [hu, Finset.sum_pair (by decide), Equiv.Perm.sign_one, one_smul,
    Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Units.smul_def]
  simp [sub_eq_add_neg]

end Published2.RozanskyWitten

end
