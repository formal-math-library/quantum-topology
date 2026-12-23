/-
Hitchin's operators give a connection in the Verlinde bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.MappingClass.Lift
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Chart

/-!
# The derivative of a family of holomorphic sections

Along a path in Teichmüller space the derivative of a family of holomorphic sections satisfies the
derivative of the equation of holomorphic sections.  So does the value of Hitchin's operator at the
section, and the difference of the two is holomorphic.

## Main results

* `FurtherTheory.Faithful.satisfiesDeformationEquation_deriv`
* `FurtherTheory.Faithful.deriv_sub_operator_mem_verlindeFibre`
-/

open FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- The derivative of the value of a moving linear map at a moving vector. -/
theorem hasDerivAt_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {D : ℝ → V →L[ℝ] ℂ} {D' : V → ℂ} {x : ℝ → V} {x' : V} {t : ℝ}
    (hD : ∀ v, HasDerivAt (fun τ => D τ v) (D' v) t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun τ => D τ (x τ)) (D' (x t) + D t x') t := by
  let b := Module.finBasis ℝ V
  have hs : ∀ τ v, D τ v = ∑ i, b.repr v i • D τ (b i) := fun τ v => by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul]
  have h1 : D' (x t) = ∑ i, b.repr (x t) i • D' (b i) :=
    (hD (x t)).unique ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (hD (b i)).const_smul (b.repr (x t) i)).congr_of_eventuallyEq
        (.of_forall fun τ => hs τ (x t)))
  rw [h1, hs t x', ← Finset.sum_add_distrib]
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    ((b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx).smul
      (hD (b i))).congr_of_eventuallyEq (.of_forall fun τ => hs τ (x τ))

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
  {s : ℝ → IrrTotal Q → ℂ} {s' : IrrTotal Q → ℂ}
  (hs : ∀ τ, s τ ∈ Q.verlindeFibre k (c τ) (hc.1 τ))

include hs

/-- **The derivative of the equation of holomorphic sections** along a path holds for the derivative
of a family of holomorphic sections. -/
theorem satisfiesDeformationEquation_deriv (p : IrrTotal Q)
    (hd : ∀ v, HasDerivAt (fun τ => Q.cov k (s τ) p v) (Q.cov k s' p v) t)
    (hJ : ∀ X, DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) (Q.projIrr p) X) t) :
    SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
      (Q.complexStructureVariation c hc t (Q.projIrr p)) (Q.cov k (s t) p) (Q.cov k s' p) := by
  intro w w' w'' hw' hw''
  let := Q.charted
  let D : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ := fun τ =>
    covDerivL (𝓡 (moduliDim g n + 1)) Q.θ k (s τ) p
  have hD : ∀ τ v, D τ v = Q.cov k (s τ) p v := fun τ v => covDerivL_apply _ _ _ _ _
  let P : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p
  obtain ⟨L, hL⟩ := P.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (Q.surjective_mfderiv_proj p))
  have hL' : ∀ X, P (L X) = X := fun X => LinearMap.congr_fun hL X
  have hhol : ∀ τ v v', P v' = Q.complexStructure (c τ) (hc.1 τ) (Q.projIrr p) (P v) →
      D τ v' = Complex.I * D τ v := fun τ v v' h => by
    rw [hD, hD]
    exact (hs τ).2.1 p v v' h
  let J : ℝ → EuclideanSpace ℝ (Fin (moduliDim g n)) := fun τ =>
    Q.complexStructure (c τ) (hc.1 τ) (Q.projIrr p) (P w)
  have hx : HasDerivAt (fun τ => w' + L (J τ - J t)) (L (deriv J t)) t :=
    (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hJ (P w)).hasDerivAt.sub_const (J t))).const_add w'
  have h1 := hasDerivAt_apply (D := D) (fun v => (hd v).congr_of_eventuallyEq
    (.of_forall fun τ => hD τ v)) hx
  have h2 : ∀ τ, D τ (w' + L (J τ - J t)) = Complex.I * D τ w := fun τ => hhol τ _ _ (by
    rw [map_add, hL', show P w' = J t from hw', add_sub_cancel])
  have h3 := h1.unique (((hd w).const_mul Complex.I).congr_of_eventuallyEq (.of_forall fun τ =>
    (h2 τ).trans (congrArg _ (hD τ w))))
  have h4 : D t (w'' - L (deriv J t)) = Complex.I * D t 0 := hhol t _ _ (by
    rw [map_sub, hL', show P w'' = deriv J t from hw'', sub_self, map_zero]
    exact (map_zero _).symm)
  rw [map_zero, mul_zero, map_sub, sub_eq_zero, hD] at h4
  rw [sub_self, map_zero, add_zero, ← h4] at h3
  linear_combination h3

/-- **Hitchin's operators give a connection in the Verlinde bundle**: the derivative of a family of
holomorphic sections minus the value of the operator is holomorphic. -/
theorem deriv_sub_operator_mem_verlindeFibre
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu : Q.IsConnectionForm k u)
    (hs' : s' ∈ Q.smoothSections k) (hext : HasContinuousExtension (fun p : IrrTotal Q => p.1) s')
    (hd : ∀ p v, HasDerivAt (fun τ => Q.cov k (s τ) p v) (Q.cov k s' p v) t)
    (hJ : ∀ m X, DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t) :
    s' - u (c t) (markingVelocity c t) (s t) ∈ Q.verlindeFibre k (c t) (hc.1 t) := by
  have hum := hu.mem_smoothSections c hc t _ (hs t).1
  refine ⟨sub_mem hs' hum, fun p w w' hw => ?_, ?_⟩
  · obtain ⟨w'', hw''⟩ : ∃ w'', Q.dproj p w'' =
        Q.complexStructureVariation c hc t (Q.projIrr p) (Q.dproj p w) :=
      Q.surjective_mfderiv_proj p _
    change Q.cov k _ p w' = Complex.I * Q.cov k _ p w
    rw [cov_sub hs' hum, cov_sub hs' hum]
    linear_combination satisfiesDeformationEquation_deriv hc t hs p (hd p) (hJ _) w w' w'' hw hw'' -
      hu.dbar_eq c hc t _ (hs t) p w w' w'' hw hw''
  · obtain ⟨F, hF, hFs⟩ := hext
    obtain ⟨F', hF', hFs'⟩ := hu.continuous_extension c hc t _ (hs t)
    exact ⟨F - F', hF.sub hF', fun q => congrArg₂ (· - ·) (hFs q) (hFs' q)⟩

end FurtherTheory.Faithful

end
