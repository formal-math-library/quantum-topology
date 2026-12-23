/-
The tensor of a variation of the complex structure on covectors of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Global

/-!
# The tensor of a variation of the complex structure on covectors

The variation of the complex structure of the moduli space in a direction of Teichmüller space is
given by a symmetric tensor, a bilinear form on the complex linear covectors.

## Main definitions and results

* `FurtherTheory.Faithful.formVector`: the vector that represents a linear form.
* `FurtherTheory.Faithful.variationPairing`: the bilinear form.
* `FurtherTheory.Faithful.variationPairing_comm`: it is symmetric.
-/

open Complex FlatConnection Module QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- The vector `X` with `ω(X, ·) = ℓ`, for the curvature form `ω`. -/
def formVector (m : irreducibleModuli g n d) :
    (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (curvatureMap Q m).toLinearMap
    ((injective_iff_map_eq_zero _).2 fun v hv => eq_zero_of_curvatureMap Q m v fun w =>
      congrArg (fun ℓ : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ => ℓ w) hv)
    (InnerProductSpace.toDual ℝ _).toLinearEquiv.finrank_eq).toContinuousLinearEquiv.symm

theorem curvatureMap_formVector (m : irreducibleModuli g n d)
    (ℓ : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℝ) :
    curvatureMap Q m (formVector Q m ℓ) = ℓ :=
  (formVector Q m).symm_apply_apply ℓ

variable (C : TeichmullerCoordinates g N)

/-- The complex structures depend smoothly on the point of the coordinate space. -/
theorem contDiff_complexStructure_lift (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) : ContDiff ℝ ∞ fun y =>
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X :=
  contDiff_complexStructure (hasHolomorphicFamilies_charted Q.toPrequantumModuli)
    C.isTeichmullerPoint_lift C.contDiff_lift m X

/-- The complex structures depend differentiably on the point of the coordinate space. -/
theorem differentiable_complexStructure_lift (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) : Differentiable ℝ fun y =>
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X :=
  (contDiff_complexStructure_lift Q C m X).differentiable (by simp)

/-- The tensor of the variation of the complex structure in the `i`-th direction at the covectors
`lam` and `mu`. -/
def variationPairing (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (m : irreducibleModuli g n d)
    (lam mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ) : ℂ :=
  -lam (coordVariation Q C y i m (formVector Q m (reCLM.comp mu)))

variable {Q C} {y : EuclideanSpace ℝ (Fin N)} {i : Fin N} {m : irreducibleModuli g n d}
  {lam mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}

/-- A complex linear covector in terms of the vector that represents its real part. -/
theorem eq_curvatureMap_sub (hmu : ∀ v,
      mu (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) = I * mu v)
    (v : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    mu v = curvatureMap Q m (formVector Q m (reCLM.comp mu)) v -
      I * curvatureMap Q m (formVector Q m (reCLM.comp mu))
        (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) := by
  rw [curvatureMap_formVector]
  simp only [ContinuousLinearMap.comp_apply, reCLM_apply, hmu]
  apply Complex.ext <;> simp

/-- **The tensor is symmetric** on complex linear covectors. -/
theorem variationPairing_comm (hlam : ∀ v,
      lam (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) = I * lam v)
    (hmu : ∀ v,
      mu (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) = I * mu v) :
    variationPairing Q C y i m lam mu = variationPairing Q C y i m mu lam := by
  have hD := differentiable_complexStructure_lift Q C
  rw [variationPairing, variationPairing, eq_curvatureMap_sub hlam, eq_curvatureMap_sub hmu]
  set X := formVector Q m (reCLM.comp lam)
  set Y := formVector Q m (reCLM.comp mu)
  have hω : ∀ v w, curvatureMap Q m v w = 2 * Real.pi * Q.form m v w := fun _ _ => rfl
  have h1 : Q.form m X (coordVariation Q C y i m Y) = Q.form m Y (coordVariation Q C y i m X) := by
    rw [form_swap, form_coordVariation_comm hD, ← form_swap]
  have h2 : Q.form m X (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m
      (coordVariation Q C y i m Y)) = Q.form m Y (Q.complexStructure (C.lift y)
        (C.isTeichmullerPoint_lift y) m (coordVariation Q C y i m X)) := by
    rw [form_swap, form_complexStructure_comm, ← form_swap,
      form_coordVariation_complexStructure_comm hD, form_swap, ← form_complexStructure_comm,
      ← form_swap]
  rw [hω, hω, hω, hω, h1, h2]

/-- The tensor is linear in the first covector. -/
theorem variationPairing_sum_left {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (α : ι → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ) :
    variationPairing Q C y i m (∑ j ∈ S, a j • α j) mu =
      ∑ j ∈ S, a j * variationPairing Q C y i m (α j) mu := by
  simp only [variationPairing, sum_apply, smul_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]

/-- The tensor is bilinear on complex linear covectors. -/
theorem variationPairing_sum {ι κ : Type*} (S : Finset ι) (T : Finset κ) (a : ι → ℂ) (b : κ → ℂ)
    {α : ι → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    {β : κ → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hα : ∀ j v, α j (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) =
      I * α j v)
    (hβ : ∀ k v, β k (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) =
      I * β k v) :
    variationPairing Q C y i m (∑ j ∈ S, a j • α j) (∑ k ∈ T, b k • β k) =
      ∑ j ∈ S, ∑ k ∈ T, a j * b k * variationPairing Q C y i m (α j) (β k) := by
  have hT : ∀ v, (∑ k ∈ T, b k • β k) (Q.complexStructure (C.lift y)
      (C.isTeichmullerPoint_lift y) m v) = I * (∑ k ∈ T, b k • β k) v := fun v => by
    simp only [sum_apply, smul_apply, hβ, smul_eq_mul, Finset.mul_sum, mul_left_comm I]
  rw [variationPairing_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [variationPairing_comm (hα j) hT, variationPairing_sum_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [variationPairing_comm (hβ k) (hα j), mul_assoc]

/-- The tensor on differences of covectors. -/
theorem variationPairing_sub {α α' β β' : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    {a a' b b' : ℂ}
    (hα : ∀ v, α (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) = I * α v)
    (hα' : ∀ v, α' (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) = I * α' v)
    (hβ : ∀ v, β (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) = I * β v)
    (hβ' : ∀ v, β' (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v) = I * β' v) :
    variationPairing Q C y i m (a • α - a' • α') (b • β - b' • β') =
      a * b * variationPairing Q C y i m α β - a * b' * variationPairing Q C y i m α β' -
        a' * b * variationPairing Q C y i m α' β + a' * b' * variationPairing Q C y i m α' β' := by
  have h : ∀ (a a' : ℂ) (α α' : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ),
      a • α - a' • α' = ∑ j, (![a, -a'] : Fin 2 → ℂ) j • (![α, α'] : Fin 2 → _) j :=
    fun a a' α α' => ContinuousLinearMap.ext fun v => by simp [sub_eq_add_neg]
  rw [h, h, variationPairing_sum _ _ _ _ (Fin.forall_fin_two.2 ⟨hα, hα'⟩)
    (Fin.forall_fin_two.2 ⟨hβ, hβ'⟩)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The value of the tensor at one covector. -/
theorem variationPairing_self {X : EuclideanSpace ℝ (Fin (moduliDim g n))}
    (h : ∀ v, lam v = (Q.curvatureForm m X v - I * Q.curvatureForm m X
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v)) / 2) :
    variationPairing Q C y i m lam lam = hitchinTensorValue (Q.curvatureForm m)
      (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m)
      (coordVariation Q C y i m) X / 2 := by
  have hD := differentiable_complexStructure_lift Q C
  have h1 : reCLM.comp lam = (2⁻¹ : ℝ) • curvatureMap Q m X := ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.comp_apply, h, smul_apply]
    change ((Q.curvatureForm m X v - I * Q.curvatureForm m X _ : ℂ) / 2).re =
      2⁻¹ * Q.curvatureForm m X v
    simp
    ring
  have h2 : formVector Q m (curvatureMap Q m X) = X := (formVector Q m).apply_symm_apply X
  have hω : ∀ v w, Q.curvatureForm m v w = 2 * Real.pi * Q.form m v w := fun _ _ => rfl
  rw [variationPairing, h1, map_smul, h2, (isLinearMap_coordVariation hD y i m).map_smul, map_smul,
    h, hitchinTensorValue, hω, hω, hω, hω, form_swap m X (coordVariation Q C y i m X),
    form_swap m X (Q.complexStructure _ _ m _), form_complexStructure_comm,
    ← form_swap m (coordVariation Q C y i m X)]
  push_cast
  rw [real_smul]
  push_cast
  ring

/-- The variation of the complex structure depends smoothly on the point of the coordinate space. -/
theorem contDiff_coordVariation (i : Fin N) (m : irreducibleModuli g n d)
    (X : EuclideanSpace ℝ (Fin (moduliDim g n))) :
    ContDiff ℝ ∞ fun y => coordVariation Q C y i m X := by
  have h := contDiff_complexStructure_lift Q C m X
  have h1 : ∀ y, coordVariation Q C y i m X = fderiv ℝ (fun y =>
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X) y
        (EuclideanSpace.single i 1) := fun y =>
    (h.differentiable (by simp) y).lineDeriv_eq_fderiv
  simp only [h1]
  exact (h.fderiv_right (by simp)).clm_apply contDiff_const

/-- The tensor depends smoothly on the point of the coordinate space. -/
theorem contDiffAt_variationPairing
    {lam mu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hlam : ContDiffAt ℝ ∞ lam y) (hmu : ContDiffAt ℝ ∞ mu y) (i : Fin N)
    (m : irreducibleModuli g n d) :
    ContDiffAt ℝ ∞ (fun y => variationPairing Q C y i m (lam y) (mu y)) y := by
  have hD := differentiable_complexStructure_lift Q C
  have h1 : ∀ (y : EuclideanSpace ℝ (Fin N)) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      coordVariation Q C y i m X =
      ∑ a, X a • coordVariation Q C y i m (EuclideanSpace.single a 1) := fun y X => by
    let L := (isLinearMap_coordVariation hD y i m).mk'
    have h := congrArg L ((EuclideanSpace.basisFun (Fin (moduliDim g n)) ℝ).sum_repr X).symm
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [map_smul, EuclideanSpace.basisFun_apply]
    rfl
  have h2 : ContDiffAt ℝ ∞ (fun y => formVector Q m (reCLM.comp (mu y))) y :=
    (formVector Q m).contDiff.contDiffAt.comp y (contDiffAt_const.clm_comp hmu)
  simp only [variationPairing]
  refine (hlam.clm_apply ?_).neg
  simp only [fun y => h1 y (formVector Q m (reCLM.comp (mu y)))]
  exact ContDiffAt.sum fun a _ => ContDiffAt.fun_smul ((contDiffAt_euclidean.1 h2) a)
    (contDiff_coordVariation i m _).contDiffAt

end FurtherTheory.Faithful

end
