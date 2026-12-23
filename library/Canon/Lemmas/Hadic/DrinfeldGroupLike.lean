/-
The group-like element `u⁻¹ S(u)` of a topological quasitriangular Hopf algebra.
-/
import Canon.Lemmas.Hadic.RibbonLaws
import Canon.Lemmas.Hadic.Truncation.Separation
import Canon.Lemmas.Hadic.Truncation.ModH

/-!
# The group-like element `u⁻¹ S(u)` of a topological quasitriangular Hopf algebra

Let `A` be a topological Hopf algebra over `k⟦X⟧` with antipode `S` and a universal R-matrix
`R = ∑ R₁ ⊗ R₂`, and let `u = ∑ S(R₂) R₁` be its Drinfeld element, with inverse
`u⁻¹ = ∑ R₂ S²(R₁)`.  The laws of Drinfeld for `g = u⁻¹ S(u)` are proved by reduction modulo
every power of `h`, as in `Canon.Lemmas.Hadic.RibbonLaws`; the laws that are identities in
`A ⊗̂ A` use that the completed tensor square is separated by its truncations
(`Hadic.Truncation.eq_of_forall_tensorMk_eq`).

## Main results

* `Hadic.IsUniversalRMatrix.comul_drinfeldInverse_mul_antipode`: `g` is group-like,
  `Δ(g) = g ⊗̂ g`.
* `Hadic.IsUniversalRMatrix.completionLinearMap_map_antipode`: `(S ⊗̂ S)(R) = R`.
* `Hadic.IsUniversalRMatrix.antipode_completionLinearLift_antipode_mul_mul`,
  `Hadic.IsUniversalRMatrix.antipode_completionLinearLift_mul_mul`: the antipode of the sums
  `∑ S(R₁) g R₂` and `∑ R₂ g R₁` is `∑ R₂ S(g) S(R₁)` and `∑ R₁ S(g) R₂`.
* `Hadic.IsUniversalRMatrix.drinfeldInverse_mul_antipode_antipode`: `u⁻¹ S²(x) = x u⁻¹`.
* `Hadic.IsUniversalRMatrix.drinfeldInverse_mul_antipode_mul_antipode_four`: `g S⁴(x) = x g`.
* `Hadic.IsAntipode.mk_one_drinfeldElement`,
  `Hadic.IsUniversalRMatrix.mk_one_drinfeldInverse_mul_antipode`: when `R` is `1` modulo `h`,
  so are `u` and `g`.
-/

open PowerSeries TensorProduct

namespace Hadic

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A}

/-- **Drinfeld**: the element `u⁻¹ S(u)` of a topological Hopf algebra with a universal R-matrix
is group-like, `u` being the Drinfeld element and `u⁻¹ = ∑ R₂ S²(R₁)` its inverse. -/
theorem IsUniversalRMatrix.comul_drinfeldInverse_mul_antipode (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) :
    Δ (drinfeldInverse k S R * S (drinfeldElement k S R)) =
      tmul k (drinfeldInverse k S R * S (drinfeldElement k S R))
        (drinfeldInverse k S R * S (drinfeldElement k S R)) := by
  refine Truncation.eq_of_forall_tensorMk_eq k fun n => ?_
  let := Truncation.hopfAlgebra k n h
  have hRn := Truncation.isUniversalRMatrix_tensorMk k n h hR
  have hu : Truncation.mk k A n (drinfeldElement k S R) =
      Hopf.drinfeldElement (TruncatedSeries k n) (Truncation.tensorMk k n A A R) :=
    Truncation.mk_drinfeldElement k n h R
  have h1 : Truncation.mk k A n (drinfeldInverse k S R) *
      Truncation.mk k A n (drinfeldElement k S R) = 1 := by
    rw [← map_mul, hR.drinfeldInverse_mul_drinfeldElement k h, map_one]
  have h2 : Truncation.mk k A n (drinfeldElement k S R) *
      Truncation.mk k A n (drinfeldInverse k S R) = 1 := by
    rw [← map_mul, hR.drinfeldElement_mul_drinfeldInverse k h, map_one]
  have hui : Truncation.mk k A n (drinfeldInverse k S R) =
      Ring.inverse (Hopf.drinfeldElement (TruncatedSeries k n)
        (Truncation.tensorMk k n A A R)) := by
    rw [← hu]
    exact (Ring.inverse_unit ⟨_, _, h2, h1⟩).symm
  have hSu : Truncation.mk k A n (S (drinfeldElement k S R)) =
      HopfAlgebra.antipode (TruncatedSeries k n) (Hopf.drinfeldElement (TruncatedSeries k n)
        (Truncation.tensorMk k n A A R)) := by
    rw [← hu]
    rfl
  have hg := hRn.isGroupLikeElem_inverse_drinfeldElement_mul_antipode.comul_eq_tmul_self
  rw [← hui, ← hSu, ← map_mul] at hg
  rw [Truncation.tensorMk_tmul]
  exact hg

/-- `(S ⊗̂ S)(R) = R` for a universal R-matrix `R` of a topological Hopf algebra with antipode
`S`. -/
theorem IsUniversalRMatrix.completionLinearMap_map_antipode (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) :
    completionLinearMap k (TensorProduct.map S S) R = R := by
  refine Truncation.eq_of_forall_tensorMk_eq k fun n => ?_
  let := Truncation.hopfAlgebra k n h
  have hRn := (Truncation.isUniversalRMatrix_tensorMk k n h hR).map_antipode
  refine Eq.trans ?_ hRn
  exact linearMap_comp_tensorHom_ext k n (Truncation.mk k A n) (Truncation.mk k A n)
    ((Truncation.tensorMk k n A A).toLinearMap ∘ₗ completionLinearMap k (TensorProduct.map S S))
    ((TensorProduct.map (HopfAlgebra.antipode (TruncatedSeries k n))
      (HopfAlgebra.antipode (TruncatedSeries k n))).restrictScalars k⟦X⟧)
    (fun a b => by
      rw [LinearMap.comp_apply, completionLinearMap_map_tmul, AlgHom.toLinearMap_apply,
        Truncation.tensorMk_tmul]
      rfl) R

/-- `S(∑ S(R₁) g R₂) = ∑ R₂ S(g) S(R₁)` for a universal R-matrix `R = ∑ R₁ ⊗ R₂` of a
topological Hopf algebra with antipode `S` and every element `g`: the antipode reverses the
three factors, and `(S ⊗̂ S)(R) = R`. -/
theorem IsUniversalRMatrix.antipode_completionLinearLift_antipode_mul_mul
    (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R) (g : A) :
    S (completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ g ∘ₗ S) LinearMap.id)) R) =
      completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ (LinearMap.mulLeft k⟦X⟧ (S g) ∘ₗ S)
          LinearMap.id)) R := by
  have e : S ∘ₗ completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ g ∘ₗ S) LinearMap.id)) =
      completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ (LinearMap.mulLeft k⟦X⟧ (S g) ∘ₗ S)
          LinearMap.id)) ∘ₗ completionLinearMap k (TensorProduct.map S S) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, completionLinearMap_map_tmul,
        completionLinearLift_lift_tmul, completionLinearLift_lift_tmul]
      simp only [LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
        LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, LinearMap.id_coe, id_eq, h.map_mul k, mul_assoc]
  have e' := LinearMap.congr_fun e R
  rwa [LinearMap.comp_apply, LinearMap.comp_apply,
    hR.completionLinearMap_map_antipode k h] at e'

/-- `S(∑ R₂ g R₁) = ∑ R₁ S(g) R₂` for a universal R-matrix `R = ∑ R₁ ⊗ R₂` of a topological
Hopf algebra with antipode `S` and every element `g`: the antipode reverses the three factors,
and `(S ⊗̂ S)(R) = R`. -/
theorem IsUniversalRMatrix.antipode_completionLinearLift_mul_mul
    (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R) (g : A) :
    S (completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ g))) R) =
      completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ (S g)) LinearMap.id)) R := by
  have e : S ∘ₗ completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ g))) =
      completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ (S g)) LinearMap.id)) ∘ₗ
          completionLinearMap k (TensorProduct.map S S) :=
    completedTensor_linearMap_ext k fun a b => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, completionLinearMap_map_tmul,
        completionLinearLift_lift_tmul, completionLinearLift_lift_tmul]
      simp only [LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
        LinearMap.mulRight_apply, LinearMap.id_coe, id_eq, h.map_mul k, mul_assoc]
  have e' := LinearMap.congr_fun e R
  rwa [LinearMap.comp_apply, LinearMap.comp_apply,
    hR.completionLinearMap_map_antipode k h] at e'

/-- `u⁻¹ S²(x) = x u⁻¹` for the Drinfeld element `u` of a universal R-matrix of a topological
Hopf algebra. -/
theorem IsUniversalRMatrix.drinfeldInverse_mul_antipode_antipode (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (x : A) :
    drinfeldInverse k S R * S (S x) = x * drinfeldInverse k S R := by
  have h1 := hR.antipode_antipode_mul_drinfeldElement k h x
  calc drinfeldInverse k S R * S (S x)
      = drinfeldInverse k S R * (S (S x) * drinfeldElement k S R) * drinfeldInverse k S R := by
        rw [mul_assoc, mul_assoc, hR.drinfeldElement_mul_drinfeldInverse k h, mul_one]
    _ = x * drinfeldInverse k S R := by
        rw [h1, ← mul_assoc, hR.drinfeldInverse_mul_drinfeldElement k h, one_mul]

/-- **Drinfeld**: `g S⁴(x) = x g` for `g = u⁻¹ S(u)`, `u` being the Drinfeld element of a
universal R-matrix of a topological Hopf algebra. -/
theorem IsUniversalRMatrix.drinfeldInverse_mul_antipode_mul_antipode_four
    (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R) (x : A) :
    drinfeldInverse k S R * S (drinfeldElement k S R) * S (S (S (S x))) =
      x * (drinfeldInverse k S R * S (drinfeldElement k S R)) := by
  rw [mul_assoc, hR.antipode_drinfeldElement_mul_antipode_antipode k h, ← mul_assoc,
    hR.drinfeldInverse_mul_antipode_antipode k h, mul_assoc]

/-- The Drinfeld element of a two-tensor that is `1` modulo `h` is `1` modulo `h`. -/
theorem IsAntipode.mk_one_drinfeldElement (h : IsAntipode k Δ ε S)
    (hR1 : ∃ Y : completedTensor k A A, R = 1 + (X : k⟦X⟧) • Y) :
    Truncation.mk k A 1 (drinfeldElement k S R) = 1 := by
  obtain ⟨Y, rfl⟩ := hR1
  have e : drinfeldElement k S (1 + (X : k⟦X⟧) • Y) =
      1 + (X : k⟦X⟧) • drinfeldElement k S Y := by
    rw [drinfeldElement, map_add, map_smul, ← tmul_one_one, completionLinearLift_lift_tmul]
    simp only [LinearMap.compl₁₂_apply, LinearMap.flip_apply, LinearMap.mul_apply',
      LinearMap.id_coe, id_eq, h.map_one k, mul_one]
    rfl
  rw [e, mk_one_one_add_X_smul]

/-- The element `u⁻¹ S(u)` of a universal R-matrix that is `1` modulo `h` is `1` modulo `h`. -/
theorem IsUniversalRMatrix.mk_one_drinfeldInverse_mul_antipode (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R)
    (hR1 : ∃ Y : completedTensor k A A, R = 1 + (X : k⟦X⟧) • Y) :
    Truncation.mk k A 1 (drinfeldInverse k S R * S (drinfeldElement k S R)) = 1 := by
  have hu := h.mk_one_drinfeldElement k hR1
  have hui : Truncation.mk k A 1 (drinfeldInverse k S R) = 1 := by
    have e := congrArg (Truncation.mk k A 1) (hR.drinfeldInverse_mul_drinfeldElement k h)
    rwa [map_mul, hu, mul_one, map_one] at e
  obtain ⟨y, hy⟩ := exists_eq_one_add_X_smul_of_mk_one k hu
  rw [map_mul, hui, one_mul, hy, map_add, map_smul, h.map_one k, mk_one_one_add_X_smul]

end Hadic
