/-
The counit and the coproduct of the Drinfeld element of a topological quasitriangular Hopf
algebra.
-/
import Canon.Lemmas.Hadic.DrinfeldGroupLike
import Canon.Lemmas.Hadic.Antipode

/-!
# The counit and the coproduct of the Drinfeld element

Let `A` be a topological Hopf algebra over `k⟦X⟧` with counit `ε`, antipode `S` and a universal
R-matrix `R`, and let `u = ∑ S(R₂) R₁` be its Drinfeld element.  The laws are proved by
reduction modulo every power of `h` from the laws of the Hopf algebras `A / hⁿ A`
(`Canon.Lemmas.Hopf.Drinfeld`).

## Main results

* `Hadic.eq_of_forall_algebraMap_truncatedSeries_eq`: two power series with the same class
  modulo every power of `X` are equal.
* `Hadic.IsUniversalRMatrix.counit_drinfeldElement`: `ε(u) = 1`.
* `Hadic.IsUniversalRMatrix.comul_drinfeldElement_mul`: `Δ(u) R₂₁ R = u ⊗̂ u`.
* `Hadic.IsUniversalRMatrix.comm_mul_mul_comul`: `R₂₁ R` commutes with the coproduct of every
  element.
* `Hadic.IsBialgebra.counit_eq_one_of_comul_eq_tmul`,
  `Hadic.IsAntipode.antipode_mul_self_of_comul_eq_tmul`: `ε(g) = 1` and `S(g) g = 1` for an
  invertible group-like element `g`.
* `Hadic.IsUniversalRMatrix.counit_eq_one_of_mul_eq_drinfeldElement`,
  `Hadic.IsUniversalRMatrix.comul_mul_eq_tmul_of_mul_eq_drinfeldElement`: for an invertible
  group-like element `g` and an element `r` with `g r = u`, `ε(r) = 1` and
  `Δ(r) R₂₁ R = r ⊗̂ r`.
-/

open PowerSeries TensorProduct

namespace Hadic

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

variable (k : Type*) [CommRing k]

/-- Two power series with the same class modulo every power of `X` are equal. -/
theorem eq_of_forall_algebraMap_truncatedSeries_eq {x y : k⟦X⟧}
    (h : ∀ n, algebraMap k⟦X⟧ (TruncatedSeries k n) x =
      algebraMap k⟦X⟧ (TruncatedSeries k n) y) : x = y := by
  ext m
  have h1 := h (m + 1)
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff] at h1
  have h2 := h1 m (Nat.lt_succ_self m)
  rwa [map_sub, sub_eq_zero] at h2

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}
  {R : completedTensor k A A}

/-- `ε(u) = 1` for the Drinfeld element `u` of a universal R-matrix of a topological Hopf
algebra. -/
theorem IsUniversalRMatrix.counit_drinfeldElement (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) : ε (drinfeldElement k S R) = 1 := by
  refine eq_of_forall_algebraMap_truncatedSeries_eq k fun n => ?_
  let := Truncation.hopfAlgebra k n h
  have hc := (Truncation.isUniversalRMatrix_tensorMk k n h hR).counit_drinfeldElement
  have hu : Truncation.mk k A n (drinfeldElement k S R) =
      Hopf.drinfeldElement (TruncatedSeries k n) (Truncation.tensorMk k n A A R) :=
    Truncation.mk_drinfeldElement k n h R
  rw [← hu] at hc
  rw [map_one]
  exact hc

/-- **Drinfeld**: `Δ(u) R₂₁ R = u ⊗̂ u` for the Drinfeld element `u` of a universal R-matrix of
a topological Hopf algebra. -/
theorem IsUniversalRMatrix.comul_drinfeldElement_mul (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) :
    Δ (drinfeldElement k S R) * (completedTensorComm k A A R * R) =
      tmul k (drinfeldElement k S R) (drinfeldElement k S R) := by
  refine Truncation.eq_of_forall_tensorMk_eq k fun n => ?_
  let := Truncation.hopfAlgebra k n h
  have hc := (Truncation.isUniversalRMatrix_tensorMk k n h hR).comul_drinfeldElement_mul
  have hu : Truncation.mk k A n (drinfeldElement k S R) =
      Hopf.drinfeldElement (TruncatedSeries k n) (Truncation.tensorMk k n A A R) :=
    Truncation.mk_drinfeldElement k n h R
  rw [← hu] at hc
  rw [map_mul, map_mul, Truncation.tensorMk_tmul]
  have hcomm : Truncation.tensorMk k n A A (completedTensorComm k A A R) =
      TensorProduct.comm (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
        (Truncation.tensorMk k n A A R) :=
    tensorHom_completedTensorComm k n (Truncation.mk k A n) (Truncation.mk k A n) R
  rw [hcomm]
  exact hc

omit [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] in
/-- `R₂₁ R` commutes with the coproduct of every element. -/
theorem IsUniversalRMatrix.comm_mul_mul_comul (hR : IsUniversalRMatrix k Δ R) (x : A) :
    completedTensorComm k A A R * R * Δ x = Δ x * (completedTensorComm k A A R * R) := by
  have h := congrArg (completedTensorComm k A A) (hR.mul_comul x)
  rw [map_mul, map_mul, completedTensorComm_completedTensorComm] at h
  rw [mul_assoc, hR.mul_comul, ← mul_assoc, h, mul_assoc]

/-- The counit of a topological bialgebra is `1` on every invertible group-like element. -/
theorem IsBialgebra.counit_eq_one_of_comul_eq_tmul (h : IsBialgebra k Δ ε) {g : A}
    (hg : IsUnit g) (hΔ : Δ g = tmul k g g) : ε g = 1 := by
  have h1 := h.mulMap_counit_comul g
  rw [hΔ, mulMap_tmul, LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply] at h1
  have h2 := congrArg ε h1
  rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply] at h2
  exact (hg.map ε).mul_left_injective (h2.trans (one_mul _).symm)

/-- `S(g) g = 1` for an invertible group-like element `g` of a topological Hopf algebra. -/
theorem IsAntipode.antipode_mul_self_of_comul_eq_tmul (h : IsAntipode k Δ ε S) {g : A}
    (hg : IsUnit g) (hΔ : Δ g = tmul k g g) : S g * g = 1 := by
  have h1 := (h.mul_comul g).1
  rw [hΔ, mulMap_tmul, LinearMap.id_apply,
    h.isBialgebra.counit_eq_one_of_comul_eq_tmul k hg hΔ] at h1
  exact h1.trans (_root_.map_one _)

section Ribbon

variable {g r : A}

/-- `ε(r) = 1` for an element `r` of a topological quasitriangular Hopf algebra with `g r = u`,
where `u` is the Drinfeld element and `g` an invertible group-like element. -/
theorem IsUniversalRMatrix.counit_eq_one_of_mul_eq_drinfeldElement (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : IsUnit g) (hΔ : Δ g = tmul k g g)
    (hgr : g * r = drinfeldElement k S R) : ε r = 1 := by
  have h1 := congrArg ε hgr
  rwa [map_mul, h.isBialgebra.counit_eq_one_of_comul_eq_tmul k hg hΔ, one_mul,
    hR.counit_drinfeldElement k h] at h1

/-- `Δ(r) R₂₁ R = r ⊗̂ r` for an element `r` of a topological quasitriangular Hopf algebra with
`g r = u`, where `u` is the Drinfeld element and `g` an invertible group-like element. -/
theorem IsUniversalRMatrix.comul_mul_eq_tmul_of_mul_eq_drinfeldElement
    (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R) (hg : IsUnit g)
    (hΔ : Δ g = tmul k g g) (hgr : g * r = drinfeldElement k S R) :
    Δ r * (completedTensorComm k A A R * R) = tmul k r r := by
  obtain ⟨g', rfl⟩ := hg
  have hu : IsUnit (tmul k (g' : A) (g' : A)) :=
    isUnit_iff_exists.2 ⟨tmul k ((g'⁻¹ : Aˣ) : A) ((g'⁻¹ : Aˣ) : A), by
      rw [tmul_mul_tmul, Units.mul_inv, tmul_one_one], by
      rw [tmul_mul_tmul, Units.inv_mul, tmul_one_one]⟩
  apply hu.mul_right_injective
  change tmul k (g' : A) (g' : A) * (Δ r * (completedTensorComm k A A R * R)) =
    tmul k (g' : A) (g' : A) * tmul k r r
  rw [tmul_mul_tmul, hgr, ← hΔ, ← mul_assoc, ← map_mul, hgr,
    hR.comul_drinfeldElement_mul k h]

end Ribbon

end Hadic
