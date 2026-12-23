/-
The Drinfeld element and the ribbon element of a topological quasitriangular Hopf algebra.
-/
import Canon.Lemmas.Hadic.Truncation.RMatrix
import Canon.Lemmas.Hopf.Drinfeld

/-!
# The Drinfeld element and the ribbon element of a topological ribbon Hopf algebra

Let `A` be a topological Hopf algebra over `k⟦X⟧` with coproduct `Δ : A → A ⊗̂ A`, antipode `S`
and a universal R-matrix `R = ∑ R₁ ⊗ R₂` in the completed tensor square.  The laws of
quasitriangular Hopf algebras are proved for `A` by reduction modulo every power of `h`: the
truncations `A / hⁿ A` are Hopf algebras over the truncated power series, with the reduction of
`R` as universal R-matrix (`Hadic.Truncation.isUniversalRMatrix_tensorMk`).

## Main results

* `Hadic.IsAntipode.map_mul`, `Hadic.IsAntipode.map_one`: the antipode reverses products and
  fixes `1`.
* `Hadic.IsUniversalRMatrix.antipode_antipode_mul_drinfeldElement`: `S²(x) u = u x` for the
  Drinfeld element `u = ∑ S(R₂) R₁` (`Hadic.drinfeldElement`).
* `Hadic.IsUniversalRMatrix.drinfeldElement_mul_drinfeldInverse`,
  `Hadic.IsUniversalRMatrix.drinfeldInverse_mul_drinfeldElement`: `u` is invertible, with
  inverse `∑ R₂ S²(R₁)` (`Hadic.drinfeldInverse`).
* `Hadic.IsUniversalRMatrix.drinfeldElement_mul_antipode_central`: `u S(u)` is central.
* `Hadic.IsUniversalRMatrix.completionLinearLift_antipode_mul_mul_eq`: for a central invertible
  `r` with `r² = u S(u)` and the balanced element `g = u r⁻¹`, the sum `∑ S(R₁) g R₂` is `r`.
* `Hadic.IsUniversalRMatrix.completionLinearLift_mul_mul_mul_eq_one`,
  `Hadic.IsUniversalRMatrix.mul_completionLinearLift_mul_mul_eq_one`,
  `Hadic.IsUniversalRMatrix.inverse_eq_completionLinearLift_mul_mul`: then `∑ R₂ g R₁` is the
  inverse of `r`.
* `Hadic.IsUniversalRMatrix.antipode_drinfeldElement_mul_central` and the lemmas after it: for
  an element `g` with `g x = S²(x) g` and `g² S(u) = u`, the element `S(u) g = ∑ S(R₁) g R₂` is
  central, its square is `u S(u)`, `g` is its balanced element, and it is fixed by `S` when
  `S(g) g = 1`.
-/

open PowerSeries TensorProduct


namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- The Drinfeld element `u = ∑ S(R₂) R₁` of a topological quasitriangular Hopf algebra, for a
linear map `S` and a two-tensor `R = ∑ R₁ ⊗ R₂` of `A ⊗̂ A`: the image of `R` under the extension
to `A ⊗̂ A` of the linear map `a ⊗ b ↦ S(b) a`. -/
noncomputable def drinfeldElement (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) : A :=
  completionLinearLift k
    (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id S)) R

/-- The element `∑ R₂ S²(R₁)`, the inverse of the Drinfeld element when `S` is the antipode and
`R` a universal R-matrix: the image of `R` under the extension to `A ⊗̂ A` of the linear map
`a ⊗ b ↦ b S(S(a))`. -/
noncomputable def drinfeldInverse (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) : A :=
  completionLinearLift k
    (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ (S ∘ₗ S) LinearMap.id)) R

/-- The Drinfeld element of `a ⊗̂ b` is `S(b) a`. -/
theorem drinfeldElement_tmul (S : A →ₗ[k⟦X⟧] A) (a b : A) :
    drinfeldElement k S (tmul k a b) = S b * a :=
  completionLinearLift_lift_tmul k _ a b

/-- The value of `drinfeldInverse` at `a ⊗̂ b` is `b S(S(a))`. -/
theorem drinfeldInverse_tmul (S : A →ₗ[k⟦X⟧] A) (a b : A) :
    drinfeldInverse k S (tmul k a b) = b * S (S a) :=
  completionLinearLift_lift_tmul k _ a b

namespace Truncation

variable (n : ℕ)

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

/-- The class modulo `hⁿ` of the value at `z` of the extension to `A ⊗̂ A` of a linear map
`f : A ⊗ A → A` is computed from the reduction of `z`, by any linear map `F` of the truncations
that is compatible with `f` on the tensors `a ⊗ b`. -/
theorem mk_completionLinearLift (f : A ⊗[k⟦X⟧] A →ₗ[k⟦X⟧] A)
    (F : Truncation k A n ⊗[TruncatedSeries k n] Truncation k A n →ₗ[TruncatedSeries k n]
      Truncation k A n)
    (hF : ∀ a b : A, mk k A n (f (a ⊗ₜ[k⟦X⟧] b)) =
      F (mk k A n a ⊗ₜ[TruncatedSeries k n] mk k A n b))
    (z : completedTensor k A A) :
    mk k A n (completionLinearLift k f z) = F (tensorMk k n A A z) :=
  linearMap_comp_tensorHom_ext k n (mk k A n) (mk k A n)
    ((mk k A n).toLinearMap ∘ₗ completionLinearLift k f) (F.restrictScalars k⟦X⟧)
    (fun a b => (congrArg (mk k A n)
      (completionLinearLift_toCompletion k f (a ⊗ₜ[k⟦X⟧] b))).trans (hF a b)) z

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- The class of the Drinfeld element modulo `hⁿ` is the Drinfeld element of the reduction of
`R`. -/
theorem mk_drinfeldElement (h : IsAntipode k Δ ε S) (R : completedTensor k A A) :
    letI := hopfAlgebra k n h
    mk k A n (drinfeldElement k S R) =
      Hopf.drinfeldMap (TruncatedSeries k n) (tensorMk k n A A R) :=
  letI := hopfAlgebra k n h
  mk_completionLinearLift k n _ (Hopf.drinfeldMap (TruncatedSeries k n))
    (fun a b => (map_mul (mk k A n) (S b) a).trans
      (Hopf.drinfeldMap_tmul (k := TruncatedSeries k n) (mk k A n a) (mk k A n b)).symm) R

/-- The class of `∑ R₂ S²(R₁)` modulo `hⁿ`. -/
theorem mk_drinfeldInverse (h : IsAntipode k Δ ε S) (R : completedTensor k A A) :
    letI := hopfAlgebra k n h
    mk k A n (drinfeldInverse k S R) =
      Hopf.drinfeldInvMap (TruncatedSeries k n) (tensorMk k n A A R) :=
  letI := hopfAlgebra k n h
  mk_completionLinearLift k n _ (Hopf.drinfeldInvMap (TruncatedSeries k n))
    (fun a b => (map_mul (mk k A n) b (S (S a))).trans
      (Hopf.drinfeldInvMap_tmul (k := TruncatedSeries k n) (mk k A n a) (mk k A n b)).symm) R

end Truncation

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- The antipode of a topological Hopf algebra reverses products. -/
theorem IsAntipode.map_mul (h : IsAntipode k Δ ε S) (x y : A) : S (x * y) = S y * S x :=
  Truncation.eq_of_forall_mk_eq k fun n =>
    letI := Truncation.hopfAlgebra k n h
    ((congrArg (HopfAlgebra.antipode (TruncatedSeries k n))
      (_root_.map_mul (Truncation.mk k A n) x y)).trans
      (HopfAlgebra.antipode_mul_antidistrib (R := TruncatedSeries k n) (Truncation.mk k A n x)
        (Truncation.mk k A n y))).trans
      (_root_.map_mul (Truncation.mk k A n) (S y) (S x)).symm

/-- The antipode of a topological Hopf algebra fixes the unit. -/
theorem IsAntipode.map_one (h : IsAntipode k Δ ε S) : S 1 = 1 :=
  Truncation.eq_of_forall_mk_eq k fun n =>
    letI := Truncation.hopfAlgebra k n h
    ((congrArg (HopfAlgebra.antipode (TruncatedSeries k n))
      (_root_.map_one (Truncation.mk k A n))).trans
      (HopfAlgebra.antipode_one (R := TruncatedSeries k n) (A := Truncation k A n))).trans
      (_root_.map_one (Truncation.mk k A n)).symm

variable {R : completedTensor k A A}

/-- **Drinfeld**: `S²(x) u = u x` for the Drinfeld element `u = ∑ S(R₂) R₁` of a universal
R-matrix of a topological Hopf algebra. -/
theorem IsUniversalRMatrix.antipode_antipode_mul_drinfeldElement (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (x : A) :
    S (S x) * drinfeldElement k S R = drinfeldElement k S R * x :=
  Truncation.eq_of_forall_mk_eq k fun n =>
    letI := Truncation.hopfAlgebra k n h
    ((_root_.map_mul (Truncation.mk k A n) (S (S x)) (drinfeldElement k S R)).trans
      ((congrArg (fun t => Truncation.mk k A n (S (S x)) * t)
        (Truncation.mk_drinfeldElement k n h R)).trans
        ((Truncation.isUniversalRMatrix_tensorMk k n h hR).antipode_antipode_mul_drinfeldElement
          (Truncation.mk k A n x)))).trans
      (((congrArg (fun t => t * Truncation.mk k A n x)
        (Truncation.mk_drinfeldElement k n h R)).symm).trans
        (_root_.map_mul (Truncation.mk k A n) (drinfeldElement k S R) x).symm)

/-- The Drinfeld element `u = ∑ S(R₂) R₁` of a universal R-matrix of a topological Hopf algebra
has the right inverse `∑ R₂ S²(R₁)`. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_drinfeldInverse (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) : drinfeldElement k S R * drinfeldInverse k S R = 1 :=
  Truncation.eq_of_forall_mk_eq k fun n =>
    letI := Truncation.hopfAlgebra k n h
    ((_root_.map_mul (Truncation.mk k A n) (drinfeldElement k S R) (drinfeldInverse k S R)).trans
      ((congrArg₂ (fun s t => s * t) (Truncation.mk_drinfeldElement k n h R)
        (Truncation.mk_drinfeldInverse k n h R)).trans
        (Truncation.isUniversalRMatrix_tensorMk k n h hR).drinfeldMap_mul_drinfeldInvMap)).trans
      (_root_.map_one (Truncation.mk k A n)).symm

/-- The Drinfeld element `u = ∑ S(R₂) R₁` of a universal R-matrix of a topological Hopf algebra
has the left inverse `∑ R₂ S²(R₁)`. -/
theorem IsUniversalRMatrix.drinfeldInverse_mul_drinfeldElement (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) : drinfeldInverse k S R * drinfeldElement k S R = 1 :=
  Truncation.eq_of_forall_mk_eq k fun n =>
    letI := Truncation.hopfAlgebra k n h
    ((_root_.map_mul (Truncation.mk k A n) (drinfeldInverse k S R) (drinfeldElement k S R)).trans
      ((congrArg₂ (fun s t => s * t) (Truncation.mk_drinfeldInverse k n h R)
        (Truncation.mk_drinfeldElement k n h R)).trans
        (Truncation.isUniversalRMatrix_tensorMk k n h hR).drinfeldInvMap_mul_drinfeldMap)).trans
      (_root_.map_one (Truncation.mk k A n)).symm

/-- The Drinfeld element of a universal R-matrix of a topological Hopf algebra is invertible. -/
theorem IsUniversalRMatrix.isUnit_drinfeldElement (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) : IsUnit (drinfeldElement k S R) :=
  isUnit_iff_exists.2 ⟨drinfeldInverse k S R, hR.drinfeldElement_mul_drinfeldInverse k h,
    hR.drinfeldInverse_mul_drinfeldElement k h⟩

/-- **Drinfeld**: `S²(u) = u` for the Drinfeld element `u` of a universal R-matrix of a
topological Hopf algebra. -/
theorem IsUniversalRMatrix.antipode_antipode_drinfeldElement (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) :
    S (S (drinfeldElement k S R)) = drinfeldElement k S R :=
  (hR.isUnit_drinfeldElement k h).mul_left_injective
    (hR.antipode_antipode_mul_drinfeldElement k h (drinfeldElement k S R))

/-- The Drinfeld element `u` of a universal R-matrix of a topological Hopf algebra commutes with
`S(u)`. -/
theorem IsUniversalRMatrix.antipode_drinfeldElement_mul (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) :
    S (drinfeldElement k S R) * drinfeldElement k S R =
      drinfeldElement k S R * S (drinfeldElement k S R) := by
  have e := hR.antipode_antipode_mul_drinfeldElement k h (S (drinfeldElement k S R))
  rwa [hR.antipode_antipode_drinfeldElement k h] at e

/-- `S(u) S²(x) = x S(u)` for the Drinfeld element `u` of a universal R-matrix of a topological
Hopf algebra: conjugation by `S(u)` inverts the square of the antipode. -/
theorem IsUniversalRMatrix.antipode_drinfeldElement_mul_antipode_antipode
    (h : IsAntipode k Δ ε S) (hR : IsUniversalRMatrix k Δ R) (x : A) :
    S (drinfeldElement k S R) * S (S x) = x * S (drinfeldElement k S R) := by
  obtain ⟨y, rfl⟩ := h.bijective.2 x
  have e := congrArg S (hR.antipode_antipode_mul_drinfeldElement k h y)
  rwa [h.map_mul k, h.map_mul k] at e

/-- **Drinfeld**: `u S(u)` is central, for the Drinfeld element `u` of a universal R-matrix of a
topological Hopf algebra. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_antipode_central (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (x : A) :
    drinfeldElement k S R * S (drinfeldElement k S R) * x =
      x * (drinfeldElement k S R * S (drinfeldElement k S R)) := by
  obtain ⟨y, rfl⟩ := h.bijective.2 x
  obtain ⟨z, rfl⟩ := h.bijective.2 y
  rw [mul_assoc, hR.antipode_drinfeldElement_mul_antipode_antipode k h, ← mul_assoc,
    ← hR.antipode_antipode_mul_drinfeldElement k h, mul_assoc]

/-- A linear map on the completed tensor square that sends `a ⊗̂ b` to `φ a b` is the extension
of the linear map given by the bilinear map `φ`. -/
theorem completionLinearLift_lift_eq (φ : A →ₗ[k⟦X⟧] A →ₗ[k⟦X⟧] A)
    (ψ : completedTensor k A A →ₗ[k⟦X⟧] A) (hψ : ∀ a b : A, ψ (tmul k a b) = φ a b)
    (z : completedTensor k A A) : completionLinearLift k (TensorProduct.lift φ) z = ψ z :=
  LinearMap.congr_fun (completedTensor_linearMap_ext k fun a b =>
    (completionLinearLift_lift_tmul k φ a b).trans (hψ a b).symm) z

/-- The sum `∑ S(R₁) g R₂` is `S(u) g`, for the Drinfeld element `u = ∑ S(R₂) R₁` and an
element `g` with `g x = S²(x) g` for all `x`, in a topological Hopf algebra. -/
theorem IsAntipode.completionLinearLift_antipode_mul_mul (h : IsAntipode k Δ ε S) {g : A}
    (hg : ∀ x : A, g * x = S (S x) * g) (R : completedTensor k A A) :
    completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ g ∘ₗ S) LinearMap.id)) R =
      S (drinfeldElement k S R) * g :=
  completionLinearLift_lift_eq k _
    (LinearMap.mulRight k⟦X⟧ g ∘ₗ S ∘ₗ completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id S)))
    (fun a b => by
      change S (drinfeldElement k S (tmul k a b)) * g = S a * g * b
      rw [drinfeldElement_tmul, h.map_mul k, mul_assoc, ← hg, mul_assoc]) R

/-- The sum `∑ R₂ g R₁` is `(∑ R₂ S²(R₁)) g`, for an element `g` with `g x = S²(x) g` for all
`x`. -/
theorem completionLinearLift_mul_mul {S : A →ₗ[k⟦X⟧] A} {g : A}
    (hg : ∀ x : A, g * x = S (S x) * g) (R : completedTensor k A A) :
    completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ g))) R =
      drinfeldInverse k S R * g :=
  completionLinearLift_lift_eq k _
    (LinearMap.mulRight k⟦X⟧ g ∘ₗ completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ (S ∘ₗ S) LinearMap.id)))
    (fun a b => by
      change drinfeldInverse k S (tmul k a b) * g = b * g * a
      rw [drinfeldInverse_tmul, mul_assoc, ← hg, mul_assoc]) R

section Ribbon

variable {g r : A}

/-- In a topological quasitriangular Hopf algebra with Drinfeld element `u`, let `r` be central
and invertible and let `g r = u`.  Then `g x = S²(x) g` for all `x`. -/
theorem IsUniversalRMatrix.mul_eq_antipode_antipode_mul (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r)
    (hg : g * r = drinfeldElement k S R) (x : A) : g * x = S (S x) * g := by
  apply hr.mul_left_injective
  change g * x * r = S (S x) * g * r
  rw [mul_assoc, ← hc x, ← mul_assoc, hg, mul_assoc, hg,
    hR.antipode_antipode_mul_drinfeldElement k h]

/-- **The ribbon element of a topological ribbon Hopf algebra.**  Let `R = ∑ R₁ ⊗ R₂` be a
universal R-matrix of a topological Hopf algebra, `u = ∑ S(R₂) R₁` its Drinfeld element, `r` a
central invertible element with `r² = u S(u)` and `g` an element with `g r = u`, the balanced
element `g = u r⁻¹`.  Then `∑ S(R₁) g R₂ = r`. -/
theorem IsUniversalRMatrix.completionLinearLift_antipode_mul_mul_eq (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r)
    (hrr : r * r = drinfeldElement k S R * S (drinfeldElement k S R))
    (hg : g * r = drinfeldElement k S R) :
    completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).compl₁₂ (LinearMap.mulRight k⟦X⟧ g ∘ₗ S) LinearMap.id)) R = r := by
  rw [h.completionLinearLift_antipode_mul_mul k (hR.mul_eq_antipode_antipode_mul k h hr hc hg)]
  apply hr.mul_left_injective
  change S (drinfeldElement k S R) * g * r = r * r
  rw [mul_assoc, hg, hR.antipode_drinfeldElement_mul k h, hrr]

/-- **The inverse of the ribbon element of a topological ribbon Hopf algebra.**  Let
`R = ∑ R₁ ⊗ R₂` be a universal R-matrix of a topological Hopf algebra, `u = ∑ S(R₂) R₁` its
Drinfeld element, `r` a central invertible element and `g` an element with `g r = u`.  Then
`(∑ R₂ g R₁) r = 1`. -/
theorem IsUniversalRMatrix.completionLinearLift_mul_mul_mul_eq_one (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r)
    (hg : g * r = drinfeldElement k S R) :
    completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ g))) R * r =
      1 := by
  rw [completionLinearLift_mul_mul k (hR.mul_eq_antipode_antipode_mul k h hr hc hg), mul_assoc,
    hg, hR.drinfeldInverse_mul_drinfeldElement k h]

/-- Let `R = ∑ R₁ ⊗ R₂` be a universal R-matrix of a topological Hopf algebra,
`u = ∑ S(R₂) R₁` its Drinfeld element, `r` a central invertible element and `g` an element with
`g r = u`.  Then `r (∑ R₂ g R₁) = 1`. -/
theorem IsUniversalRMatrix.mul_completionLinearLift_mul_mul_eq_one (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r)
    (hg : g * r = drinfeldElement k S R) :
    r * completionLinearLift k (TensorProduct.lift
        ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ g))) R =
      1 := by
  rw [hc, hR.completionLinearLift_mul_mul_mul_eq_one k h hr hc hg]

/-- The inverse of the ribbon element `r` of a topological ribbon Hopf algebra is `∑ R₂ g R₁`,
for the universal R-matrix `R = ∑ R₁ ⊗ R₂` and the balanced element `g`, with `g r = u`. -/
theorem IsUniversalRMatrix.inverse_eq_completionLinearLift_mul_mul (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hr : IsUnit r) (hc : ∀ x : A, r * x = x * r)
    (hg : g * r = drinfeldElement k S R) :
    Ring.inverse r = completionLinearLift k (TensorProduct.lift
      ((LinearMap.mul k⟦X⟧ A).flip.compl₁₂ LinearMap.id (LinearMap.mulRight k⟦X⟧ g))) R := by
  have e := hR.completionLinearLift_mul_mul_mul_eq_one k h hr hc hg
  rw [← mul_one (completionLinearLift k _ R), ← Ring.mul_inverse_cancel r hr, ← mul_assoc, e,
    one_mul]

/-- `S(u) g` is central, for the Drinfeld element `u` of a universal R-matrix of a topological
Hopf algebra and an element `g` with `g x = S²(x) g` for all `x`. -/
theorem IsUniversalRMatrix.antipode_drinfeldElement_mul_central (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : ∀ x : A, g * x = S (S x) * g) (x : A) :
    S (drinfeldElement k S R) * g * x = x * (S (drinfeldElement k S R) * g) := by
  rw [mul_assoc, hg, ← mul_assoc, hR.antipode_drinfeldElement_mul_antipode_antipode k h,
    mul_assoc]

/-- `g S(u) = S(u) g`, for the Drinfeld element `u` of a universal R-matrix of a topological
Hopf algebra and an element `g` with `g x = S²(x) g` for all `x`. -/
theorem IsUniversalRMatrix.mul_antipode_drinfeldElement (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : ∀ x : A, g * x = S (S x) * g) :
    g * S (drinfeldElement k S R) = S (drinfeldElement k S R) * g := by
  rw [hg, hR.antipode_antipode_drinfeldElement k h]

/-- `g (S(u) g) = u`, for the Drinfeld element `u` of a universal R-matrix of a topological Hopf
algebra and an element `g` with `g x = S²(x) g` for all `x` and `g² S(u) = u`: then `g` is the
balanced element of the ribbon element `S(u) g`. -/
theorem IsUniversalRMatrix.mul_antipode_drinfeldElement_mul (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : ∀ x : A, g * x = S (S x) * g)
    (hgg : g * g * S (drinfeldElement k S R) = drinfeldElement k S R) :
    g * (S (drinfeldElement k S R) * g) = drinfeldElement k S R := by
  rw [← hR.mul_antipode_drinfeldElement k h hg, ← mul_assoc, hgg]

/-- `(S(u) g)² = u S(u)`, for the Drinfeld element `u` of a universal R-matrix of a topological
Hopf algebra and an element `g` with `g x = S²(x) g` for all `x` and `g² S(u) = u`. -/
theorem IsUniversalRMatrix.antipode_drinfeldElement_mul_mul_self (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : ∀ x : A, g * x = S (S x) * g)
    (hgg : g * g * S (drinfeldElement k S R) = drinfeldElement k S R) :
    S (drinfeldElement k S R) * g * (S (drinfeldElement k S R) * g) =
      drinfeldElement k S R * S (drinfeldElement k S R) := by
  rw [mul_assoc, hR.mul_antipode_drinfeldElement_mul k h hg hgg,
    hR.antipode_drinfeldElement_mul k h]

/-- `S(u)` is invertible, for the Drinfeld element `u` of a universal R-matrix of a topological
Hopf algebra. -/
theorem IsUniversalRMatrix.isUnit_antipode_drinfeldElement (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) : IsUnit (S (drinfeldElement k S R)) :=
  isUnit_iff_exists.2 ⟨S (drinfeldInverse k S R), by
    rw [← h.map_mul k, hR.drinfeldInverse_mul_drinfeldElement k h, h.map_one k], by
    rw [← h.map_mul k, hR.drinfeldElement_mul_drinfeldInverse k h, h.map_one k]⟩

/-- `S(S(u) g) = S(u) g`, for the Drinfeld element `u` of a universal R-matrix of a topological
Hopf algebra and an element `g` with `g x = S²(x) g` for all `x`, `g² S(u) = u` and
`S(g) g = 1`. -/
theorem IsUniversalRMatrix.antipode_antipode_drinfeldElement_mul (h : IsAntipode k Δ ε S)
    (hR : IsUniversalRMatrix k Δ R) (hg : ∀ x : A, g * x = S (S x) * g)
    (hgg : g * g * S (drinfeldElement k S R) = drinfeldElement k S R) (hS : S g * g = 1) :
    S (S (drinfeldElement k S R) * g) = S (drinfeldElement k S R) * g := by
  rw [h.map_mul k, hR.antipode_antipode_drinfeldElement k h]
  nth_rewrite 1 [← hR.mul_antipode_drinfeldElement_mul k h hg hgg]
  rw [← mul_assoc, hS, one_mul]

end Ribbon

end Hadic
