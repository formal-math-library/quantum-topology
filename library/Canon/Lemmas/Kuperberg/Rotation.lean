/-
Kuperberg's rule does not depend on the base points of the circles.
-/
import Canon.Kuperberg.Invariant
import Canon.Lemmas.Hopf.InvolutoryIntegral

/-!
# Moving the base point of a circle

Moving the base point of a circle of a Heegaard diagram across crossings rotates the list of the
crossings of the circle. Kuperberg's rule is not affected, as soon as the form on an upper
circle is a trace, `φ (x * y) = φ (y * x)`, and the vector on a lower circle is cocommutative,
`(F * G) v = (G * F) v` for the convolution of linear forms. Both hold for the integrals of a
finite-dimensional involutory Hopf algebra whose dimension is not zero in the field.

## Main results

* `Kuperberg.circleWeight_rotate`: rotating the list of a circle whose decoration is a trace
  does not change the weight.
* `Kuperberg.codeValue_rotate_upper`, `Kuperberg.codeValue_rotate_lower`: the same for the value
  of a code.
* `Kuperberg.codeValue_rotate_upper_of_isInvolutory`,
  `Kuperberg.codeValue_rotate_lower_of_isInvolutory`: the case of integrals.
-/

open WithConv

namespace Kuperberg

open IsValue (codeValue)

section Rotate

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- A function on a monoid with `ψ (x * y) = ψ (y * x)` takes the same value on the product of a
list and on the product of a rotation of the list. -/
theorem apply_prod_rotate {A B : Type*} [Monoid A] (ψ : A → B)
    (hψ : ∀ x y, ψ (x * y) = ψ (y * x)) (l : List A) (n : ℕ) :
    ψ (l.rotate n).prod = ψ l.prod := by
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append, hψ, ← List.prod_append,
    List.take_append_drop]

omit [Fintype X] [DecidableEq X] in
/-- Rotating the list of crossings of one circle, whose decoration is a trace on the monoid,
does not change the weight of the family of circles. -/
theorem circleWeight_rotate {A D : Type*} [Monoid A] (φ : D → A → k) (d : D)
    (hd : ∀ x y, φ d (x * y) = φ d (y * x)) (l₁ l₂ : List (D × List X)) (c : List X) (n : ℕ)
    (m : X → A) :
    circleWeight φ (l₁ ++ (d, c.rotate n) :: l₂) m = circleWeight φ (l₁ ++ (d, c) :: l₂) m := by
  simp only [circleWeight, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    List.map_rotate]
  rw [apply_prod_rotate (φ d) hd]

/-- Rotating the list of crossings of one upper circle whose form is a trace does not change
the contraction. -/
theorem contraction_rotate_upper (b : Module.Basis ι k H) (lower : List (H × List X))
    (φ : H →ₗ[k] k) (hφ : ∀ x y, φ (x * y) = φ (y * x))
    (u₁ u₂ : List ((H →ₗ[k] k) × List X)) (c : List X) (n : ℕ) (f : X → H →ₗ[k] H) :
    contraction b lower (u₁ ++ (φ, c.rotate n) :: u₂) f =
      contraction b lower (u₁ ++ (φ, c) :: u₂) f := by
  unfold contraction
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [circleWeight_rotate (fun (φ : H →ₗ[k] k) (h : H) => φ h) φ hφ]

/-- Rotating the list of crossings of one lower circle whose vector is cocommutative does not
change the contraction. -/
theorem contraction_rotate_lower (b : Module.Basis ι k H) (v : H)
    (hv : ∀ F G : WithConv (H →ₗ[k] k), (F * G) v = (G * F) v)
    (l₁ l₂ : List (H × List X)) (c : List X) (n : ℕ)
    (upper : List ((H →ₗ[k] k) × List X)) (f : X → H →ₗ[k] H) :
    contraction b (l₁ ++ (v, c.rotate n) :: l₂) upper f =
      contraction b (l₁ ++ (v, c) :: l₂) upper f := by
  unfold contraction
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [circleWeight_rotate (fun (v : H) (F : WithConv (H →ₗ[k] k)) => F v) v hv]

/-- Rotating the list of crossings of one upper circle does not change the value of a code, if
the form `μ` is a trace. -/
theorem codeValue_rotate_upper (b : Module.Basis ι k H) (Λ : H) (μ : H →ₗ[k] k)
    (hμ : ∀ x y, μ (x * y) = μ (y * x)) (lower u₁ u₂ : List (List X)) (c : List X) (n : ℕ)
    (ε : X → ℤˣ) :
    codeValue b Λ μ lower (u₁ ++ c.rotate n :: u₂) ε =
      codeValue b Λ μ lower (u₁ ++ c :: u₂) ε := by
  simp only [codeValue, List.map_append, List.map_cons]
  exact contraction_rotate_upper b _ μ hμ _ _ c n _

/-- Rotating the list of crossings of one lower circle does not change the value of a code, if
the element `Λ` is cocommutative. -/
theorem codeValue_rotate_lower (b : Module.Basis ι k H) (Λ : H)
    (hΛ : ∀ F G : WithConv (H →ₗ[k] k), (F * G) Λ = (G * F) Λ) (μ : H →ₗ[k] k)
    (l₁ l₂ : List (List X)) (c : List X) (n : ℕ) (upper : List (List X)) (ε : X → ℤˣ) :
    codeValue b Λ μ (l₁ ++ c.rotate n :: l₂) upper ε =
      codeValue b Λ μ (l₁ ++ c :: l₂) upper ε := by
  simp only [codeValue, List.map_append, List.map_cons]
  exact contraction_rotate_lower b Λ hΛ _ _ c n _ _

end Rotate

section Integral

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- A left integral on a finite-dimensional involutory Hopf algebra whose dimension is not zero
in the field is a trace. -/
theorem _root_.Hopf.IsLeftIntegralOn.mul_comm_of_isInvolutory {μ : A →ₗ[k] k}
    (hμ : Hopf.IsLeftIntegralOn k μ) (hS : Hopf.IsInvolutory k A)
    (hd : (Module.finrank k A : k) ≠ 0) (x y : A) : μ (x * y) = μ (y * x) := by
  rw [hμ.mul_comm (Hopf.isUnimodular_of_isInvolutory hS hd), hS x]

/-- A left integral in a finite-dimensional involutory Hopf algebra whose dimension is not zero
in the field is cocommutative: the convolution products `F * G` and `G * F` of two linear forms
agree on it. -/
theorem _root_.Hopf.IsLeftIntegral.conv_comm_of_isInvolutory {Λ : A}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hS : Hopf.IsInvolutory k A)
    (hd : (Module.finrank k A : k) ≠ 0) (F G : WithConv (A →ₗ[k] k)) :
    (F * G) Λ = (G * F) Λ := by
  have h := ((Hopf.Dual.isLeftIntegralOn_eval_iff Λ).2 hΛ).mul_comm
    (Hopf.Dual.isUnimodular_of_isInvolutory hS hd) (F : Hopf.Dual k A) G
  rw [Hopf.Dual.isInvolutory hS (F : Hopf.Dual k A)] at h
  exact h

/-- For integrals of a finite-dimensional involutory Hopf algebra whose dimension is not zero in
the field, the value of a code does not change when the list of crossings of an upper circle is
rotated. -/
theorem codeValue_rotate_upper_of_isInvolutory (hS : Hopf.IsInvolutory k A)
    (hd : (Module.finrank k A : k) ≠ 0) (b : Module.Basis ι k A) (Λ : A) {μ : A →ₗ[k] k}
    (hμ : Hopf.IsLeftIntegralOn k μ) (lower u₁ u₂ : List (List X)) (c : List X) (n : ℕ)
    (ε : X → ℤˣ) :
    codeValue b Λ μ lower (u₁ ++ c.rotate n :: u₂) ε =
      codeValue b Λ μ lower (u₁ ++ c :: u₂) ε :=
  codeValue_rotate_upper b Λ μ (hμ.mul_comm_of_isInvolutory hS hd) lower u₁ u₂ c n ε

/-- For integrals of a finite-dimensional involutory Hopf algebra whose dimension is not zero in
the field, the value of a code does not change when the list of crossings of a lower circle is
rotated. -/
theorem codeValue_rotate_lower_of_isInvolutory (hS : Hopf.IsInvolutory k A)
    (hd : (Module.finrank k A : k) ≠ 0) (b : Module.Basis ι k A) {Λ : A}
    (hΛ : Hopf.IsLeftIntegral k Λ) (μ : A →ₗ[k] k) (l₁ l₂ : List (List X)) (c : List X) (n : ℕ)
    (upper : List (List X)) (ε : X → ℤˣ) :
    codeValue b Λ μ (l₁ ++ c.rotate n :: l₂) upper ε =
      codeValue b Λ μ (l₁ ++ c :: l₂) upper ε :=
  codeValue_rotate_lower b Λ (hΛ.conv_comm_of_isInvolutory hS hd) μ l₁ l₂ c n upper ε

end Integral

end Kuperberg
