/-
Kuperberg's invariant and the orientation of the manifold.
-/
import Canon.Kuperberg.Invariant
import Canon.Lemmas.Hopf.Cop
import Canon.Lemmas.Hopf.InvolutoryIntegral
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.HeegaardReverse

/-!
# Kuperberg's invariant of the manifold with the opposite orientation

Reversing the orientation of a 3-manifold changes the signs of all crossings of a Heegaard
diagram. Running the lower circles backwards changes them back and reverses the order in which
every lower circle meets its crossings. In Kuperberg's rule a reversed lower circle stands for
the iterated coproduct with its tensor factors in the opposite order, that is, for the iterated
coproduct of the co-opposite Hopf algebra; the antipode of the co-opposite of an involutory Hopf
algebra is the antipode itself. So the values of the manifold with the opposite orientation are
the values of the manifold for the co-opposite Hopf algebra, and a cocommutative Hopf algebra
does not see the orientation.

## Main results

* `Kuperberg.codeValue_map_reverse_of_isCocomm`,
  `Kuperberg.isValue_neg_orientation_iff_of_isCocomm`: for a cocommutative Hopf algebra,
  reversing the lists of the lower circles does not change the value of a code, and the values
  of the invariant do not depend on the orientation.
* `Hopf.Cop.isInvolutory`, `Hopf.Cop.isLeftIntegral_iff`, `Hopf.Cop.isLeftIntegralOn_iff`: the
  co-opposite of an involutory Hopf algebra is involutory; its left integrals are the left
  integrals in, and the right integrals on, the Hopf algebra.
* `Kuperberg.codeValue_cop`: for an involutory Hopf algebra, the value of a code for the
  co-opposite is the value of the code with the lists of the lower circles reversed.
* `Kuperberg.isValue_cop_iff_neg_orientation`: the values for the co-opposite Hopf algebra are
  the values of the manifold with the opposite orientation.
-/

open WithConv Module Coalgebra TensorProduct

namespace Hopf

namespace Cop

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

section Antipode

variable [FiniteDimensional k A]

/-- The co-opposite `Cop k A` of a finite-dimensional Hopf algebra `A` over the field `k` is
finite-dimensional over `k`. -/
instance instFiniteDimensional : FiniteDimensional k (Cop k A) :=
  inferInstanceAs (FiniteDimensional k A)

/-- The co-opposite of an involutory Hopf algebra has the antipode of the Hopf algebra. -/
theorem antipode_eq_of_isInvolutory (hS : IsInvolutory k A) :
    HopfAlgebra.antipode k (A := Cop k A) = HopfAlgebra.antipode k (A := A) := by
  refine LinearMap.ext fun a => ?_
  rw [antipode_def]
  conv_lhs => rw [← hS a]
  exact DrinfeldDouble.antipodeInv_antipode k A _

/-- The co-opposite of an involutory Hopf algebra is involutory. -/
theorem isInvolutory (hS : IsInvolutory k A) : IsInvolutory k (Cop k A) := fun a => by
  rw [antipode_eq_of_isInvolutory hS]
  exact hS a

/-- A Hopf algebra whose co-opposite is involutory is involutory. -/
theorem isInvolutory_of_cop (hS : IsInvolutory k (Cop k A)) : IsInvolutory k A := fun a => by
  have h : DrinfeldDouble.antipodeInv k A (DrinfeldDouble.antipodeInv k A a) = a := hS a
  have h2 : HopfAlgebra.antipode k (HopfAlgebra.antipode k a) =
      HopfAlgebra.antipode k (HopfAlgebra.antipode k
        (DrinfeldDouble.antipodeInv k A (DrinfeldDouble.antipodeInv k A a))) := by rw [h]
  rw [h2, DrinfeldDouble.antipode_antipodeInv, DrinfeldDouble.antipode_antipodeInv]

end Antipode

/-- The left integrals in the co-opposite are the left integrals in the Hopf algebra. -/
theorem isLeftIntegral_iff (Λ : A) :
    IsLeftIntegral k (A := Cop k A) Λ ↔ IsLeftIntegral k (A := A) Λ :=
  Iff.rfl

/-- A linear form applied to the second leg of a tensor with its legs exchanged is the form
applied to the first leg. -/
theorem rid_lTensor_comm (μ : A →ₗ[k] k) (t : A ⊗[k] A) :
    TensorProduct.rid k A (μ.lTensor A (TensorProduct.comm k A A t)) =
      TensorProduct.lid k A (μ.rTensor A t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The left integrals on the co-opposite are the right integrals on the Hopf algebra. -/
theorem isLeftIntegralOn_iff (μ : A →ₗ[k] k) :
    IsLeftIntegralOn k (A := Cop k A) μ ↔ IsRightIntegralOn k (A := A) μ := by
  refine forall_congr' fun a => ?_
  rw [comul_def]
  exact Eq.congr (rid_lTensor_comm μ _) rfl

/-- Two linear forms applied to the legs of a tensor with its legs exchanged. -/
theorem mul'_map_comm (f g : A →ₗ[k] k) (t : A ⊗[k] A) :
    LinearMap.mul' k k (TensorProduct.map f g (TensorProduct.comm k A A t)) =
      LinearMap.mul' k k (TensorProduct.map g f t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_comm]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- A linear form on `A`, as an element of the convolution algebra of the co-opposite. -/
def convForm (f : A →ₗ[k] k) : WithConv (Cop k A →ₗ[k] k) :=
  toConv (show Cop k A →ₗ[k] k from f)

/-- The convolution product of linear forms on the co-opposite is the convolution product on
the Hopf algebra in the opposite order. -/
theorem convForm_mul (f g : WithConv (A →ₗ[k] k)) :
    convForm f.ofConv * convForm g.ofConv = convForm (g * f).ofConv := by
  refine WithConv.ext (LinearMap.ext fun a => ?_)
  exact mul'_map_comm f.ofConv g.ofConv (comul (R := k) (A := A) a)

/-- The unit of the convolution algebra of the co-opposite. -/
theorem convForm_one : convForm (1 : WithConv (A →ₗ[k] k)).ofConv = 1 :=
  rfl

/-- The convolution product of a list of linear forms on the co-opposite is the convolution
product on the Hopf algebra of the reversed list. -/
theorem prod_map_convForm (l : List (WithConv (A →ₗ[k] k))) :
    (l.map fun f => convForm f.ofConv).prod = convForm l.reverse.prod.ofConv := by
  induction l with
  | nil => exact convForm_one.symm
  | cons f l ih =>
    rw [List.map_cons, List.prod_cons, ih, convForm_mul, List.reverse_cons, List.prod_append,
      List.prod_singleton]

end Cop

end Hopf

namespace Kuperberg

open IsValue (codeValue)

section Cocommutative

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H] [IsCocomm k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- For a cocommutative Hopf algebra the value of a code does not change when the lists of the
lower circles are reversed: the convolution product of linear forms is commutative. -/
theorem codeValue_map_reverse_of_isCocomm (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k)
    (lower upper : List (List X)) (ε : X → ℤˣ) :
    codeValue b Λ μ (lower.map List.reverse) upper ε = codeValue b Λ μ lower upper ε := by
  unfold codeValue contraction
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [circleWeight, List.map_map, Function.comp_def, List.map_reverse, List.prod_reverse]

end Cocommutative

section CocommutativeValue

open scoped Manifold ContDiff

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [IsCocomm k A]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- For a cocommutative Hopf algebra, a value of Kuperberg's invariant of `M` with an
orientation is a value of `M` with the opposite orientation: reversing the orientation changes
all signs of a code, running the lower circles backwards changes them back and reverses the
lists of the lower circles, which a cocommutative Hopf algebra does not see. -/
theorem IsValue.neg_of_isCocomm {o : Manifold.Orientation I M} {z : k} (h : IsValue k A o z) :
    IsValue k A (-o) z := by
  obtain ⟨hS, hd, h3, hM, hI, Λ, μ, hΛ, hμ, h1, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, hc,
    rfl⟩ := h
  have hc' := hc.neg_orientation.reverse_lower
  simp only [neg_neg] at hc'
  refine ⟨hS, hd, h3, hM, hI, Λ, μ, hΛ, hμ, h1, n, b, g, H₁, H₂, _, β, c, _, upper, ε, hc', ?_⟩
  rw [← codeValue_map_reverse_of_isCocomm b Λ μ (List.ofFn lower), List.map_ofFn]
  rfl

/-- For a cocommutative Hopf algebra the values of Kuperberg's invariant do not depend on the
orientation of the manifold. -/
theorem isValue_neg_orientation_iff_of_isCocomm (o : Manifold.Orientation I M) (z : k) :
    IsValue k A (-o) z ↔ IsValue k A o z :=
  ⟨fun h => by simpa [Manifold.Orientation.neg_neg] using h.neg_of_isCocomm,
    fun h => h.neg_of_isCocomm⟩

end CocommutativeValue


section Code

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- For an involutory Hopf algebra, the value of a code for the co-opposite Hopf algebra is the
value for the Hopf algebra of the code with the lists of the lower circles reversed. -/
theorem codeValue_cop (hS : Hopf.IsInvolutory k A) (b : Basis ι k A) (Λ : A) (μ : A →ₗ[k] k)
    (lower upper : List (List X)) (ε : X → ℤˣ) :
    codeValue (H := Hopf.Cop k A) b Λ μ lower upper ε =
      codeValue b Λ μ (lower.map List.reverse) upper ε := by
  unfold codeValue contraction
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · simp only [circleWeight, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro c _
    have h := Hopf.Cop.prod_map_convForm (k := k) (A := A)
      (c.map fun x => toConv (b.coord (a x)))
    simp only [List.map_map, Function.comp_def] at h
    rw [List.map_reverse]
    exact congrArg (fun F : WithConv (Hopf.Cop k A →ₗ[k] k) => F Λ) h
  · rw [Hopf.Cop.antipode_eq_of_isInvolutory hS]
    rfl

end Code

section Value

open scoped Manifold ContDiff

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The lists of a family, reversed twice. -/
theorem map_reverse_ofFn_reverse {g : ℕ} {X : Type*} (lower : Fin g → List X) :
    List.map List.reverse (List.ofFn fun i => (lower i).reverse) = List.ofFn lower := by
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => List.reverse_reverse _)

/-- A value of Kuperberg's invariant of `M` with the opposite orientation, for a Hopf algebra,
is a value of `M` for the co-opposite Hopf algebra. -/
theorem IsValue.cop {o : Manifold.Orientation I M} {z : k} (h : IsValue k A (-o) z) :
    IsValue k (Hopf.Cop k A) o z := by
  obtain ⟨hS, hd, h3, hM, hI, Λ, μ, hΛ, hμ, h1, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, hc,
    rfl⟩ := h
  have hc' := hc.neg_orientation.reverse_lower
  simp only [neg_neg, Manifold.Orientation.neg_neg] at hc'
  refine ⟨Hopf.Cop.isInvolutory hS, hd, h3, hM, hI, Λ, μ, (Hopf.Cop.isLeftIntegral_iff Λ).2 hΛ,
    (Hopf.Cop.isLeftIntegralOn_iff μ).2
      ((Hopf.isLeftIntegralOn_iff_isRightIntegralOn_of_isInvolutory hS hd μ).1 hμ), h1, n, b, g,
    H₁, H₂, _, β, c, _, upper, ε, hc', ?_⟩
  rw [codeValue_cop hS, map_reverse_ofFn_reverse]

/-- A value of Kuperberg's invariant of `M` for the co-opposite of a Hopf algebra is a value of
`M` with the opposite orientation for the Hopf algebra. -/
theorem IsValue.of_cop {o : Manifold.Orientation I M} {z : k}
    (h : IsValue k (Hopf.Cop k A) o z) : IsValue k A (-o) z := by
  obtain ⟨hS', hd, h3, hM, hI, Λ, μ, hΛ, hμ, h1, n, b, g, H₁, H₂, α, β, c, lower, upper, ε, hc,
    rfl⟩ := h
  have hS : Hopf.IsInvolutory k A := Hopf.Cop.isInvolutory_of_cop (A := A) hS'
  have hc' := hc.neg_orientation.reverse_lower
  simp only [neg_neg] at hc'
  refine ⟨hS, hd, h3, hM, hI, Λ, μ, (Hopf.Cop.isLeftIntegral_iff (A := A) Λ).1 hΛ,
    (Hopf.isLeftIntegralOn_iff_isRightIntegralOn_of_isInvolutory hS hd μ).2
      ((Hopf.Cop.isLeftIntegralOn_iff (A := A) μ).1 hμ), h1, n, b, g, H₁, H₂, _, β, c, _, upper,
    ε, hc', ?_⟩
  rw [codeValue_cop (A := A) hS b Λ μ, List.map_ofFn]
  rfl

/-- **Orientation reversal.** The values of Kuperberg's invariant of `M` for the co-opposite of
a Hopf algebra are the values of `M` with the opposite orientation for the Hopf algebra. -/
theorem isValue_cop_iff_neg_orientation (o : Manifold.Orientation I M) (z : k) :
    IsValue k (Hopf.Cop k A) o z ↔ IsValue k A (-o) z :=
  ⟨IsValue.of_cop, IsValue.cop⟩

end Value

end Kuperberg
